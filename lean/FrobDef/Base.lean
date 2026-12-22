import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.NumberTheory.Cyclotomic.Rat
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
The absolute Galois action. All degrees are finite orbit sizes.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

abbrev Ω := AlgebraicClosure ℚ
abbrev Γ := Ω ≃ₐ[ℚ] Ω
abbrev GroupQ := Subgroup Γ

def fixes (x : Ω) : GroupQ := MulAction.stabilizer Γ x

def width (G : GroupQ) (x : Ω) := (fixes x).relIndex G

def degree (x : Ω) := (fixes x).index

variable {x y : Ω} {σ : Γ} {A B G : GroupQ} {n : ℕ}

@[simp] lemma mem_fixes : σ ∈ fixes x ↔ σ x = x := Iff.rfl

lemma intQ (x : Ω) : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x

lemma orbit_full (x : Ω) :
    MulAction.orbit Γ x = (minpoly ℚ x).rootSet Ω := by
  ext y
  rw [MulAction.mem_orbit_iff, Polynomial.mem_rootSet_of_ne (minpoly.ne_zero (intQ x)),
    ← isConjRoot_iff_aeval_eq_zero (intQ x)]
  constructor
  · rintro ⟨σ,rfl⟩
    exact isConjRoot_of_algEquiv x σ
  · intro h
    exact h.symm.exists_algEquiv

lemma deg_eq (x : Ω) : degree x = (minpoly ℚ x).natDegree := by
  unfold degree fixes
  rw [MulAction.index_stabilizer,orbit_full,← Polynomial.card_rootSet_eq_natDegree
    (show (minpoly ℚ x).Separable from Algebra.IsSeparable.isSeparable ℚ x)
    (IsAlgClosed.splits_codomain (f := algebraMap ℚ Ω) _)]
  exact Nat.card_eq_fintype_card

lemma width_eq (G : GroupQ) (x : Ω) :
    width G x = (MulAction.orbit G x).ncard := by
  rw [← MulAction.index_stabilizer]
  rfl

@[simp] lemma width_top (x : Ω) : width ⊤ x = degree x :=
  Subgroup.relIndex_top_right _

lemma degree_pos (x : Ω) : 0 < degree x := by
  rw [deg_eq]
  exact minpoly.natDegree_pos (intQ x)

lemma orbit_sub (G : GroupQ) (x : Ω) : MulAction.orbit G x ⊆ MulAction.orbit Γ x := by
  rintro _ ⟨σ, rfl⟩
  exact ⟨σ.val, rfl⟩

lemma orbit_finite (G : GroupQ) (x : Ω) : (MulAction.orbit G x).Finite := by
  apply Set.Finite.subset _ (orbit_sub G x)
  rw [orbit_full]
  exact Polynomial.rootSet_finite _ _

def block (G : GroupQ) (x : Ω) : Finset Ω := (orbit_finite G x).toFinset

lemma mem_block : y ∈ block G x ↔ ∃ σ : Γ, σ ∈ G ∧ σ x = y := by
  rw [block,Set.Finite.mem_toFinset,MulAction.mem_orbit_iff]
  exact ⟨fun ⟨σ,h⟩ => ⟨σ.val,σ.property,h⟩,fun ⟨σ,e,h⟩ => ⟨⟨σ,e⟩,h⟩⟩

lemma mem_self (G : GroupQ) (x : Ω) : x ∈ block G x :=
  mem_block.mpr ⟨1,G.one_mem,rfl⟩

lemma card_block (G : GroupQ) (x : Ω) : (block G x).card = width G x := by
  rw [width_eq,block,Set.ncard_eq_toFinset_card _ (orbit_finite G x)]

lemma width_pos (G : GroupQ) (x : Ω) : 0 < width G x := by
  rw [← card_block]
  exact card_pos.mpr ⟨x,mem_self G x⟩

lemma block_eq (h : y ∈ block G x) : block G y = block G x := by
  ext z
  rw [block,block,Set.Finite.mem_toFinset,Set.Finite.mem_toFinset]
  exact (MulAction.orbit_eq_iff.mpr (show y ∈ MulAction.orbit G x from
    (Set.Finite.mem_toFinset _).mp h)) ▸ Iff.rfl

lemma width_mul (G : GroupQ) (x : Ω) :
    width G x * G.index = (fixes x ⊓ G).index := by
  rw [← Subgroup.relIndex_mul_index (inf_le_right : fixes x ⊓ G ≤ G),
    Subgroup.inf_relIndex_right]
  rfl

lemma degree_le (G : GroupQ) (x : Ω) (hg : G.index ≠ 0) :
    degree x ≤ width G x * G.index := by
  apply Nat.le_of_dvd (Nat.mul_pos (width_pos _ _) (Nat.pos_of_ne_zero hg))
  rw [width_mul]
  exact Subgroup.index_dvd_of_le inf_le_left

lemma width_dvd (h : A ≤ B) (G : GroupQ) : B.relIndex G ∣ A.relIndex G :=
  Subgroup.relIndex_dvd_of_le_left G h

lemma width_of_primitive {ζ : Ω} (hz : IsPrimitiveRoot ζ n) (hn : 0 < n) :
    degree ζ = n.totient := by
  haveI : NeZero n := ⟨hn.ne'⟩
  rw [deg_eq,← hz.minpoly_eq_cyclotomic_of_irreducible
    (Polynomial.cyclotomic.irreducible_rat hn),Polynomial.natDegree_cyclotomic]

end FrobDef
