import FrobDef.Pieces

/-!
All complex embeddings, with the ordinary complex absolute value written as a product
with its conjugate.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

abbrev Arch := Ω →ₐ[ℚ] ℂ

def view : Arch := IsAlgClosed.lift (R := ℚ)

abbrev conjugation := Complex.conjAe.restrictScalars ℚ

structure Weil (q : ℕ) (x : Ω) : Prop where
  nz : x ≠ 0
  integral : IsIntegral ℤ x
  absolute : ∀ ι : Arch, ι x * conjugation (ι x) = q

def mate (q : ℕ) (x : Ω) := (q : Ω) / x

def angle (q : ℕ) (x : Ω) := x^2 / (q : Ω)

def Marked (q : ℕ) (x : Ω) := IsOfFinOrder (angle q x)

variable {q n : ℕ} {x y ζ : Ω}

lemma nat_int (q : ℕ) : IsIntegral ℤ (q : Ω) := by
  simpa using (isIntegral_algebraMap (A := Ω) (R := ℤ) (x := (q : ℤ)))

lemma cast_ne (h : 0 < q) : (q : Ω) ≠ 0 := Nat.cast_ne_zero.mpr h.ne'

lemma mate_ne (hq : 0 < q) (hx : x ≠ 0) : mate q x ≠ 0 := div_ne_zero (cast_ne hq) hx

lemma mate_mate (hq : 0 < q) (x : Ω) : mate q (mate q x) = x := by
  unfold mate
  rw [div_div_cancel₀ (cast_ne hq)]

lemma mate_mul (q : ℕ) (hx : x ≠ 0) : mate q x * x = q := div_mul_cancel₀ _ hx

lemma mate_map (q : ℕ) (σ : Γ) (x : Ω) : σ (mate q x) = mate q (σ x) := by
  rw [mate,map_div₀,map_natCast,mate]

lemma complex_mate (h : Weil q x) (ι : Arch) : ι (mate q x) = conjugation (ι x) := by
  have hx := (map_ne_zero_iff ι ι.injective).mpr h.nz
  rw [mate,map_div₀,map_natCast,div_eq_iff hx,mul_comm,h.absolute]

lemma mate_in (h : Weil q x) : mate q x ∈ block ⊤ x := by
  have he : IsConjRoot ℚ x (mate q x) := by
    rw [IsConjRoot,← minpoly.algHom_eq view view.injective x,
      ← minpoly.algHom_eq view view.injective (mate q x),complex_mate h]
    exact isConjRoot_of_algEquiv _ conjugation
  obtain ⟨σ,hσ⟩ := he.symm.exists_algEquiv
  exact mem_block.mpr ⟨σ,trivial,hσ⟩

lemma inv_arch (h : IsPrimitiveRoot ζ n) (hn : 0 < n) (ι : Arch) :
    conjugation (ι ζ) = (ι ζ)⁻¹ :=
  (Complex.inv_eq_conj ((h.map_of_injective ι.injective).norm'_eq_one hn.ne')).symm

lemma angle_map (q : ℕ) (σ : Γ) (x : Ω) : σ (angle q x) = angle q (σ x) := by
  rw [angle,map_div₀,map_pow,map_natCast,angle]

end FrobDef
