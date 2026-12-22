import FrobDef.Spectrum

/-!
A rationally spanning integral model. Local finiteness is required only for individual
integral elements. No field of definition is supplied.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

structure IntegralAction where
  carrier : Type
  frob : carrier → carrier
  rank : ℕ
  linear : Module.End ℚ (Fin rank → ℚ)
  coord : carrier → Fin rank → ℚ
  faithful : Function.Injective coord
  equivariant : ∀ a, coord (frob a) = linear (coord a)
  generators : Finset carrier
  spans : Submodule.span ℚ (coord '' (generators : Set carrier)) = ⊤
  localFinite : ∀ a, ∃ m : ℕ, 0 < m ∧ frob^[m] a = a

namespace IntegralAction

variable (D : IntegralAction)

def descends (n : ℕ) := ∀ a, D.frob^[n] a = a

def invariantRank (n : ℕ) := Module.finrank ℚ (LinearMap.ker (D.linear^n - 1))

lemma coordinates (n : ℕ) (a : D.carrier) :
    D.coord (D.frob^[n] a) = (D.linear^n) (D.coord a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',D.equivariant,ih,pow_succ',Module.End.mul_apply]

lemma suffices_on_generators (n : ℕ)
    (h : ∀ x ∈ D.generators, D.frob^[n] x = x) : D.linear^n = 1 := by
  apply LinearMap.ext_on D.spans
  rintro _ ⟨x,hx,rfl⟩
  rw [← D.coordinates,h x hx]; rfl

lemma trivial_iff (n : ℕ) : D.descends n ↔ D.linear^n = 1 := by
  refine ⟨fun h => D.suffices_on_generators n (fun a _ => h a),fun h x => ?_⟩
  apply D.faithful
  rw [D.coordinates,h]; rfl

lemma rank_iff (n : ℕ) : D.descends n ↔ D.invariantRank n = D.rank := by
  rw [D.trivial_iff,← sub_eq_zero,← LinearMap.ker_eq_top,invariantRank]
  constructor
  · intro h
    rw [h,finrank_top,Module.finrank_pi,Fintype.card_fin]
  · intro h
    exact Submodule.eq_top_of_finrank_eq (by
      rw [h,Module.finrank_pi,Fintype.card_fin])

lemma common : ∃ n, 0 < n ∧ D.descends n := by
  classical
  choose m hm he using D.localFinite
  refine ⟨D.generators.lcm m,Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr
    fun a _ => (hm a).ne'),(D.trivial_iff _).mpr (D.suffices_on_generators _ ?_)⟩
  intro a ha
  obtain ⟨j,hj⟩ := Finset.dvd_lcm (f := m) ha
  rw [hj,Function.iterate_mul,Function.iterate_fixed (he a)]

open scoped Classical in
def fieldDegree := Nat.find D.common

lemma degree_spec : 0 < D.fieldDegree ∧ D.descends D.fieldDegree := by
  classical
  exact Nat.find_spec D.common

lemma degree_min {n : ℕ} (hn : 0 < n) (h : D.descends n) : D.fieldDegree ≤ n := by
  classical
  exact Nat.find_min' D.common ⟨hn,h⟩

end IntegralAction

end FrobDef
