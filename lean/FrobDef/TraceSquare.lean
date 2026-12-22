import FrobDef.SmallOrders
import FrobDef.Discrepancy

/-!
Rationality of the isolated trace and three square tests for its possible orders.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000
open scoped Classical
variable {A : Multiset Ω} {x z : Ω} {q n : ℕ}

lemma Isolated.trace_square (h : Isolated q A x) (a : Sound q A)
    (he : (x + mate q x)^2 = (n : Ω)) : IsSquare n := by
  have hf : x + mate q x ∈
      IntermediateField.fixedField (⊥ : IntermediateField ℚ Ω).fixingSubgroup := by
    apply (IntermediateField.mem_fixedField_iff _ _).mpr
    intro σ _
    have hy : σ x ∈ block ⊤ x := mem_block.mpr ⟨σ,trivial,rfl⟩
    rw [map_add,mate_map]
    obtain ⟨hx,hm,_,_,_,onlyPair⟩ := h
    rcases onlyPair _ (a.closed hx hy) (hm.move hy) with H|H
    · rw [H]
    rw [H,mate_mate a.positive,add_comm]
  rw [InfiniteGalois.fixedField_fixingSubgroup,IntermediateField.mem_bot] at hf
  obtain ⟨b,hb⟩ := hf
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨b,(algebraMap ℚ Ω).injective ?_⟩
  rw [map_natCast,map_mul,hb,← sq,he]

lemma Isolated.test_square (h : Isolated q A x) (a : Sound q A)
    (he : (angle q x + 1)^2 = (n : Ω) * angle q x) : IsSquare (n*q) := by
  apply h.trace_square a
  have hx := a.nz h.1
  have hq := cast_ne a.positive
  have hn : angle q x ≠ 0 := div_ne_zero (pow_ne_zero _ hx) hq
  have ht : (x + mate q x)^2 * angle q x = (q : Ω) * (angle q x + 1)^2 := by
    unfold mate angle
    field_simp
  apply mul_right_cancel₀ hn
  rw [ht,he,Nat.cast_mul]
  ring

lemma square_third (h : IsPrimitiveRoot z 3) : (z+1)^2 = (1 : ℕ) * z := by
  have hn := sub_ne_zero.mpr (h.ne_one (by decide))
  apply mul_left_cancel₀ hn
  push_cast
  linear_combination h.pow_eq_one

lemma square_fourth (h : IsPrimitiveRoot z 4) : (z+1)^2 = (2 : ℕ) * z := by
  have he := (h.pow (by decide) (show 4 = 2*2 from rfl)).eq_neg_one_of_two_right
  push_cast
  linear_combination he

lemma square_sixth (h : IsPrimitiveRoot z 6) : (z+1)^2 = (3 : ℕ) * z := by
  have he := (h.pow (by decide) (show 6 = 3*2 from rfl)).eq_neg_one_of_two_right
  have hn : z+1 ≠ 0 := by
    intro e
    have h2 := h.dvd_of_pow_eq_one 2 (show z^2 = 1 by
      rw [eq_neg_of_add_eq_zero_left e]
      norm_num)
    exact (by decide : ¬6 ∣ 2) h2
  apply mul_left_cancel₀ hn
  push_cast
  linear_combination he

end FrobDef
