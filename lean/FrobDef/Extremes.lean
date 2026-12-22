import FrobDef.Boxes

/-!
The half-turn is absent. The positive extremal difference has exactly one
representation, including for a support of size two.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {p : ℕ} [Fact p.Prime] {a : ZMod p → ℤ} {c : ZMod p} {v : ZMod p → ℤ}

lemma Narrow.injective (h : Narrow (occupied a) c v) : Function.Injective v := by
  intro i j e
  apply mul_left_cancel₀ h.unit
  rw [← h.reduce,← h.reduce,e]

lemma Narrow.hole (h : Narrow (occupied a) c v) : ∃ j ≠ 0, corr a j = 0 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  let b : ℤ := ↑(p / 2)
  have bh : -(p : ℤ) < 2*b ∧ 2*b ≤ (p : ℤ) := by unfold b; omega
  refine ⟨(b : ZMod p) / c,?_,?_⟩
  · apply div_ne_zero _ h.unit
    intro he
    have hb := short_inj (p := p) bh (v := 0) (by omega) (by rw [he,Int.cast_zero])
    unfold b at hb
    omega
  apply sum_eq_zero
  intro i _
  by_contra hh
  have hi : i ∈ occupied a :=
    (mem_occ _).mpr (right_ne_zero_of_mul hh)
  have hj : i + (b : ZMod p) / c ∈ occupied a := (mem_occ _).mpr (left_ne_zero_of_mul hh)
  have hb := h.bound hj hi
  have he : v (i + b/c) - v i = b := by
    apply short_inj (p := p) (by omega) bh
    rw [Int.cast_sub,h.reduce,h.reduce,mul_add,add_sub_cancel_left,mul_div_cancel₀ _ h.unit]
  rw [he] at hb; unfold b at hb
  omega

lemma Narrow.extreme (h : Narrow (occupied a) c v) (i j : ZMod p)
    (hi : i ∈ occupied a) (hj : j ∈ occupied a)
    (hmin : ∀ x ∈ occupied a, v i ≤ v x)
    (hmax : ∀ x ∈ occupied a, v x ≤ v j) : corr a (j-i) ≠ 0 := by
  unfold corr
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · rw [add_sub_cancel]
    exact mul_ne_zero ((mem_occ _).mp hj) ((mem_occ _).mp hi)
  intro k _ hki
  by_contra hh
  have hk : k ∈ occupied a := (mem_occ _).mpr (right_ne_zero_of_mul hh)
  have ht : k+(j-i) ∈ occupied a := (mem_occ _).mpr (left_ne_zero_of_mul hh)
  have he := h.same ht hk hj hi (by abel)
  have := hmin _ hk
  have := hmax _ ht
  exact hki (h.injective (by omega))

end FrobDef
