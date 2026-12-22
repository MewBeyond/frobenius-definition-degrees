import FrobDef.PrimeScale

/-!
Finite Riemann sums with an explicit endpoint error per prime.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
open Real
namespace Primes

variable {b : ℕ → Prop} {x : ℝ} {n l : ℕ}

def grid (b : ℕ → Prop) (n : ℕ) (x : ℝ) :=
  (∑ i ∈ range n, count b (x * mesh n i)) / n

lemma visits (hn : 0 < n) (hx : 0 < x) (hl : l ∈ box b x) :
    (∑ i ∈ range n, if (l : ℝ) ≤ x * mesh n i then (1:ℝ) else 0) =
      (⌊(1 - (l:ℝ) / x) * n⌋₊ : ℝ) + 1 := by
  let y := (1 - (l:ℝ) / x) * n
  obtain ⟨hp,_,hl'⟩ := in_box.mp hl
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h0 : 0 < (l:ℝ) := by exact_mod_cast hp.pos
  have hy : 0 ≤ y := mul_nonneg (sub_nonneg.mpr ((div_le_one hx).mpr hl')) hn'.le
  have ht : ⌊y⌋₊ < n := (Nat.floor_lt hy).mpr
    (mul_lt_of_lt_one_left hn' (sub_lt_self _ (div_pos h0 hx)))
  have he : ((range n).filter fun i => (l:ℝ) ≤ x * mesh n i) = range (⌊y⌋₊+1) := by
    ext i
    rw [mem_filter,mem_range,mem_range,Nat.lt_succ_iff]
    have hh : ((l:ℝ) ≤ x * mesh n i) ↔ i ≤ ⌊y⌋₊ := by
      rw [← div_le_iff₀' hx,mesh,le_sub_comm,div_le_iff₀ hn',Nat.le_floor_iff hy]
    rw [hh,and_iff_right_iff_imp]
    exact fun h => h.trans_lt ht
  rw [sum_boole,he,card_range,Nat.cast_add,Nat.cast_one]

lemma grid_sum (b : ℕ → Prop) (n : ℕ) (hx : 0 < x) :
    (∑ i ∈ range n, count b (x * mesh n i)) =
      ∑ l ∈ box b x, ∑ i ∈ range n, if (l : ℝ) ≤ x * mesh n i then (1:ℝ) else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have h : x * mesh n i ≤ x := mul_le_of_le_one_right hx.le (mesh_range hi).2
  have e : ((box b x).filter fun l : ℕ => (l : ℝ) ≤ x * mesh n i) = box b (x*mesh n i) := by
    ext l
    simp only [mem_filter,in_box]
    exact ⟨fun ⟨⟨hp,hb,_⟩,hl⟩ => ⟨hp,hb,hl⟩,fun ⟨hp,hb,hl⟩ => ⟨⟨hp,hb,hl.trans h⟩,hl⟩⟩
  rw [sum_boole,e,count]

lemma grid_error (b : ℕ → Prop) (hn : 0 < n) (hx : 0 < x) :
    slack b x ≤ grid b n x ∧ grid b n x ≤ slack b x + count b x / n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold grid slack
  rw [grid_sum b n hx,le_div_iff₀ hn',div_le_iff₀ hn',add_mul,div_mul_cancel₀ _ hn'.ne',
    sum_mul,show count b x = ∑ _ ∈ box b x, (1:ℝ) by simp [count],← sum_add_distrib]
  constructor
  · refine sum_le_sum fun l hl => ?_
    rw [visits hn hx hl]
    exact (Nat.lt_floor_add_one _).le
  refine sum_le_sum fun l hl => ?_
  rw [visits hn hx hl]
  exact add_le_add_right (Nat.floor_le (mul_nonneg (sub_nonneg.mpr
    ((div_le_one hx).mpr (in_box.mp hl).2.2)) hn'.le)) _

end Primes

end FrobDef
