import FrobDef.Energy

/-!
The mean shift gives a strict bound. Integer coefficients also bound the absolute sum by
the sum of the squares.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {l q : ℕ} [NeZero l] {a : ZMod l → ℤ}

def squares (a : ZMod l → ℤ) : ℤ := ∑ i, (a i)^2

lemma strict_row (h : Flat a q) (hq : 0 < q) :
    ∃ b : ℤ, squares (fun j => a j-b) < 2*(q:ℤ) := by
  by_contra! e
  have he := sum_le_sum (s := univ) (fun j _ => show 2*(q:ℤ) ≤ energy a (a j) from e _)
  rw [ordered_gap h,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at he
  linarith

lemma abs_sum_le_squares (a : ZMod l → ℤ) : |∑ i, a i| ≤ squares a := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine sum_le_sum fun i _ => ?_
  by_cases hi : a i = 0
  · simp [hi]
  have hu : 1 ≤ |a i| := by have := abs_pos.mpr hi; omega
  exact le_trans (le_mul_of_one_le_left (abs_nonneg _) hu)
    (by rw [← sq,sq_abs])

lemma support_squares (a : ZMod l → ℤ) : ((occupied a).card:ℤ) ≤ squares a := by
  rw [show ((occupied a).card:ℤ) = ∑ _ ∈ occupied a, (1:ℤ) by simp]
  refine le_trans (b := ∑ i ∈ occupied a, (a i)^2) (sum_le_sum fun i hi => ?_)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sq_nonneg _)
  have := sq_pos_of_ne_zero ((mem_occ i).mp hi)
  omega

lemma gap_id (h : Flat a q) :
    (∑ i, a i)^2 - q = (l:ℤ) * (squares a - q) := by
  unfold squares
  linear_combination - parseval_gap h

lemma gap_nonnegative (h : Flat a q) (hl : q < l) : (q:ℤ) ≤ squares a := by
  by_contra! e
  have ht : squares a - q ≤ -1 := by omega
  have he := mul_le_mul_of_nonneg_left ht (Int.natCast_nonneg l)
  rw [← gap_id h] at he
  nlinarith [sq_nonneg (∑ i, a i)]

end FrobDef
