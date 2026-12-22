import FrobDef.SpectralFlat

/-!
The ordered-pair form of the Parseval gap. The division by two in the unordered form
does not require choosing an ordering on residues.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {p q : ℕ} [NeZero p] {a : ZMod p → ℤ}

def energy (a : ZMod p → ℤ) (t : ℤ) := ∑ i, (a i - t)^2

lemma zero_shift (a : ZMod p → ℤ) : corr a 0 = ∑ i, (a i)^2 := by simp [corr,sq]

lemma energy_row (a : ZMod p → ℤ) (t : ℤ) :
    energy a t = corr a 0 - 2*t*(∑ i, a i) + (p : ℤ)*t^2 := by
  unfold energy
  simp_rw [show ∀ x : ℤ, (x-t)^2 = x^2 - 2*t*x + t^2 by intro; ring]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,zero_shift,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul]

lemma parseval_gap (h : Flat a q) :
    (p : ℤ) * ∑ i, (a i)^2 - (∑ i, a i)^2 = ((p : ℤ)-1)*q := by
  have he := h 0
  rw [if_pos rfl,zero_shift] at he
  linarith

lemma ordered_gap (h : Flat a q) :
    ∑ j, energy a (a j) = 2 * ((p : ℤ)-1)*q := by
  simp_rw [energy_row]
  rw [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul,← sum_mul,← mul_sum,← mul_sum,zero_shift]
  linear_combination 2 * parseval_gap h

lemma light_row (h : Flat a q) : ∃ j, energy a (a j) ≤ 2*(q : ℤ) := by
  by_contra! e
  have hlt := sum_lt_sum_of_nonempty univ_nonempty (fun j _ => e j)
  rw [ordered_gap h,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hlt
  linarith

def occupied (a : ZMod p → ℤ) := univ.filter (fun i => a i ≠ 0)

@[simp] lemma mem_occ (i : ZMod p) : i ∈ occupied a ↔ a i ≠ 0 := by simp [occupied]

lemma gap_support (h : Flat a q) :
    ∃ b : ℤ, (occupied (fun i => a i-b)).card ≤ 2*q := by
  obtain ⟨j,hj⟩ := light_row h
  let A := occupied (fun i => a i - a j)
  have ht : ∑ _ ∈ A, (1 : ℤ) ≤ ∑ i ∈ A, (a i - a j)^2 := by
    apply sum_le_sum
    intro i hi
    have hp := sq_pos_of_ne_zero (show a i - a j ≠ 0 from (mem_occ _).mp hi)
    omega
  have he : ∑ i ∈ A, (a i - a j)^2 ≤ energy a (a j) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; exact sq_nonneg _)
  have hv := ht.trans (he.trans hj)
  rw [sum_const,nsmul_eq_mul,mul_one] at hv
  exact ⟨a j,by change A.card ≤ _; exact_mod_cast hv⟩

end FrobDef
