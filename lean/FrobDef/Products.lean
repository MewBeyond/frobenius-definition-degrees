import FrobDef.PrimeSets
import FrobDef.Representatives

/-!
Product versus sum, including the double estimate for large factors.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {F : Finset ℕ} {z : ℕ → ℕ} {r : ℕ}

lemma small_sum (h : ∀ p ∈ F, 2 ≤ z p) : ∑ p ∈ F, z p ≤ ∏ p ∈ F, z p := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [sum_insert hp,prod_insert hp]
    rcases S.eq_empty_or_nonempty with he|⟨q,hq⟩
    · simp [he]
    have h0 i (hi : i ∈ S) := h i (mem_insert_of_mem hi)
    have h1 := h p (mem_insert_self p S)
    have h2 := (h0 q hq).trans (single_le_sum (f := z) (fun _ _ => Nat.zero_le _) hq)
    have he := ih h0
    nlinarith [Nat.mul_le_mul_left (z p) he]

lemma double_sum (hr : 1 ≤ r) (h : ∀ p ∈ F, 2*r ≤ z p)
    (hf : 2 ≤ F.card) : r * (∑ p ∈ F, z p) ≤ ∏ p ∈ F, z p := by
  obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < F.card)
  have hh q hq := h q (mem_of_mem_erase (a := p) hq)
  have he := small_sum (F := F.erase p) (z := z) (fun i hi => by have := hh i hi; omega)
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (F.erase p).card by
    rw [card_erase_of_mem hp]; omega)
  have h1 := h p hp
  have h2 := (hh q hq).trans (single_le_sum (f := z) (fun _ _ => Nat.zero_le _) hq)
  rw [← add_sum_erase F _ hp,← mul_prod_erase F _ hp]
  nlinarith [Nat.mul_le_mul_left (z p) he]

def Admissible (G : GroupQ) (R p : ℕ) (x : Ω) (z : ℕ) :=
  ∃ b c, column p b ∧ column p c ∧ b ∣ R ∧ enriched G b x ∧
    c ∣ width (slice G R) x ∧ z ≤ b.totient * c

variable {G : GroupQ} {R : ℕ} {x : Ω}

lemma simultaneous (s : Primes F) (hr : 0 < R) (h : Full G R)
    (ok : ∀ p ∈ F, Admissible G R p x (z p)) :
    ∏ p ∈ F, z p ≤ width G x := by
  classical
  unfold Admissible at ok
  choose! b c hb hc hd he hi hv using ok
  have hd' := prod_columns s hb hd
  have he' := enriched_columns s hb he
  have hi' := prod_columns s hc hi
  have H := joint_price h hr hd' he'
  rw [totient_columns s hb,mul_comm] at H
  refine (prod_le_prod' hv).trans ?_
  rw [prod_mul_distrib]
  exact Nat.le_of_dvd (width_pos _ _) ((mul_dvd_mul_left _ hi').trans H)

end FrobDef
