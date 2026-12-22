import FrobDef.SplitTrace

/-!
Field dependence of the four possible isolated orders. Quotient three has a second source.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000
open scoped Classical

namespace BaseField

variable (F : BaseField)

def TracePeriod (r : ℕ) : Prop :=
  (r = 2 ∧ (Odd F.f ∨ F.p % 4 ≠ 1)) ∨
  (r = 3 ∧ Even F.f ∧ F.p % 3 ≠ 1) ∨
  (r = 4 ∧ Odd F.f ∧ F.p = 2) ∨
  (r = 6 ∧ Odd F.f ∧ F.p = 3)

def QuotientTable (g n : ℕ) : Prop :=
  n = 1 ∨ F.TracePeriod n ∨ (n = 3 ∧ Odd F.f ∧ F.p = 3 ∧ 3 ≤ g)

lemma trace_period_pos {r : ℕ} (h : F.TracePeriod r) : 0 < r := by
  unfold TracePeriod at h
  omega

end BaseField

lemma Isolated.trace_period {F : BaseField} {A : Multiset Ω} {x : Ω}
    (h : Isolated F.q A x) (a : Sound F.q A) (i : F.Consistent A) :
    F.TracePeriod (orderOf (angle F.q x)) := by
  have data := h
  obtain ⟨hm,_,_,single,_,_⟩ := data
  have hi := i x hm
  rw [single] at hi
  have hx := a.nz hm
  have u := IsPrimitiveRoot.orderOf (angle F.q x)
  rcases h.orders a with e|e|e|e <;> rw [e] at u
  · refine Or.inl ⟨e,or_iff_not_imp_left.mpr (fun hf => ?_)⟩
    exact F.nonsplit_angle (Nat.not_odd_iff_even.mp hf) (by decide) u hx hi
  · have he := h.test_square a (square_third u)
    rw [one_mul] at he
    have hf := BaseField.prime_power_parity F.hp he
    have hp := F.nonsplit_angle hf (by decide) u hx hi
    refine Or.inr (Or.inl ⟨e,hf,?_⟩)
    have := F.hp.eq_two_or_odd
    omega
  · exact Or.inr (Or.inr (Or.inl ⟨e,F.trace_prime Nat.prime_two
      (h.test_square a (square_fourth u))⟩))
  exact Or.inr (Or.inr (Or.inr ⟨e,F.trace_prime Nat.prime_three
    (h.test_square a (square_sixth u))⟩))

end FrobDef
