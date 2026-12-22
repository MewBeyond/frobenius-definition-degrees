import FrobDef.FieldData

/-!
Compare the six-box bound with an arithmetic threshold, quadratic for odd exponents and
a power of two for even exponents.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace BaseField

def threshold (F : BaseField) :=
  if Even F.f then 2^(F.q-1) else F.q^2 + F.q + 1

variable (F : BaseField) {l q : ℕ}

lemma q_two : 2 ≤ F.q :=
  F.hp.two_le.trans (Nat.le_self_pow F.hf.ne' F.p)

lemma exp_ge (h : 5 ≤ q) : 3*q ≤ 2^(q-1) := by
  induction q, h using Nat.le_induction with
  | base => decide
  | succ q h ih =>
    rw [Nat.add_sub_cancel,← Nat.sub_add_cancel (show 1 ≤ q from by omega),
      pow_succ,Nat.add_sub_cancel] at *
    omega

lemma square_base (he : Even F.f) :
    ∃ b : ℕ, 2 ≤ b ∧ b^2 = F.q := by
  refine ⟨F.p^(F.f/2),?_,?_⟩
  · have := even_iff_two_dvd.mp he
    have := F.hf
    exact F.hp.two_le.trans (Nat.le_self_pow (by omega : F.f/2 ≠ 0) F.p)
  rw [← pow_mul,Nat.div_mul_cancel (even_iff_two_dvd.mp he),q]

lemma square_threshold {b : ℕ} (hb : 2 ≤ b) (he : b^2 = q) (hl : l.Prime)
    (ht : 2^(q-1) < l) : 2*q + b ≤ l := by
  have hn : b ≤ q := by rw [← he]; exact Nat.le_self_pow (by decide) b
  by_cases h : 5 ≤ q
  · have := exp_ge h
    omega
  have hh : b = 2 := by nlinarith
  subst b
  norm_num at he
  subst q
  norm_num at ht
  by_contra e
  have : l = 9 := by omega
  subst l
  revert hl
  decide

lemma threshold_le : F.threshold ≤ 6^(2*F.q) := by
  rw [threshold]
  split
  · exact le_trans (Nat.pow_le_pow_left (by decide : 2 ≤ 6) _)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have he (n : ℕ) : n^2+n+1 ≤ 6^(2*n) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.mul_succ,pow_add]
      nlinarith
  exact he _

end BaseField

end FrobDef
