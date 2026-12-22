import FrobDef.FixedReduction
import FrobDef.SignTest

/-!
If a cyclotomic integer has positive valuation away from the conductor, a new integral
element has valuation smaller by exactly one. Iterate to prove integrality of the value.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
namespace BaseField

variable {F : BaseField} {S : Finset ℕ} {l m R t M : ℕ} {J : Family}
    {A : Multiset Ω} {x y ζ : Ω}

lemma val_sub (hx : x ≠ 0) (hy : y ≠ 0) (h : F.val x < F.val y) :
    x - y ≠ 0 ∧ F.val (x-y) = F.val x := by
  have he : x-y ≠ 0 := sub_ne_zero.mpr (fun e => h.ne (congrArg _ e))
  have hv := F.triangle hx (neg_ne_zero.mpr hy) (by rwa [← sub_eq_add_neg])
  rw [← sub_eq_add_neg,F.val_neg,min_eq_left h.le] at hv
  have hr := F.triangle he hy (by rwa [sub_add_cancel])
  rw [sub_add_cancel,min_le_iff] at hr
  exact ⟨he,le_antisymm (hr.resolve_right h.not_ge) hv⟩

lemma lower_value (hp : l.Prime) (hn : F.p ≠ l) (hx : Fixed l x)
    (hi : IsIntegral ℤ x) (hx0 : x ≠ 0) (hv : 0 < F.val x) :
    ∃ y, Fixed l y ∧ IsIntegral ℤ y ∧ y ≠ 0 ∧ F.val x = F.val y + 1 := by
  obtain ⟨y,hy,he,hu⟩ := integral_step F.hp hp hn hx hi
  have h : 1 < F.p^l.totient := one_lt_pow₀ F.hp.one_lt (Nat.totient_pos.mpr hp.pos).ne'
  have hl : F.val x < F.val (x^(F.p^l.totient)) := by
    rw [F.val_pow hx0]
    exact lt_mul_of_one_lt_left hv (by exact_mod_cast h)
  obtain ⟨h0,hv'⟩ := val_sub hx0 (pow_ne_zero _ hx0) hl
  rw [hu] at h0 hv'
  have hy0 := right_ne_zero_of_mul h0
  rw [F.add (cast_ne F.hp.pos) hy0,F.normal,add_comm] at hv'
  exact ⟨y,he,hy,hy0,hv'.symm⟩

theorem integral_value (F : BaseField) (hp : l.Prime) (hn : F.p ≠ l)
    (hx : Fixed l x) (hi : IsIntegral ℤ x) (hx0 : x ≠ 0) :
    ∃ k : ℕ, F.val x = k := by
  obtain ⟨a,ha⟩ := exists_nat_gt (F.val x)
  induction a generalizing x with
  | zero =>
    rw [Nat.cast_zero] at ha
    exact False.elim ((F.integral hx0 hi).not_gt ha)
  | succ a ih =>
    rcases (F.integral hx0 hi).eq_or_lt with h|h
    · exact ⟨0,by rw [Nat.cast_zero,h]⟩
    obtain ⟨y,hy,hi',hy0,he⟩ := lower_value hp hn hx hi hx0 h
    rw [Nat.cast_succ,he] at ha
    obtain ⟨k,hk⟩ := ih hy hi' hy0 (by linarith)
    exact ⟨k+1,by rw [Nat.cast_succ,he,hk]⟩

end BaseField

end FrobDef
