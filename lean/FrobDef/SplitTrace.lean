import FrobDef.TraceValuation
import FrobDef.Scaled
import FrobDef.Invariants

/-!
At a split prime the local orbit is trivial, which forbids a simple marked label.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace BaseField

variable (F : BaseField) {x z : Ω} {m r : ℕ}

lemma split_power (hm : 1 < m) (hp : F.p % m = 1) (hz : z^m = 1) :
    F.place.D ≤ fixes z := by
  have hlt : m < F.p := by
    have := F.hp.two_le
    rcases lt_trichotomy F.p m with h|h|h
    · rw [Nat.mod_eq_of_lt h] at hp; omega
    · rw [h,Nat.mod_self] at hp; omega
    exact h
  have ha : z^F.p = z := by
    calc
      z^F.p = z^(F.p % m + m*(F.p/m)) := by rw [Nat.mod_add_div]
      _ = z := by rw [pow_add,pow_mul,hz,one_pow,mul_one,hp,pow_one]
  have hb (i : ℕ) : z^(F.p^i) = z := by
    induction i with
    | zero => rw [pow_zero,pow_one]
    | succ i ih => rw [pow_succ,pow_mul,ih,ha]
  have hd : ¬ F.p ∣ m := fun d => hlt.not_ge (Nat.le_of_dvd (by omega) d)
  intro σ hs
  obtain ⟨i,hi⟩ := (F.place.local_motion (by omega) hd hz).mp
    (mem_block.mpr ⟨σ,hs,rfl⟩)
  exact mem_fixes.mpr (hi.symm.trans (hb i))

lemma split_angle (hf : Even F.f) (hr : 0 < r) (hp : F.p % (2*r) = 1)
    (ha : angle F.q x ^ r = 1) : width F.place.D x = 1 := by
  let z := x / F.scale
  have he : F.scale * z = x := mul_div_cancel₀ _ F.scale_ne
  have hz : z^(2*r) = 1 := by
    rw [pow_mul,← F.scale_angle hf,he,ha]
  apply Subgroup.relIndex_eq_one.mpr
  intro σ hs
  rw [mem_fixes,← he,map_mul,F.scale_fixed,mem_fixes.mp (F.split_power (by omega) hp hz hs)]

lemma nonsplit_angle (hf : Even F.f) (hr : 0 < r) (ha : IsPrimitiveRoot (angle F.q x) r)
    (hx : x ≠ 0) (h : F.IndexOK x 1) : F.p % (2*r) ≠ 1 := by
  intro hp
  have m : Marked F.q x := isOfFinOrder_iff_pow_eq_one.mpr ⟨r,hr,ha.pow_eq_one⟩
  have hd := F.forced_even hx m h
  rw [F.split_angle hf hr hp ha.pow_eq_one] at hd
  exact (by decide : ¬2 ∣ 1) hd

end BaseField

end FrobDef
