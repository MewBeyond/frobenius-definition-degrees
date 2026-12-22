import FrobDef.PlaneCover
import FrobDef.SingerOrder

/-!
The planar case of Hall's multiplier property and its first-moment identity.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
namespace Singer

variable {F : BaseField} {l q : ℕ} [NeZero l] {S T : Finset (ZMod l)}
    {ζ x : Ω}

omit [NeZero l] in
lemma independent [Fact l.Prime] (h : l = F.q^2+F.q+1) :
    (F.p : ZMod l) ≠ 0 ∧ (F.p : ZMod l) ≠ 1 ∧ ((F.q+1:ℕ) : ZMod l) ≠ 0 := by
  have hp := F.hp.pos
  have hn := away h
  have hq := F.q_two
  refine ⟨fun e => hn.not_ge (Nat.le_of_dvd hp ((ZMod.natCast_eq_zero_iff _ _).mp e)),?_,?_⟩
  · intro e
    have ht := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt hn,ZMod.val_one] at ht
    exact F.hp.ne_one ht
  intro e
  have hu : F.q+1 < l := by nlinarith
  exact hu.not_ge (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp e))

/-- Hall's multiplier theorem for the prime planar parameter. -/
theorem hall [Fact l.Prime] (he : l = F.q^2+F.q+1) (hs : Planar F.q S) :
    ∃ t, dilate F.p S = S.image (fun i => i+t) := by
  have hi := (mul_right_injective₀ (independent he).1).injOn (s := (S : Set (ZMod l)))
  have hv : (dilate F.p S).card = S.card := card_image_of_injOn hi
  obtain ⟨t,ht⟩ := exists_dense hv F.hq hs
  have hh := dense_cover hv hs (all_positive (away he) hs) ht
  refine ⟨t,Eq.symm (eq_of_subset_of_card_le (image_subset_iff.mpr hh) ?_)⟩
  rw [hv,card_image_of_injective _ (add_left_injective t)]

def center (S : Finset (ZMod l)) := ∑ i ∈ S, i

lemma shift_center [Fact l.Prime] (he : l = F.q^2+F.q+1) (hs : Planar F.q S)
    {t : ZMod l} (ht : dilate F.p S = S.image (fun i => i+t)) :
    center S = 0 ↔ t = 0 := by
  obtain ⟨h₀,h₁,h₂⟩ := independent he
  have h := congrArg center ht
  rw [center,center,dilate,sum_image (mul_right_injective₀ h₀).injOn,
    sum_image (add_left_injective t).injOn,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,hs.1] at h
  change (F.p : ZMod l) * center S = center S + ((F.q+1:ℕ):ZMod l) * t at h
  constructor
  · intro hx
    rw [hx,mul_zero,zero_add] at h
    exact (mul_eq_zero.mp h.symm).resolve_left h₂
  intro h'
  rw [h',mul_zero,add_zero] at h
  exact (mul_eq_zero.mp (show ((F.p:ZMod l)-1) * center S = 0 by rw [sub_one_mul,h,sub_self])).resolve_left
    (sub_ne_zero.mpr h₁)

end Singer

end FrobDef
