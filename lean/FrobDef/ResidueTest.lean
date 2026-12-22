import FrobDef.TestReduction

/-!
The coefficient sum produces a quadratic-residue obstruction at small primes. Apply it
to five over the field of two elements.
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

lemma residue_test (hp : l.Prime) (h : F.Eligible J l) :
    ∃ t : ZMod l, t^2 = F.q := by
  letI : Fact l.Prime := ⟨hp⟩
  obtain ⟨ζ,hz⟩ := primitive hp.pos
  obtain ⟨x,hx,he,_⟩ := h
  obtain ⟨a,ha⟩ := as_sum hp hz he.ge hx.integral
  have hg := congrArg (Int.cast (R := ZMod l)) (gap_id (expansion_flat hz hx ha))
  simp only [Int.cast_sub,Int.cast_pow,Int.cast_natCast,Int.cast_mul,ZMod.natCast_self,
    zero_mul] at hg
  exact ⟨_,sub_eq_zero.mp hg⟩

lemma nonsquare_two (hq : F.q = 2) : ¬ Even F.f := by
  intro he
  obtain ⟨b,hb,he'⟩ := F.square_base he
  nlinarith

lemma five_test (hq : F.q = 2) : ¬ F.Eligible J 5 := by
  intro he
  obtain ⟨t,ht⟩ := residue_test (by decide) he
  rw [hq,Nat.cast_ofNat] at ht
  exact (show ∀ t : ZMod 5, t^2 ≠ 2 by decide) t ht

lemma only_seven (hq : F.q = 2) (hp : l.Prime) (h5 : 5 ≤ l) (hn : F.p ≠ l)
    (he : F.Eligible J l) : l = 7 ∧ J ≠ .supersingular := by
  have ha : ¬ (F.threshold < l ∨ J = .supersingular) := fun h =>
    nonsquare_two hq ((test_iff hp h5 hn h).mp he).1
  rw [threshold,if_neg (nonsquare_two hq),hq,not_or] at ha
  refine ⟨?_,ha.2⟩
  have hi : l ≠ 5 := by rintro rfl; exact five_test hq he
  have hh : l ≠ 6 := by rintro rfl; exact (by decide : ¬Nat.Prime 6) hp
  norm_num at ha
  omega

end BaseField

end FrobDef
