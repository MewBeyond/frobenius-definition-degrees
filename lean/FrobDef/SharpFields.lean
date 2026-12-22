import FrobDef.Cutoff
import FrobDef.RigidSupport
import FrobDef.Unramified

/-!
Combine the integral gap and the unique-difference argument in the two parity cases.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace BaseField

variable {l : ℕ} {ζ x : Ω} (F : BaseField)

lemma square_forces_even (hl : l.Prime) (hn : F.p ≠ l) {b : ℤ}
    (hb : b^2 = (F.q : ℤ)) : Even F.f := by
  have hi : Fixed (l^1) (b:Ω) := fun σ _ => map_intCast σ _
  apply fixed_marked_even F.hp hl hn hi
  have hv : (b:Ω)^2 = F.q := by exact_mod_cast hb
  change Marked F.q (b:Ω)
  apply isOfFinOrder_iff_pow_eq_one.mpr
  exact ⟨1,by decide,by rw [pow_one,angle,hv,div_self F.nonzero]⟩

lemma sharp_energy [Fact l.Prime] {a : ZMod l → ℤ} (h : Flat a F.q)
    (hb : squares a < 2*(F.q:ℤ)) (hn : F.p ≠ l) (ht : F.threshold < l) :
    Even F.f ∧ squares a = F.q := by
  rw [threshold] at ht
  have hl : l.Prime := Fact.out
  split at ht
  · rename_i he
    obtain ⟨b,hb',heq⟩ := F.square_base he
    have hu := square_threshold hb' heq hl ht
    exact ⟨he,square_gap h hl (by omega) hb heq hu⟩
  have hd := quadratic_gap h F.q_two hb ht
  have hs := gap_id h
  rw [hd,sub_self,mul_zero,sub_eq_zero] at hs
  exact ⟨F.square_forces_even hl hn hs,hd⟩

theorem sharp_rigid (hl : l.Prime) (hz : IsPrimitiveRoot ζ l) (hw : Weil F.q x)
    (hf : Fixed l x) (hn : F.p ≠ l) (ht : F.threshold < l) :
    Even F.f ∧ ∃ b : ℤ, ∃ j : ℕ, x = (b:Ω) * ζ^j ∧ b^2 = (F.q:ℤ) := by
  letI : Fact l.Prime := ⟨hl⟩
  obtain ⟨a,ha⟩ := as_sum hl hz hf hw.integral
  obtain ⟨b,hb⟩ := strict_row (expansion_flat hz hw ha) F.hq
  have he := remove_common hl hz ha b
  obtain ⟨hv,hs⟩ := F.sharp_energy (expansion_flat hz hw he) hb hn ht
  rw [threshold,if_pos hv] at ht
  obtain ⟨i,hi,hi'⟩ := sharp_autocorrelation hz hw he hs ht
  exact ⟨hv,a i-b,i.val,hi,hi'⟩

end BaseField

end FrobDef
