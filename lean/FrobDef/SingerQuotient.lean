import FrobDef.SingerPolynomial

/-!
Solve the two polynomial equations for a prescribed nonidentity quotient and verify the
exponents.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
namespace Singer

variable {F : BaseField} {l q : ℕ} {K : Type} [Field K] {z c u v : K}
    {ζ x : Ω}

variable [CharP K F.p]

lemma solution (he : l = F.q^2+F.q+1) (hc : IsPrimitiveRoot c l) :
    Line F.q ((1-c^(F.q+1))/(c^(F.q+1)-c)) := by
  letI : Fact F.p.Prime := ⟨F.hp⟩
  have h0 : 0 < l := by omega
  have hc0 := hc.ne_zero h0.ne'
  have hu : (c^(F.q+1))^F.q = c⁻¹ := by
    rw [← pow_mul,← mul_left_inj' hc0,inv_mul_cancel₀ hc0,← pow_succ,
      show (F.q+1)*F.q+1 = l by rw [he]; ring,hc.pow_eq_one]
  have hs := nonzero_slope F.hq he hc
  have hv : (1-c^(F.q+1))^F.q = 1-c⁻¹ := by
    rw [BaseField.q,sub_pow_expChar_pow,one_pow]; exact congrArg (1-·) hu
  have hd : (c^(F.q+1)-c)^F.q = c⁻¹-c^F.q := by
    rw [BaseField.q,sub_pow_expChar_pow]; exact congrArg (·-c^F.q) hu
  have hb : c⁻¹-c^F.q ≠ 0 := hd ▸ pow_ne_zero F.q hs
  rw [Line,pow_succ,div_pow,hv,hd]
  have h₁ : 1-c^(F.q+1) ≠ 0 := by
    exact ne_of_eq_of_ne (b := (c⁻¹-c^F.q)*c)
      (by rw [sub_mul,inv_mul_cancel₀ hc0,pow_succ]) (mul_ne_zero hb hc0)
  have h₂ : (1-c⁻¹)/(c⁻¹-c^F.q) = (c-1)/(1-c^(F.q+1)) := by
    rw [div_eq_div_iff hb h₁,pow_succ]
    field_simp
  rw [h₂,div_mul_div_cancel₀ h₁,← add_div,div_add_one hs]
  ring

lemma ratio (he : l = F.q^2+F.q+1) (hc : IsPrimitiveRoot c l) :
    ∃! z, Line F.q z ∧ Line F.q (z*c) := by
  have hz := solution he hc
  have hs := nonzero_slope F.hq he hc
  refine ⟨_,⟨hz,(linear_condition hz).mpr (mul_div_cancel₀ _ hs)⟩,?_⟩
  intro y hy
  rw [eq_div_iff hs,mul_comm]
  exact (linear_condition hy.1).mp hy.2

end Singer

end FrobDef
