import FrobDef.Count

/-!
Terms supported on primes below the square root disappear in the prime-count
normalization.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
open Real
namespace Primes

lemma sqrt_top : Tendsto sqrt atTop atTop := by
  simpa only [← sqrt_eq_rpow] using tendsto_rpow_atTop (y := 1/2) (by norm_num)

lemma log_over_root : Tendsto (fun x : ℝ => log x / √x) atTop (𝓝 0) := by
  simpa only [← sqrt_eq_rpow] using
    (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero

def mass (w : ℝ → ℕ → ℝ) (x : ℝ) := (∑ l ∈ box allP x, w x l) * (log x / x)

variable {u v : ℝ → ℕ → ℝ} {C x δ : ℝ}

lemma shallow_bound (hx : 1 ≤ x) (hc : 0 ≤ C)
    (hb : ∀ l ∈ box allP x, |u x l - v x l| ≤ C)
    (h : ∀ l ∈ box allP x, √x < (l : ℝ) → u x l = v x l) :
    |mass u x - mass v x| ≤ 2*C*(log x / √x) := by
  have hr := one_le_sqrt.mpr hx
  have h0 : 0 < √x := by linarith
  rw [mass,mass,← sub_mul,← sum_sub_distrib,abs_mul,abs_of_nonneg (log_ratio_pos hx)]
  have hsub : ((box allP x).filter fun l : ℕ => (l : ℝ) ≤ √x).card ≤ ⌊√x⌋₊ + 1 := by
    apply le_trans (b := (range (⌊√x⌋₊ + 1)).card) _ (card_range _).le
    exact card_le_card fun l hl =>
      mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (mem_filter.mp hl).2))
  have hcnt : (((box allP x).filter fun l : ℕ => (l : ℝ) ≤ √x).card : ℝ) ≤ 2*√x := by
    refine (Nat.cast_le (α := ℝ) |>.mpr hsub).trans ?_
    rw [Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (sqrt_nonneg x)]
  calc
    _ ≤ (∑ l ∈ box allP x, if (l : ℝ) ≤ √x then C else 0) * (log x / x) := by
      apply mul_le_mul_of_nonneg_right _ (log_ratio_pos hx)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl => ?_)
      split
      · exact hb _ hl
      · rename_i he
        simp [h l hl (lt_of_not_ge he)]
    _ ≤ (2*√x*C)*(log x/x) := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcnt hc) (log_ratio_pos hx)
    _ = _ := by
      have h1 : 0 < x := by linarith
      field_simp
      rw [sq_sqrt h1.le]
      ring

lemma transfer (hc : 0 ≤ C)
    (hb : ∀ᶠ x in atTop, ∀ l ∈ box allP x, |u x l - v x l| ≤ C)
    (h : ∀ᶠ x in atTop, ∀ l ∈ box allP x, √x < (l : ℝ) → u x l = v x l)
    (hv : Tendsto (mass v) atTop (𝓝 δ)) : Tendsto (mass u) atTop (𝓝 δ) := by
  have he : Tendsto (fun x => mass u x - mass v x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have ht := log_over_root.const_mul (2*C)
    rw [mul_zero] at ht
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
    filter_upwards [eventually_ge_atTop 1,hb,h] with x hx hx' hx''
    exact shallow_bound hx hc hx' hx''
  simpa using he.add hv

end Primes

end FrobDef
