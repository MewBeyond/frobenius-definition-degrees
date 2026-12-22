import FrobDef.AsymptoticScale

/-!
The cube-root error and the logarithmic correction vanish on the extremal scale.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
open Real Primes
namespace Extremal

def errorFactor (L C : ℕ) := 2*((L:ℝ) + 2 + (cap C:ℝ))

lemma loss_bigO (L C : ℕ) :
    ∀ᶠ g : ℕ in atTop, loss L C g ≤ errorFactor L C * cubeCut g * log g := by
  filter_upwards [eventually_ge_atTop (cap C)] with g hg
  have h0 : 0 < (cap C:ℝ) := by exact_mod_cast cap_pos C
  have hg' : (cap C:ℝ) ≤ g := by exact_mod_cast hg
  have h1 := h0.trans_le hg'
  have hh := log_le_log h0 hg'
  rw [loss,errorFactor,log_mul h0.ne' h1.ne']
  have hr : 0 ≤ ((L:ℝ) + 2 + cap C) * cubeCut g :=
    mul_nonneg (by positivity) (zero_le_one.trans (cube_one ((cap_pos C).trans_le hg)))
  linarith [mul_le_mul_of_nonneg_left hh hr]

lemma loss_limit (L C : ℕ) : Tendsto (fun g => loss L C g / scale g) atTop (𝓝 0) := by
  have ht := ((isLittleO_log_rpow_atTop (r := (1:ℝ)/6) (by norm_num)).tendsto_div_nhds_zero.comp
    cast_top).const_mul (errorFactor L C)
  rw [mul_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [eventually_gt_atTop 1] with g hg
    have h0 := log_nonneg (cap_one C (by omega : 0 < g))
    have hc := cube_one (by omega : 0 < g)
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (zero_le_one.trans hc)) h0)
      (scale_pos hg).le
  filter_upwards [loss_bigO L C,eventually_gt_atTop 1,log_top.eventually (eventually_ge_atTop 1)]
    with g hl hg hh
  have h0 := zero_lt_one.trans (cast_one hg)
  have hs : √(g:ℝ) ≤ scale g := sqrt_le_sqrt (le_mul_of_one_le_right h0.le hh)
  have h1 : √(g:ℝ) = cubeCut g * (g:ℝ)^((1:ℝ)/6) := by
    rw [sqrt_eq_rpow,cubeCut,← rpow_add h0]
    norm_num
  have hc := cube_one (by omega : 0 < g)
  have he : 0 ≤ errorFactor L C := by unfold errorFactor; positivity
  calc
    _ ≤ (errorFactor L C * cubeCut g * log g) / √(g:ℝ) := by
      apply (div_le_div_of_nonneg_right hl (scale_pos hg).le).trans
      exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg he (zero_le_one.trans hc))
        (log_nat hg).le) (sqrt_pos.mpr h0) hs
    _ = _ := by
      have h2 := zero_lt_one.trans_le hc
      simp only [h1,Function.comp_apply]
      field_simp

lemma linear_limit {a : ℝ} (ha : 0 < a) (C : ℕ) :
    Tendsto (fun g : ℕ => (cap C:ℝ)*g / cut a g / scale g) atTop (𝓝 0) := by
  apply ((tendsto_const_nhds (x := (cap C:ℝ)/a)).div_atTop log_top).congr'
  filter_upwards [eventually_gt_atTop 1] with g hg
  have hs := scale_pos hg
  have hl := log_nat hg
  rw [cut]
  field_simp
  rw [scale_sq hg]
  ring

end Extremal

end FrobDef
