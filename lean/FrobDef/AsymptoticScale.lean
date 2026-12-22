import FrobDef.Minor

/-!
Common scale for the two-cost optimization.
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

def scale (g : ℕ) : ℝ := √((g:ℝ) * log g)
def cut (a : ℝ) (g : ℕ) : ℝ := scale g * a

variable {g : ℕ} {a : ℝ}

lemma cast_top : Tendsto (fun g : ℕ => (g:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop

lemma log_top : Tendsto (fun g : ℕ => log (g:ℝ)) atTop atTop := tendsto_log_atTop.comp cast_top

lemma scale_top : Tendsto scale atTop atTop := sqrt_top.comp (cast_top.atTop_mul_atTop₀ log_top)

lemma cut_top (ha : 0 < a) : Tendsto (cut a) atTop atTop := scale_top.atTop_mul_const ha

lemma cast_one (h : 1 < g) : 1 < (g:ℝ) := by exact_mod_cast h

lemma log_nat (h : 1 < g) : 0 < log (g:ℝ) := log_pos (cast_one h)

lemma scale_pos (h : 1 < g) : 0 < scale g :=
  sqrt_pos.mpr (mul_pos (zero_lt_one.trans (cast_one h)) (log_nat h))

lemma scale_sq (h : 1 < g) : scale g ^ 2 = (g:ℝ) * log g :=
  sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (log_nat h).le)

lemma log_over_self : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
  simpa only [Real.rpow_one] using
    (isLittleO_log_rpow_atTop (r := 1) (by norm_num)).tendsto_div_nhds_zero

lemma log_scale_half : Tendsto (fun g : ℕ => log (scale g) / log g) atTop (𝓝 (1/2)) := by
  have h := ((tendsto_const_nhds (x := (1:ℝ))).add (log_over_self.comp log_top)).div_const 2
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with g hg
  have hl := log_nat hg
  have h0 := zero_lt_one.trans (cast_one hg)
  simp only [Function.comp_apply,scale,log_sqrt (mul_pos h0 hl).le,log_mul h0.ne' hl.ne']
  field_simp

lemma log_cut (ha : 0 < a) :
    Tendsto (fun g : ℕ => log (cut a g) / log g) atTop (𝓝 (1/2)) := by
  have h := log_scale_half.add ((tendsto_const_nhds (x := log a)).div_atTop log_top)
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with g hg
  rw [cut,log_mul (scale_pos hg).ne' ha.ne',add_div]

lemma integer_shift (ha : 0 < a) :
    Tendsto (fun g => cut a g / (cut a g - 1)) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (tendsto_atTop_add_const_right atTop (-1) (cut_top ha))
  have h := (tendsto_const_nhds (x := (1:ℝ))).add ht
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [(cut_top ha).eventually (eventually_gt_atTop 1)] with g hg
  have h0 := sub_pos.mpr hg
  simp only [← sub_eq_add_neg]
  field_simp
  ring

end Extremal

end FrobDef
