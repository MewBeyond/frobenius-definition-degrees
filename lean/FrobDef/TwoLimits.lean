import FrobDef.ScaledPrimes

/-!
Combine the two cutoffs in the cost, return and supporting inequalities.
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

variable {a δ : ℝ} {b : ℕ → Prop} {L : ℕ}

lemma twice_cut (a : ℝ) (g : ℕ) : cut a g * 2 = cut (a*2) g := mul_assoc _ _ _

lemma Densities.budget_limit (h : Densities L b δ) (ha : 0 < a) :
    Tendsto (fun g : ℕ => budget L b (cut a g) / g) atTop (𝓝 ((1+δ)*a^2)) := by
  have ht := (scaled_face h.full ha).add
    ((scaled_face h.half (mul_pos ha (by norm_num : (0:ℝ) < 2))).div_const 2)
  rw [show (1-δ)*a^2 + δ*(a*2)^2/2 = (1+δ)*a^2 by ring] at ht
  apply ht.congr'
  exact Eventually.of_forall fun g => by
    simp only [budget,twice_cut,add_div]
    ring

lemma Densities.minor_limit (h : Densities L b δ) (ha : 0 < a) :
    Tendsto (fun g => minor L b (cut a g) / scale g) atTop (𝓝 ((1+δ)*a)) := by
  have ht := (scaled_logs h.full ha).add
    (scaled_logs h.half (mul_pos ha (by norm_num : (0:ℝ) < 2)))
  rw [show (1-δ)*a + δ*(a*2) = (1+δ)*a by ring] at ht
  apply ht.congr'
  exact Eventually.of_forall fun _ => by simp only [minor,twice_cut,add_div]

lemma Densities.offset_limit (h : Densities L b δ) (ha : 0 < a) :
    Tendsto (fun g => offsets L b (cut a g) * log (cut a g) / scale g) atTop
      (𝓝 ((1+δ)*a/2)) := by
  have hc := mul_pos ha (by norm_num : (0:ℝ) < 2)
  have he := ((log_scale (by norm_num : (0:ℝ) < 2)).comp (cut_top ha))
  have ht := (scaled_slack h.full ha).add ((scaled_slack h.half hc).div he one_ne_zero)
  rw [div_one,show (1-δ)/2*a + δ/2*(a*2) = (1+δ)*a/2 by ring] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 1,(cut_top hc).eventually (eventually_gt_atTop 1)]
    with g hg hh
  have hs := scale_pos hg
  have h1 := log_pos hh
  simp only [offsets,twice_cut,Function.comp_apply,Pi.div_apply]
  field_simp

lemma Densities.major_limit (h : Densities L b δ) (ha : 0 < a) (C : ℕ) :
    Tendsto (fun g => major L C b g (cut a g) / scale g) atTop
      (𝓝 ((1/2)/a + (1+δ)*a/2)) := by
  have ht := ((((scaled_linear ha).add (h.offset_limit ha)).mul
    (integer_shift ha)).add (linear_limit ha C)).add (loss_limit L C)
  rw [mul_one,add_zero,add_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall fun _ => by
    simp only [major]
    ring

end Extremal

end FrobDef
