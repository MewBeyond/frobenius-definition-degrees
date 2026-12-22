import FrobDef.SmallTerms

/-!
Specialize weighted prime asymptotics to a fixed multiple of the square-root scale.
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

structure Densities (L : ℕ) (b : ℕ → Prop) (δ : ℝ) : Prop where
  nn : 0 ≤ δ
  full : Density (fullTag L b) (1-δ)
  half : Density (halfTag L b) δ

lemma tagged (L : ℕ) (h : Density allP 1) (hb : Density b δ) (hn : 0 ≤ δ) :
    Densities L b δ := by
  refine ⟨hn,change_primes (h.diff hb (fun _ _ _ => trivial)) ?_,change_primes hb ?_⟩
  · filter_upwards [eventually_gt_atTop L] with l hl _
    simp [fullTag,allP,hl]
  filter_upwards [eventually_gt_atTop L] with l hl _
  simp [halfTag,hl]

lemma scaled_logs (hb : Density b δ) (ha : 0 < a) :
    Tendsto (fun g => theta b (cut a g) / scale g) atTop (𝓝 (δ*a)) := by
  apply ((hb.theta_limit.comp (cut_top ha)).mul_const a).congr'
  filter_upwards [eventually_gt_atTop 1] with g hg
  have hs := scale_pos hg
  simp only [Function.comp_apply,cut]
  field_simp

lemma scaled_slack (hb : Density b δ) (ha : 0 < a) :
    Tendsto (fun g => slack b (cut a g) * log (cut a g) / scale g)
      atTop (𝓝 (δ/2*a)) := by
  apply ((hb.slack_limit.comp (cut_top ha)).mul_const a).congr'
  filter_upwards [eventually_gt_atTop 1] with g hg
  have hs := scale_pos hg
  simp only [Function.comp_apply,slackRate,cut]
  field_simp

lemma scaled_face (hb : Density b δ) (ha : 0 < a) :
    Tendsto (fun g : ℕ => face b (cut a g) / g) atTop (𝓝 (δ*a^2)) := by
  have h := ((hb.face_limit.comp (cut_top ha)).mul_const (a^2)).div (log_cut ha)
    (by norm_num)
  rw [show δ/2*a^2/(1/2) = δ*a^2 by ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1,(cut_top ha).eventually (eventually_gt_atTop 1)]
    with g hg hh
  have hv := zero_lt_one.trans (cast_one hg)
  have hs := scale_pos hg
  have hl := log_nat hg
  have h1 := log_pos hh
  simp only [Function.comp_apply,Pi.div_apply,faceRate]
  unfold cut at *
  field_simp
  rw [scale_sq hg]
  ring

lemma scaled_linear (ha : 0 < a) :
    Tendsto (fun g : ℕ => g * log (cut a g) / cut a g / scale g)
      atTop (𝓝 ((1/2)/a)) := by
  apply ((log_cut ha).div_const a).congr'
  filter_upwards [eventually_gt_atTop 1] with g hg
  have hs := scale_pos hg
  have hl := log_nat hg
  simp only [cut]
  field_simp
  rw [scale_sq hg]
  ring

end Extremal

end FrobDef
