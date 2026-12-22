import FrobDef.PrimeMesh

/-!
Squeeze the normalized slack between finite grids and deduce the asymptotic sum of the
primes in a set of prescribed density.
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

variable {b : ℕ → Prop} {δ : ℝ}

lemma succ_limit : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat _)

lemma Density.grid_limit (hb : Density b δ) {n : ℕ} (hn : 0 < n) :
    Tendsto (fun x : ℝ => grid b n x * (log x / x)) atTop
      (𝓝 (δ/2 + (δ/2)/(n:ℝ))) := by
  have h := tendsto_finset_sum (f := fun i x => count b (x * mesh n i) * (log x / x))
    (a := fun i => δ * mesh n i) (range n) (fun i hi => hb.scale (mesh_range hi).1)
  have h' := h.div_const (n:ℝ)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← mul_sum,mesh_sum hn,show δ * (((n:ℝ) + 1) / 2) / (n:ℝ) =
    δ/2 + (δ/2)/(n:ℝ) by field_simp] at h'
  apply h'.congr'
  refine Eventually.of_forall fun x => ?_
  simp only [grid,← sum_mul,div_mul_eq_mul_div]

def slackRate (b : ℕ → Prop) (x : ℝ) := slack b x * (log x / x)
def faceRate (b : ℕ → Prop) (x : ℝ) := face b x / x * (log x / x)

lemma Density.slack_limit (hb : Density b δ) : Tendsto (slackRate b) atTop (𝓝 (δ/2)) := by
  have hv (n : ℕ) := hb.grid_limit (Nat.succ_pos n)
  have h0 : Tendsto (fun n : ℕ => δ/2 + (δ/2)/((n+1:ℕ):ℝ)) atTop (𝓝 (δ/2)) := by
    simpa using ((tendsto_const_nhds (x := δ/2)).add
      ((tendsto_const_nhds (x := δ/2)).div_atTop succ_limit))
  have h1 := h0.sub ((tendsto_const_nhds (x := δ)).div_atTop succ_limit)
  rw [sub_zero] at h1
  unfold Density at hb
  refine bracket (fun n => (hv n).sub (hb.div_const ((n+1:ℕ):ℝ))) hv ?_ ?_ h1 h0
  · intro n
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    have he := (grid_error b (Nat.succ_pos n) (by linarith : 0 < x)).2
    have hh := mul_le_mul_of_nonneg_right he (log_ratio_pos hx)
    rw [add_mul,div_mul_eq_mul_div] at hh
    exact sub_le_iff_le_add.mpr hh
  intro n
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  exact mul_le_mul_of_nonneg_right (grid_error b (Nat.succ_pos n) (by linarith : 0 < x)).1
    (log_ratio_pos hx)

lemma Density.face_limit (hb : Density b δ) : Tendsto (faceRate b) atTop (𝓝 (δ/2)) := by
  have h1 := hb.slack_limit
  unfold Density at hb
  have h := hb.sub h1
  rw [show δ - δ/2 = δ/2 by ring] at h
  apply h.congr'
  refine Eventually.of_forall fun x => ?_
  simp only [rate,faceRate,slackRate,slack_eq,sub_mul,sub_sub_cancel]

end Primes

end FrobDef
