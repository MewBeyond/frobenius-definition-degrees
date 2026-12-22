import FrobDef.Brackets

/-!
Explicit antiderivative of the splitting-density differences.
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

def rest (p t : ℕ) : ℝ :=
  if p = 2 then
    if t = 0 then 7/24 else if t = 1 then 1/24 else (2/3) / ((2:ℝ)^t)^2
  else (1/3) / ((2:ℝ)^t)^2

def evenConstant (p : ℕ) : ℝ := if p = 2 then 17/24 else 2/3

lemma complement_zero (p : ℕ) : 1 - rest p 0 = evenConstant p := by
  by_cases h : p = 2 <;> norm_num [rest,evenConstant,h]

lemma rest_step (p t : ℕ) :
    (towerDegree p t t : ℝ)⁻¹ - (towerDegree p t (t+1) : ℝ)⁻¹ =
      rest p t - rest p (t+1) := by
  by_cases h : p = 2
  · subst p
    by_cases ht : 2 ≤ t
    · have ht' : 2 ≤ t+1 := by omega
      simp [towerDegree,radicalDegree,rest,ht,ht',show t ≠ 0 by omega,show t ≠ 1 by omega,
        pow_succ]
      field_simp
      ring
    interval_cases t <;> norm_num [towerDegree,radicalDegree,twoPower,rest]
  simp [towerDegree,radicalDegree,twoPower,rest,h,pow_succ]
  field_simp
  ring

lemma rest_zero (p : ℕ) : Tendsto (rest p) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℕ => ((2:ℝ)^t)^2) atTop atTop := by
    apply (tendsto_pow_atTop_atTop_of_one_lt (r := (2:ℝ)^2) (by norm_num)).congr'
    exact Eventually.of_forall fun n => by simp only [← pow_mul,mul_comm 2 n]
  apply (tendsto_const_nhds (x := if p = 2 then (2:ℝ)/3 else 1/3) |>.div_atTop ht).congr'
  filter_upwards [eventually_gt_atTop 1] with t ht'
  by_cases h : p = 2 <;> simp [rest,h,show t ≠ 0 by omega,ht'.ne']

end Primes

end FrobDef
