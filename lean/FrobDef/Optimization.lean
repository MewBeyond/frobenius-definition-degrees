import FrobDef.TwoLimits

/-!
Sharp constant. The lower comparison uses any fixed smaller target, leaving a strict
margin before passing to the limit.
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

lemma inside {z t : ℝ} (hz : 0 < z) (ht : t < √z) :
    ∃ a : ℝ, 0 < a ∧ z*a^2 < 1 ∧ t < z*a := by
  obtain ⟨y,hy,hys⟩ := exists_between (max_lt (sqrt_pos.mpr hz) ht)
  have hy0 := (le_max_left _ _).trans_lt hy
  refine ⟨y/z,div_pos hy0 hz,?_,by rw [mul_div_cancel₀ _ hz.ne']; exact (le_max_right _ _).trans_lt hy⟩
  have he := (sq_lt_sq' (by linarith) hys).trans_eq (sq_sqrt hz.le)
  field_simp
  exact he

lemma optimum_value {z : ℝ} (hz : 0 < z) :
    (1/2)/(√z)⁻¹ + z * (√z)⁻¹/2 = √z := by
  have hs := sqrt_pos.mpr hz
  field_simp
  nlinarith [sq_sqrt hz.le]

variable {A : ℕ → ℕ → Prop} {b : ℕ → Prop} {L C : ℕ} {δ : ℝ}

theorem Constraints.normalized (h : Constraints A L C b) (d : Densities L b δ) :
    Tendsto (fun g => log (optimum A g : ℝ) / scale g) atTop (𝓝 √(1+δ)) := by
  have hz : 0 < 1+δ := by linarith [d.nn]
  apply tendsto_order.mpr
  constructor
  · intro t ht
    obtain ⟨a,ha,hb,hc⟩ := inside hz ht
    filter_upwards [(d.budget_limit ha).eventually_lt_const hb,
      (d.minor_limit ha).eventually_const_lt hc,eventually_gt_atTop 1] with g hg h1 h2
    have h0 := zero_lt_one.trans (cast_one h2)
    have hb' := (div_lt_one h0).mp hg
    exact h1.trans_le (div_le_div_of_nonneg_right (h.minorizes (by omega) hb'.le) (scale_pos h2).le)
  intro t ht
  have ha := inv_pos.mpr (sqrt_pos.mpr hz)
  have hm := d.major_limit ha C
  rw [optimum_value hz] at hm
  filter_upwards [hm.eventually_lt_const ht,(cut_top ha).eventually (eventually_gt_atTop 1),
    eventually_gt_atTop 1] with g hg hx h2
  have h0 : 0 < g := by omega
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (h.majorizes h0 (h.maximal h0).1 hx) (scale_pos h2).le) hg

def Asymptotic (A : ℕ → ℕ → Prop) (δ : ℝ) : Prop :=
  Tendsto (fun g : ℕ => log (optimum A g : ℝ) / √((1+δ)*g*log g)) atTop (𝓝 1)

theorem Constraints.sharp (h : Constraints A L C b) (d : Densities L b δ) :
    Asymptotic A δ := by
  have hz : 0 < 1+δ := by linarith [d.nn]
  have he := (h.normalized d).div_const √(1+δ)
  rw [div_self (sqrt_pos.mpr hz).ne'] at he
  apply he.congr'
  refine Eventually.of_forall fun g => ?_
  simp only [scale,mul_assoc,sqrt_mul hz.le]
  ring

end Extremal

end FrobDef
