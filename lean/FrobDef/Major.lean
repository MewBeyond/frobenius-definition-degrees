import FrobDef.PriceSlope

/-!
Charge the logarithm of each surviving prime against the cutoff and an error dominated
by the linear envelope.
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

variable {A : ℕ → ℕ → Prop} {b : ℕ → Prop} {L C g n : ℕ} {x : ℝ}

def major (L C : ℕ) (b : ℕ → Prop) (g : ℕ) (x : ℝ) :=
  (g * log x / x + offsets L b x * log x) * (x/(x-1)) +
    (cap C:ℝ)*g/x + loss L C g

lemma support_logs (hx : 0 < x) (hg : 0 < g) (he : cost n ≤ C*g) (L : ℕ) :
    reward (eligible L n) ≤ ((eligible L n).card:ℝ) * log x + (cap C:ℝ)*g/x := by
  refine le_trans ?_ (add_le_add_left (div_le_div_of_nonneg_right
    (sum_prime_le L hg he) hx.le) _)
  rw [reward,← nsmul_eq_mul,← sum_const,sum_div,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have hp' : 0 < (p:ℝ) := by exact_mod_cast ((eligible_ok L n).1 p hp).pos
  have hh := log_le_sub_one_of_pos (div_pos hp' hx)
  rw [log_div hp'.ne' hx.ne'] at hh
  linarith

lemma Constraints.majorizes (h : Constraints A L C b) (hg : 0 < g) (ha : A g n) (hx : 1 < x) :
    log (n:ℝ) ≤ major L C b g x := by
  have hx0 : 0 < x := by linarith
  have he := h.broad hg ha
  have hc := cardinal_bound h.cutoff hx0 (eligible_ok L n) b
  have hc' : ((eligible L n).card:ℝ) ≤ (g + x * offsets L b x)/(x-1) :=
    (le_div_iff₀ (sub_pos.mpr hx)).mpr (hc.trans
      (add_le_add_right (Nat.cast_le.mpr (h.upper hg ha)) _))
  refine (log_truncation L (h.positive hg ha) hg he).trans (add_le_add_right
    ((support_logs hx0 hg he L).trans (add_le_add_right
      ((mul_le_mul_of_nonneg_right hc' (log_nonneg hx.le)).trans_eq ?_) _)) _)
  have h1 : 0 < x - 1 := sub_pos.mpr hx
  field_simp

end Extremal

end FrobDef
