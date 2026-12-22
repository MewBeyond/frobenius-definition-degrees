import FrobDef.WeightedPrimes

/-!
Bound each logarithm from above using the cutoff and from below after discarding a small
initial range.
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

variable {b : ℕ → Prop} {x y c δ : ℝ}

lemma prime_log_nn {l : ℕ} (hp : l.Prime) : 0 ≤ log (l : ℝ) :=
  log_nonneg (by exact_mod_cast hp.pos)

lemma theta_hi (b : ℕ → Prop) (x : ℝ) : theta b x ≤ count b x * log x := by
  rw [count,← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun l hl => ?_
  obtain ⟨hp,_,hle⟩ := in_box.mp hl
  exact log_le_log (by exact_mod_cast hp.pos) hle

lemma theta_lo (b : ℕ → Prop) (hy : 0 < y) (h : y ≤ x) :
    (count b x - count b y) * log y ≤ theta b x := by
  have hs : box b y ⊆ box b x := by
    intro l hl
    obtain ⟨hp,hb,hl'⟩ := in_box.mp hl
    exact in_box.mpr ⟨hp,hb,hl'.trans h⟩
  have hc : (#(box b x \ box b y) : ℝ) = count b x - count b y := by
    rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs),count,count]
  rw [← hc,← nsmul_eq_mul,← sum_const]
  refine le_trans (b := ∑ l ∈ box b x \ box b y, log (l:ℝ)) (sum_le_sum fun l hl => ?_)
    (sum_le_sum_of_subset_of_nonneg sdiff_subset fun l hl _ => prime_log_nn (in_box.mp hl).1)
  obtain ⟨hl,hne⟩ := mem_sdiff.mp hl
  obtain ⟨hp,hb,_⟩ := in_box.mp hl
  exact log_le_log hy (le_of_not_ge fun hle => hne (in_box.mpr ⟨hp,hb,hle⟩))

def low (b : ℕ → Prop) (c x : ℝ) :=
  (rate b x - count b (x*c) * (log x / x)) * (log (x*c) / log x)

lemma low_le (b : ℕ → Prop) (hx : 1 < x) (hc : 0 < c) (hc' : c ≤ 1) :
    low b c x ≤ theta b x / x := by
  have hx0 : 0 < x := by linarith
  have hl := log_pos hx
  rw [low,rate,← sub_mul,mul_assoc,show log x / x * (log (x*c) / log x) =
    log (x*c) / x by field_simp,← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (theta_lo b (mul_pos hx0 hc) (mul_le_of_le_one_right hx0.le hc')) hx0.le

lemma Density.theta_limit (hb : Density b δ) :
    Tendsto (fun x : ℝ => theta b x / x) atTop (𝓝 δ) := by
  let c (n : ℕ) := 1 / ((n+1:ℕ):ℝ)
  have hc (n : ℕ) : 0 < c n := by unfold c; positivity
  have hu (n : ℕ) : Tendsto (low b (c n)) atTop (𝓝 (δ - δ*c n)) := by
    have h := hb.scale (hc n)
    unfold Density at hb
    simpa only [mul_one] using (hb.sub h).mul (log_scale (hc n))
  have h0 : Tendsto c atTop (𝓝 0) := tendsto_const_nhds.div_atTop succ_limit
  refine bracket hu (fun _ => (show Tendsto (rate b) atTop (𝓝 δ) from hb)) ?_ ?_ ?_
    tendsto_const_nhds
  · intro n
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact low_le b hx (hc n) (div_le_one_of_le₀ (by simp) (by positivity))
  · intro n
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [rate,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (theta_hi _ _) hx.le
  simpa only [mul_zero,sub_zero] using (tendsto_const_nhds (x := δ)).sub (h0.const_mul δ)

end Primes

end FrobDef
