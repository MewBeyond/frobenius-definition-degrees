import FrobDef.OddDensity

/-!
Rescale prime counts, and introduce the linear slack, the sum of primes and the sum of
their logarithms.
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

lemma log_scale {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => log (x*c) / log x) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).add
    ((tendsto_const_nhds (x := log c)).div_atTop tendsto_log_atTop)
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  rw [log_mul (by linarith : x ≠ 0) hc.ne',add_div,div_self (log_pos hx).ne']

variable {b : ℕ → Prop} {δ c : ℝ}

lemma Density.scale (h : Density b δ) (hc : 0 < c) :
    Tendsto (fun x : ℝ => count b (x*c) * (log x / x)) atTop (𝓝 (δ*c)) := by
  unfold Density at h
  have h1 := h.comp (tendsto_id.atTop_mul_const hc)
  have h2 := (h1.mul_const c).div (log_scale hc) one_ne_zero
  rw [div_one] at h2
  apply h2.congr'
  filter_upwards [(tendsto_id.atTop_mul_const hc).eventually (eventually_gt_atTop (1:ℝ)),
    eventually_gt_atTop (1:ℝ)] with x hx hx'
  have hℓ := log_pos (show 1 < x*c from hx)
  have hℓ' := log_pos hx'
  have hp : 0 < x := by linarith
  simp only [Pi.div_apply,Function.comp_apply,id_eq,rate]
  field_simp

def slack (b : ℕ → Prop) (x : ℝ) := ∑ l ∈ box b x, (1 - (l:ℝ)/x)

def face (b : ℕ → Prop) (x : ℝ) := ∑ l ∈ box b x, (l:ℝ)

def theta (b : ℕ → Prop) (x : ℝ) := ∑ l ∈ box b x, log (l:ℝ)

lemma slack_eq (b : ℕ → Prop) (x : ℝ) :
    slack b x = count b x - face b x / x := by
  simp only [slack,face,count,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sum_div]

def mesh (n i : ℕ) : ℝ := 1 - (i:ℝ) / n

lemma mesh_range {n i : ℕ} (hi : i ∈ range n) : 0 < mesh n i ∧ mesh n i ≤ 1 := by
  have hi' := mem_range.mp hi
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hi'
  exact ⟨sub_pos.mpr ((div_lt_one hn).2 (by exact_mod_cast hi')),
    sub_le_self _ (by positivity)⟩

lemma mesh_sum {n : ℕ} (hn : 0 < n) :
    (∑ i ∈ range n, mesh n i) = ((n:ℝ)+1)/2 := by
  have hr : (0:ℝ) < n := by exact_mod_cast hn
  have h := congrArg Nat.cast (α := ℕ) (β := ℝ) (sum_range_id_mul_two n)
  rw [Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_sub hn,Nat.cast_one] at h
  simp only [mesh,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,card_range,← sum_div]
  field_simp
  linarith

end Primes

end FrobDef
