import FrobDef.Splitting

/-!
First fix a cutoff in both inequalities. Only afterward is the cutoff allowed to grow.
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

lemma bracket {f : ℝ → ℝ} {u v : ℕ → ℝ → ℝ} {a b : ℕ → ℝ} {c : ℝ}
    (hu : ∀ n, Tendsto (u n) atTop (𝓝 (a n)))
    (hv : ∀ n, Tendsto (v n) atTop (𝓝 (b n)))
    (hl : ∀ n, ∀ᶠ x in atTop, u n x ≤ f x)
    (hr : ∀ n, ∀ᶠ x in atTop, f x ≤ v n x)
    (ha : Tendsto a atTop (𝓝 c)) (hb : Tendsto b atTop (𝓝 c)) :
    Tendsto f atTop (𝓝 c) := by
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨n,hn⟩ := (ha.eventually_const_lt hy).exists
    filter_upwards [(hu n).eventually_const_lt hn,hl n] with x hx hx'
    exact hx.trans_le hx'
  intro y hy
  obtain ⟨n,hn⟩ := (hb.eventually_lt_const hy).exists
  filter_upwards [(hv n).eventually_lt_const hn,hr n] with x hx hx'
  exact hx'.trans_lt hx

variable {a b : ℕ → Prop} {α β : ℝ}

lemma Density.diff (ha : Density a α) (hb : Density b β) (h : ∀ l, l.Prime → b l → a l) :
    Density (fun l => a l ∧ ¬ b l) (α-β) := by
  unfold Density at *
  exact (ha.sub hb).congr' (Eventually.of_forall fun x => (rate_sub h x).symm)

lemma rate_le (h : ∀ l, l.Prime → a l → b l) {x : ℝ} (hx : 1 ≤ x) :
    rate a x ≤ rate b x :=
  mul_le_mul_of_nonneg_right (count_mono h le_rfl) (log_ratio_pos hx)

lemma rate_nn (b : ℕ → Prop) {x : ℝ} (hx : 1 ≤ x) : 0 ≤ rate b x :=
  mul_nonneg (count_nonneg _ _) (log_ratio_pos hx)

end Primes

end FrobDef
