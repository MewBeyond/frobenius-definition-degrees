import FrobDef.CubeCut

/-!
Removing finitely many primes and all higher powers costs at most a constant times the
cube root times a logarithm.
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

def loss (L C g : ℕ) : ℝ :=
  (L + 2 + (cap C:ℝ)) * cubeCut g * log ((cap C:ℝ)*g)

def reward (S : Finset ℕ) : ℝ := ∑ p ∈ S, log (p:ℝ)

variable {g n C : ℕ}

lemma sum_log_parts (hn : 0 < n) :
    ∑ p ∈ n.primeFactors, log (part n p : ℝ) = log (n:ℝ) := by
  rw [← log_prod,← Nat.cast_prod,part_prod hn]
  exact fun _ hp => Nat.cast_ne_zero.mpr (part_pos hp).ne'

lemma cap_one (C : ℕ) (hg : 0 < g) : 1 ≤ (cap C:ℝ)*g :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast cap_pos C) (by exact_mod_cast hg)

lemma loss_bound (L : ℕ) (hg : 0 < g) (h : cost n ≤ C*g) :
    ∑ p ∈ other L n, log (part n p : ℝ) ≤ loss L C g := by
  have h0 := log_nonneg (cap_one C hg)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (few_other L hg h) h0)
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro p hp
  have hp' := other_sub L n hp
  exact log_le_log (by exact_mod_cast part_pos hp') (by exact_mod_cast indiv hg h hp')

lemma log_truncation (L : ℕ) (hn : 0 < n) (hg : 0 < g) (h : cost n ≤ C*g) :
    log (n:ℝ) ≤ reward (eligible L n) + loss L C g := by
  rw [← sum_log_parts hn,← sum_sdiff (simple_sub L n),add_comm]
  refine add_le_add ?_ (loss_bound L hg h)
  have he : (∑ p ∈ simplePart L n, log (part n p:ℝ)) =
      ∑ p ∈ simplePart L n, log (p:ℝ) := by
    refine sum_congr rfl fun p hp => ?_
    rw [part,(mem_filter.mp hp).2,zero_add,pow_one]
  rw [he,reward]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ hp _ =>
    prime_log_nn (primes_of _ _ (mem_filter.mp hp).1)

end Extremal

end FrobDef
