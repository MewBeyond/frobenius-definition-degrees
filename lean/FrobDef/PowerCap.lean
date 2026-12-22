import FrobDef.Envelope
import FrobDef.FewOrders
import FrobDef.PrimeLogs

/-!
A linear envelope for the sum of the primary parts, including a possible unpriced factor
2. It also gives finiteness of the maximum.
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

variable {n p g C : ℕ}

def cap (C : ℕ) := 2*(C+1)

lemma cap_pos (C : ℕ) : 0 < cap C := by unfold cap; omega

lemma part_pos (hp : p ∈ n.primeFactors) : 0 < part n p :=
  pow_pos (primes_of n p hp).pos _

lemma part_ge (hp : p ∈ n.primeFactors) : p ≤ part n p :=
  Nat.le_of_dvd (part_pos hp) (p_part _ _)

lemma parts_le (hg : 0 < g) (h : cost n ≤ C*g) :
    ∑ p ∈ n.primeFactors, part n p ≤ cap C * g := by
  have h1 : ∑ p ∈ n.primeFactors \ priced n, part n p ≤ 2 := by
    have hs : n.primeFactors \ priced n ⊆ {2} := by
      intro p hp
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
      exact mem_singleton.mpr (missed ha hb).2
    apply le_trans (b := ∑ _ ∈ ({2} : Finset ℕ), (2:ℕ)) _ (by simp)
    rw [sum_congr (s₁ := n.primeFactors \ priced n) rfl (g := fun _ => (2:ℕ))
      (fun _ hp => (missed (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2).1)]
    exact sum_le_sum_of_subset hs
  have h2 : ∑ p ∈ priced n, part n p ≤ 2 * cost n := by
    rw [cost,mul_sum]
    exact sum_le_sum fun _ hp => part_cap (priced_sub _ hp)
  rw [← sum_sdiff (priced_sub n),cap,mul_assoc,add_mul,one_mul]
  omega

lemma indiv (hg : 0 < g) (h : cost n ≤ C*g) (hp : p ∈ n.primeFactors) :
    part n p ≤ cap C * g :=
  le_trans (single_le_sum (f := part n) (fun _ _ => Nat.zero_le _) hp) (parts_le hg h)

lemma bounded (hn : 0 < n) (hg : 0 < g) (h : cost n ≤ C*g) :
    n ≤ (cap C * g).factorial :=
  Nat.le_of_dvd (Nat.factorial_pos _) (whole_dvd hn fun _ hp =>
    Nat.dvd_factorial (part_pos hp) (indiv hg h hp))

def eligible (L n : ℕ) := n.primeFactors.filter fun p => L < p

lemma sum_prime_le (L : ℕ) (hg : 0 < g) (h : cost n ≤ C*g) :
    ∑ p ∈ eligible L n, (p:ℝ) ≤ (cap C:ℝ)*g := by
  have h1 : ∑ p ∈ eligible L n, p ≤ cap C * g := by
    refine le_trans (b := ∑ p ∈ eligible L n, part n p) ?_
      ((sum_le_sum_of_subset (filter_subset _ _)).trans (parts_le hg h))
    exact sum_le_sum fun _ hp => part_ge (mem_filter.mp hp).1
  rw [← Nat.cast_sum,← Nat.cast_mul]
  exact Nat.cast_le.mpr h1

end Extremal

end FrobDef
