import FrobDef.TorsionCost

/-!
Exact prime-power prices and the two exceptional targets.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

def depth (M p : ℕ) := M.factorization p - 1

def part (M p : ℕ) := p^(depth M p + 1)

def priced (M : ℕ) : Finset ℕ := M.primeFactors.filter (fun p => 2 < part M p)

def cost (M : ℕ) := ∑ p ∈ priced M, (part M p).totient

def minimumDegree (M : ℕ) := if M ≤ 2 then M else cost M

variable {M p n : ℕ} {F : Finset ℕ} {S : Finset Ω} {G : GroupQ}

lemma depth_eq (h : p ∈ M.primeFactors) : depth M p + 1 = M.factorization p := by
  obtain ⟨hp,hd,h0⟩ := Nat.mem_primeFactors.mp h
  exact Nat.sub_add_cancel ((hp.dvd_iff_one_le_factorization h0).mp hd)

lemma part_eq (h : p ∈ M.primeFactors) : part M p = p^(M.factorization p) := by
  rw [part,depth_eq h]

lemma part_dvd (h : p ∈ M.primeFactors) : part M p ∣ M := by
  rw [part_eq h]
  obtain ⟨hp,_,h0⟩ := Nat.mem_primeFactors.mp h
  exact (hp.pow_dvd_iff_le_factorization h0).mpr le_rfl

lemma part_prod (h : 0 < M) : ∏ p ∈ M.primeFactors, part M p = M := by
  rw [prod_congr rfl (fun i hi => part_eq hi)]
  exact Nat.factorization_prod_pow_eq_self h.ne'

lemma whole_dvd (h : 0 < M) (hd : ∀ p ∈ M.primeFactors, part M p ∣ n) : M ∣ n := by
  conv_lhs => rw [← part_prod h]
  exact prod_columns (primes_of M) (fun p _ => col_pow p _) hd

lemma p_part (M p : ℕ) : p ∣ part M p := dvd_pow_self _ (Nat.succ_ne_zero _)

lemma frame_dvd (h : F ⊆ M.primeFactors) : frame F (depth M) ∣ M :=
  prod_columns ((primes_of M).sub h) (fun p _ => col_pow p _) (fun _ hp => part_dvd (h hp))

lemma priced_sub (M : ℕ) : priced M ⊆ M.primeFactors := filter_subset _ _

lemma priced_gt (h : p ∈ priced M) : 2 < part M p := (mem_filter.mp h).2

lemma priced_primes (M : ℕ) : Primes (priced M) := (primes_of M).sub (priced_sub M)

lemma missed (h : p ∈ M.primeFactors) (hn : p ∉ priced M) :
    part M p = 2 ∧ p = 2 := by
  have ht : part M p ≤ 2 := le_of_not_gt fun ha => hn (mem_filter.mpr ⟨h,ha⟩)
  have hp := (primes_of M _ h)
  have he := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero (depth M p))
  have eq : part M p = 2 := le_antisymm ht he
  have := Nat.le_of_dvd (by omega : 0 < part M p) (p_part M p)
  exact ⟨eq,le_antisymm (by omega) hp.two_le⟩

lemma has_price (h : 2 < M) : (priced M).Nonempty := by
  by_contra nh
  have hd : M ∣ 2 := whole_dvd (by omega) fun p hp =>
    dvd_of_eq (missed hp (fun e => nh ⟨p,e⟩)).1
  exact h.not_ge (Nat.le_of_dvd (by decide) hd)

lemma cost_bound (hf : Full G M) (st : Stable G S) (hc : Clean S)
    (hd : M ∣ period S) : cost M ≤ S.card :=
  simultaneous_cost (priced_primes M) (hf.of_dvd (frame_dvd (priced_sub M))) st hc
    (fun _ hp => priced_gt hp) (fun _ hp => (part_dvd (priced_sub M hp)).trans hd)

end FrobDef
