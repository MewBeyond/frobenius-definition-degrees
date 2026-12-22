import FrobDef.LogLoss

/-!
Integral prices at primes. The two continuous comparison prices use divisors 1 and 2.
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

def price (b : ℕ → Prop) (p : ℕ) : ℕ := if b p then (p-1)/2 else p-1
def fullTag (L : ℕ) (b : ℕ → Prop) (p : ℕ) := L < p ∧ ¬b p
def halfTag (L : ℕ) (b : ℕ → Prop) (p : ℕ) := L < p ∧ b p

def Allowed (L : ℕ) (S : Finset ℕ) : Prop := Primes S ∧ ∀ p ∈ S, L < p

def pay (b : ℕ → Prop) (S : Finset ℕ) := ∑ p ∈ S, price b p

variable {b : ℕ → Prop} {p L : ℕ}

lemma full_real (hp : p.Prime) (hf : ¬b p) : (price b p:ℝ) = p - (1:ℝ) := by
  rw [price,if_neg hf,Nat.cast_sub hp.pos,Nat.cast_one]

lemma half_real (hp : p.Prime) (ht : 2 < p) (hh : b p) :
    (price b p:ℝ) = ((p:ℝ)-1)/2 := by
  have hd := even_iff_two_dvd.mp (Nat.totient_even ht)
  rw [Nat.totient_prime hp] at hd
  rw [price,if_pos hh,Nat.cast_div_charZero hd,Nat.cast_sub hp.pos,Nat.cast_one,Nat.cast_ofNat]

lemma eligible_ok (L n : ℕ) : Allowed L (eligible L n) :=
  ⟨(primes_of n).sub (filter_subset _ _),fun _ hp => (mem_filter.mp hp).2⟩

structure Constraints (A : ℕ → ℕ → Prop) (L C : ℕ) (b : ℕ → Prop) : Prop where
  cutoff : 2 ≤ L
  positive : ∀ {g n}, 0 < g → A g n → 0 < n
  broad : ∀ {g n}, 0 < g → A g n → cost n ≤ C*g
  upper : ∀ {g n}, 0 < g → A g n → pay b (eligible L n) ≤ g
  lower : ∀ {g S}, 0 < g → Allowed L S → pay b S ≤ g → ∃ n, A g n ∧ radical S ∣ n

def optimum (A : ℕ → ℕ → Prop) (g : ℕ) : ℕ := sSup {n | A g n}

variable {A : ℕ → ℕ → Prop} {g n C : ℕ}

lemma Constraints.bdd (h : Constraints A L C b) (hg : 0 < g) : BddAbove {n | A g n} :=
  ⟨_,fun _ hn => bounded (h.positive hg hn) hg (h.broad hg hn)⟩

lemma Constraints.maximal (h : Constraints A L C b) (hg : 0 < g) :
    IsGreatest {n | A g n} (optimum A g) := by
  obtain ⟨m,hm,_⟩ := h.lower (S := ∅) hg (by simp [Allowed,Primes]) (by simp [pay])
  exact ⟨Nat.sSup_mem (show {n | A g n}.Nonempty from ⟨m,hm⟩) (h.bdd hg),
    fun _ ha => le_csSup (h.bdd hg) ha⟩

end Extremal

end FrobDef
