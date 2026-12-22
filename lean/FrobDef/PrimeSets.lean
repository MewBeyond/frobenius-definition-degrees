import FrobDef.Freedom

/-!
Simultaneous products on disjoint prime supports.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

def Primes (S : Finset ℕ) := ∀ p ∈ S, Nat.Prime p

def column (p b : ℕ) := ∃ a : ℕ, b ∣ p^a

variable {S T : Finset ℕ} {b : ℕ → ℕ} {u p q a c m : ℕ}

lemma Primes.sub (s : Primes S) (h : T ⊆ S) : Primes T := fun p hp => s p (h hp)

lemma primes_of (m : ℕ) : Primes m.primeFactors :=
  fun _ => Nat.prime_of_mem_primeFactors

lemma col_pow (p a : ℕ) : column p (p^a) := ⟨_,dvd_refl _⟩

lemma col_one (p : ℕ) : column p 1 := ⟨0,one_dvd _⟩

lemma col_self (p : ℕ) : column p p := ⟨1,by rw [pow_one]⟩

lemma column.pos (h : column p a) (hp : p.Prime) : 0 < a := by
  obtain ⟨k,hk⟩ := h
  exact Nat.pos_of_dvd_of_pos hk (pow_pos hp.pos _)

lemma column.coprime (h : column p a) (h' : column q c) (hp : p.Prime) (hq : q.Prime)
    (hn : p ≠ q) : a.Coprime c := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := h'
  exact ((Nat.coprime_pow_primes i j hp hq hn).of_dvd_left hi).of_dvd_right hj

lemma coprime_complement (s : Primes S) (hc : ∀ p ∈ S, column p (b p))
    (h : p ∈ S) : (b p).Coprime (∏ i ∈ S.erase p, b i) := by
  apply Nat.Coprime.prod_right
  intro i hi
  obtain ⟨e,a⟩ := mem_erase.mp hi
  exact (hc p h).coprime (hc i a) (s p h) (s i a) e.symm

lemma prod_columns (s : Primes S) (hc : ∀ p ∈ S, column p (b p))
    (h : ∀ p ∈ S, b p ∣ m) : (∏ i ∈ S, b i) ∣ m := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S h0 ih =>
    have hs := subset_insert p S
    have hp := mem_insert_self p S
    have e := coprime_complement s hc hp
    rw [erase_insert h0] at e
    rw [prod_insert h0]
    exact e.mul_dvd_of_dvd_of_dvd (h p hp) (ih (s.sub hs)
      (fun i hi => hc i (hs hi)) (fun i hi => h i (hs hi)))

lemma totient_columns (s : Primes S) (hc : ∀ p ∈ S, column p (b p)) :
    (∏ i ∈ S, b i).totient = ∏ i ∈ S, (b i).totient := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S h0 ih =>
    have hs := subset_insert p S
    have e := coprime_complement s hc (mem_insert_self p _)
    rw [erase_insert h0] at e
    rw [prod_insert h0,prod_insert h0,Nat.totient_mul e,
      ih (s.sub hs) (fun i hi => hc i (hs hi))]

lemma enriched_columns {x : Ω} {G : GroupQ} (s : Primes S)
    (hc : ∀ p ∈ S, column p (b p)) (h : ∀ p ∈ S, fixes x ⊓ G ≤ level (b p)) :
    fixes x ⊓ G ≤ level (∏ i ∈ S, b i) := by
  intro σ hσ
  refine mem_level.mpr fun z hz => ?_
  induction S using Finset.induction_on generalizing z with
  | empty => simp at hz; rw [hz,map_one]
  | @insert p S h0 ih =>
    have hs := subset_insert p S
    have hp := mem_insert_self p S
    have e := coprime_complement s hc hp
    rw [erase_insert h0] at e
    have H : σ ∈ level (∏ i ∈ S, b i) :=
      mem_level.mpr fun _ hh => ih (s.sub hs) (fun i hi => hc i (hs hi))
        (fun i hi => h i (hs hi)) _ hh
    exact mem_level.mp (show σ ∈ level (∏ i ∈ insert p S, b i) by
      rw [prod_insert h0,level_mul e]; exact ⟨h p hp hσ,H⟩) _ hz

end FrobDef
