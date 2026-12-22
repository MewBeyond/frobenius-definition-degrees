import FrobDef.Optimization
import FrobDef.InverseBound

/-!
Obtain the first-power lower bounds away from a fixed conductor and the unrestricted
linear envelope for the polynomial problem.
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

variable {S : Finset ℕ} {L g m : ℕ}

def noHalf (_ : ℕ) := False

lemma radical_exact (h : Primes S) : (radical S).primeFactors = S :=
  Nat.primeFactors_prod h

lemma radical_sf (h : Primes S) : Squarefree (radical S) := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp he
  have hm : p ∈ S := by
    rw [← radical_exact h]
    exact Nat.mem_primeFactors.mpr ⟨hp,(dvd_mul_right p _).trans he,(radical_pos h).ne'⟩
  have hs : Primes (S.erase p) := h.sub (erase_subset _ _)
  have hd : p ∣ radical (S.erase p) := Nat.dvd_of_mul_dvd_mul_right hp.pos
    (by rw [radical,prod_erase_mul S (fun p => p) hm]; exact he)
  have ht := Nat.mem_primeFactors.mpr ⟨hp,hd,(radical_pos hs).ne'⟩
  rw [radical_exact hs] at ht
  exact (mem_erase.mp ht).1 rfl

lemma radical_big (hL : 2 ≤ L) (h : Allowed L S) (hne : S.Nonempty) :
    2 < radical S := by
  obtain ⟨p,hp⟩ := hne
  exact lt_of_lt_of_le (hL.trans_lt (h.2 p hp)) (Nat.le_of_dvd (radical_pos h.1) (radical_dvd hp))

lemma radical_funds (hL : 2 ≤ L) (hg : 0 < g) (h : Allowed L S)
    (he : pay noHalf S ≤ g) : minimumDegree (radical S) ≤ g := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · simpa [minimumDegree,radical] using hg
  rw [minimumDegree,if_neg (radical_big hL h hne).not_ge]
  apply le_trans _ he
  have hsub : priced (radical S) ⊆ S := (priced_sub _).trans (le_of_eq (radical_exact h.1))
  refine le_trans ?_ (sum_le_sum_of_subset (f := price noHalf) hsub)
  exact le_of_eq (sum_congr rfl (fun p hp => by
    rw [squarefree_part (radical_sf h.1) (priced_sub _ hp),Nat.totient_prime (h.1 p (hsub hp)),
      price,if_neg (show ¬ noHalf p from id)]))

lemma radical_coprime (hm : 0 < m) (hL : m ≤ L) (h : Allowed L S) :
    m.Coprime (radical S) := by
  refine Nat.coprime_prod_right_iff.mpr (fun p hp => Nat.Coprime.symm ?_)
  exact (h.1 p hp).coprime_iff_not_dvd.mpr fun d =>
    (hL.trans_lt (h.2 p hp)).not_ge (Nat.le_of_dvd hm d)

lemma zero_density : Density noHalf 0 := by
  unfold Density
  rw [show rate noHalf = (fun _ => 0) by funext x; simp [rate,count,box,noHalf]]
  exact tendsto_const_nhds

end Extremal

end FrobDef
