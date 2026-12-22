import FrobDef.SpectrumBounds

/-!
Convert the bound on the number of labels into a lower bound on dimension.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical

variable {M l : ℕ}

lemma squarefree_part (h : Squarefree M) (hl : l ∈ M.primeFactors) : part M l = l := by
  have h0 := (Nat.mem_primeFactors.mp hl).2.2
  have he := (Nat.squarefree_iff_factorization_le_one h0).mp h l
  have hs := depth_eq hl
  rw [part_eq hl,show M.factorization l = 1 by omega,pow_one]

namespace BaseField

variable {F : BaseField} {J : Family} {A : Multiset Ω}

theorem label_bound (ha : Sound F.q A) (hi : F.Consistent A) (hJ : F.Matches J A)
    (h : F.Target J M) (hd : M ∣ dEnd A) :
    ∑ l ∈ M.primeFactors, F.amount J l (part M l) ≤ A.card := by
  rcases h with ⟨_,hs,hl⟩ | ⟨rfl,hp⟩
  · rw [sum_congr rfl (fun l he => congrArg (F.amount J l) (squarefree_part hs he))]
    exact large_bound ha hi hJ (primes_of M) hl
      (fun _ he => (Nat.mem_primeFactors.mp he).2.1.trans hd)
  apply spectrum_sum ha (primes_of M) (lt_trans (by decide) hp.1)
  intro l hl
  obtain ⟨h5,hne⟩ := hp.2 l hl
  have hm := (scalar_iff ha).mp (show ScalarAfter F.q A from hJ)
  have hs := primes_of M _ hl
  obtain ⟨x,hx,he⟩ := pure_contains (k := depth M l) hs (by omega) ha hJ ((part_dvd hl).trans hd)
  exact covered_rich hs h5 hne ha hJ hi hx he (part_dvd hl) (fun _ => hm x hx)

theorem dimension_lower (ha : Sound F.q A) (hi : F.Consistent A) (hJ : F.Matches J A)
    (h : F.Target J M) (hd : M ∣ dEnd A)
    {g : ℕ} (hg : A.card = 2*g) : F.dimensionCost J M ≤ g := by
  have he := label_bound ha hi hJ h hd
  rw [← F.twice_price J (fun l hl => (h.support.2 l hl).1),hg] at he
  omega

end BaseField

end FrobDef
