import FrobDef.Price

/-!
Deal separately with targets one and two and include the empty root set in the
elementary estimates.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {M : ℕ} {S : Finset Ω}

lemma finite_one : finiteOrder 1 = 1 := by simp [finiteOrder]

lemma period_single (x : Ω) (hx : x ≠ 0) : period {x} = 1 := by
  apply Nat.eq_one_of_dvd_one
  rw [period_dvd]; simp [div_self hx,finite_one]

lemma period_empty : period ∅ = 1 := Nat.eq_one_of_dvd_one (by rw [period_dvd]; simp)

lemma two_card (hc : Clean S) (hd : 2 ∣ period S) : 2 ≤ S.card := by
  rcases S.eq_empty_or_nonempty with he | he
  · rw [he,period_empty] at hd
    exact False.elim (by revert hd; decide)
  by_contra! h
  obtain ⟨x,rfl⟩ := card_eq_one.mp (by have := card_pos.mpr he; omega : S.card = 1)
  rw [period_single x (hc _ (mem_singleton_self _))] at hd
  revert hd
  decide

theorem inverse_bound (h : 0 < M) (st : Stable ⊤ S) (hc : Clean S)
    (hs : S.Nonempty) (hd : M ∣ period S) : minimumDegree M ≤ S.card := by
  rw [minimumDegree]
  split
  · by_cases he : M = 2
    · subst M; exact two_card hc hd
    have := card_pos.mpr hs
    omega
  exact cost_bound (full_top M) st hc hd

end FrobDef
