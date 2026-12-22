import FrobDef.DescentAction

/-!
From the classical extension-by-extension rank equalities to the least degree fixing the
integral group.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical

def killed (A : Multiset Ω) (n : ℕ) := A.filter (fun z => z^n = 1)

def TateRanks (D : IntegralAction) (A : Multiset Ω) (c : ℕ) : Prop :=
  ∀ n, 0 < n → c * D.invariantRank n = (killed A n).card

variable {n c : ℕ} {A : Multiset Ω} {D : IntegralAction}

lemma killed_le (A : Multiset Ω) (hn : 0 < n) : killed A n ≤ A.filter IsOfFinOrder := by
  apply Multiset.le_iff_count.mpr
  intro x
  rw [killed,Multiset.count_filter,Multiset.count_filter]
  split
  · rename_i h
    rw [if_pos (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,h⟩)]
  exact Nat.zero_le _

lemma killed_eq (hn : 0 < n) :
    (killed A n).card = (A.filter IsOfFinOrder).card ↔ spanOrder A ∣ n := by
  rw [span_dvd]
  constructor
  · intro h x hx
    have he := Multiset.eq_of_le_of_card_le (killed_le A hn) h.ge
    refine finite_dvd.mpr fun ht => ?_
    have h' : x ∈ killed A n := he.symm ▸ Multiset.mem_filter.mpr ⟨hx,ht⟩
    exact (Multiset.mem_filter.mp h').2
  · intro h
    suffices A.filter IsOfFinOrder ≤ killed A n from congrArg Multiset.card
      (le_antisymm (killed_le A hn) this)
    apply Multiset.le_iff_count.mpr
    intro x
    by_cases hx : x ∈ A
    · rw [killed,Multiset.count_filter,Multiset.count_filter]
      split
      · rename_i e
        rw [if_pos (finite_dvd.mp (h _ hx) e)]
      exact Nat.zero_le _
    rw [killed,Multiset.count_filter,Multiset.count_filter,Multiset.count_eq_zero.mpr hx]
    simp

lemma TateRanks.dimension (h : TateRanks D A c) : c * D.rank = (A.filter IsOfFinOrder).card := by
  obtain ⟨j,hj,hd⟩ := D.common
  have hs := Nat.mul_pos hj (span_pos A)
  have ht : D.descends (j * spanOrder A) := by
    intro x
    rw [Function.iterate_mul,Function.iterate_fixed (hd x)]
  rw [← (D.rank_iff _).mp ht,h _ hs]
  exact (killed_eq hs).mpr (dvd_mul_left _ _)

lemma TateRanks.criterion (h : TateRanks D A c) (hc : 0 < c) (hn : 0 < n) :
    D.descends n ↔ spanOrder A ∣ n := by
  rw [D.rank_iff,← Nat.mul_right_inj hc.ne',h _ hn,h.dimension,killed_eq hn]

theorem TateRanks.degree_eq (h : TateRanks D A c) (hc : 0 < c) :
    D.fieldDegree = spanOrder A := by
  apply le_antisymm
  · exact D.degree_min (span_pos _) ((h.criterion hc (span_pos _)).mpr (dvd_refl _))
  exact Nat.le_of_dvd D.degree_spec.1 ((h.criterion hc D.degree_spec.1).mp D.degree_spec.2)

end FrobDef
