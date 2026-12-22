import FrobDef.FewOrders

/-!
Compute the exact discrepancy contributed by an isolated pair, including absorption of
its order in the class degree.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
variable {A B : Multiset Ω} {x y z : Ω} {q n : ℕ}

lemma Isolated.labels (h : Isolated q A x) (a : Sound q A) :
    A.filter (Marked q) = {x,mate q x} := by
  obtain ⟨hx,hm,hn,hc,hd,he⟩ := h
  apply Multiset.ext.mpr
  intro y
  change _ = Multiset.count y (x ::ₘ {mate q x})
  rw [Multiset.count_cons,Multiset.count_singleton]
  by_cases hy : y = x
  · subst y
    rw [Multiset.count_filter_of_pos hm,hc,if_neg hn.symm,if_pos rfl,zero_add]
  rw [if_neg hy,add_zero]
  by_cases h' : y = mate q x
  · subst y
    rw [if_pos rfl,Multiset.count_filter_of_pos (hm.move (mate_in (a.weil _ hx))),hd]
  rw [if_neg h',Multiset.count_eq_zero]
  intro h
  obtain ⟨h1,h2⟩ := Multiset.mem_filter.mp h
  exact (he _ h1 h2).elim hy h'

lemma from_labels (hn : mate q x ≠ x) (he : A.filter (Marked q) = {x,mate q x}) :
    Isolated q A x := by
  have hx := Multiset.mem_filter.mp (show x ∈ A.filter (Marked q) by rw [he]; simp)
  have hy := Multiset.mem_filter.mp (show mate q x ∈ A.filter (Marked q) by rw [he]; simp)
  change _ = x ::ₘ {mate q x} at he
  refine ⟨hx.1,hx.2,hn,?_,?_,?_⟩
  · rw [← Multiset.count_filter_of_pos hx.2,he,Multiset.count_cons,Multiset.count_singleton,
      if_neg hn.symm,if_pos rfl,zero_add]
  · rw [← Multiset.count_filter_of_pos hy.2,he,Multiset.count_cons,Multiset.count_singleton,
      if_neg hn,if_pos rfl,add_zero]
  intro y h hy
  have hy' := Multiset.mem_filter.mpr ⟨h,hy⟩
  rwa [he,Multiset.mem_cons,Multiset.mem_singleton] at hy'

lemma Isolated.formula (h : Isolated q A x) (a : Sound q A) :
    dEnd A = (dNS q A).lcm (orderOf (angle q x)) := by
  obtain ⟨hx,hm,_,_,_,he⟩ := h
  apply Nat.dvd_antisymm _ (Nat.lcm_dvd a.divides (by
    rw [← finite_eq hm]; exact a.all_angles hx))
  refine a.diagonal.mpr ⟨Nat.dvd_lcm_left _ _,fun y hy => ?_⟩
  refine dvd_trans ?_ (Nat.dvd_lcm_right _ _)
  apply finite_dvd.mpr
  intro h
  rcases he y hy h with rfl|rfl
  · exact pow_orderOf_eq_one _
  rw [mate_angle a.positive (a.nz hx),inv_pow,pow_orderOf_eq_one,inv_one]

theorem discrepancy (a : Sound q A) :
    dNS q A ∣ dEnd A ∧ (dEnd A = dNS q A ∨ ∃ x, x ∈ A ∧ mate q x ≠ x ∧
      A.filter (Marked q) = {x,mate q x} ∧ Exception (orderOf (angle q x)) ∧
      dEnd A = (dNS q A).lcm (orderOf (angle q x))) := by
  refine ⟨a.divides,(isolated_or_equal a).imp id ?_⟩
  rintro ⟨x,hx⟩
  exact ⟨x,hx.1,hx.2.2.1,hx.labels a,hx.orders a,hx.formula a⟩

lemma Exception.divisor {r d : ℕ} (h : Exception r) (hd : d ∣ r) :
    QuotientValue d := by
  have hp : 0 < r ∧ r ≤ 6 := by unfold Exception at h; omega
  have h0 := Nat.pos_of_dvd_of_pos hd hp.1
  have h1 := Nat.le_of_dvd hp.1 hd
  unfold QuotientValue Exception
  by_cases he : d = 5
  · subst d
    rcases h with rfl|rfl|rfl|rfl <;> revert hd <;> decide
  omega

theorem quotient_list (a : Sound q A) : QuotientValue (dEnd A / dNS q A) := by
  have hn : 0 < dNS q A := span_pos _
  rcases isolated_or_equal a with he|⟨x,h⟩
  · left; rw [he,Nat.div_self hn]
  apply (h.orders a).divisor
  apply Nat.dvd_of_mul_dvd_mul_left hn
  rw [Nat.mul_div_cancel' a.divides,h.formula a]
  exact Nat.lcm_dvd_mul _ _

theorem pure_coincidence (a : Sound q A) (hl : 2 < A.card)
    (h : ∀ x ∈ A, Marked q x) : dEnd A = dNS q A := by
  rcases isolated_or_equal a with he | ⟨x,hx⟩
  · exact he
  have he := hx.labels a
  rw [Multiset.filter_eq_self.mpr h] at he
  rw [he,Multiset.card_pair] at hl
  omega

end FrobDef
