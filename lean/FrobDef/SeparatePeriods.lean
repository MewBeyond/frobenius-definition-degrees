import FrobDef.JoinPeriods
import FrobDef.Combine

/-!
Split both periods across the marked and unmarked labels. Neither part needs its own realization.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000
open scoped Classical
variable {A B : Multiset Ω} {x y : Ω} {q : ℕ}

def Separated (q : ℕ) (A B : Multiset Ω) : Prop :=
  (∀ x ∈ A, Marked q x) ∧ ∀ y ∈ B, ¬ Marked q y

lemma Separated.no_cross (h : Separated q A B) (c : Sound q (A+B))
    (hx : x ∈ A) (hy : y ∈ B) : ¬ IsOfFinOrder (y/x) :=
  fun hv => h.2 _ hy (marked_transfer (h.1 _ hx) hv (c.nz (Multiset.mem_add.mpr (.inl hx))))

lemma Separated.no_product (h : Separated q A B) (c : Sound q (A+B))
    (hx : x ∈ A) (hy : y ∈ B) : ¬ IsOfFinOrder (pairValue q x y) := by
  intro hv
  have hn := c.nz (c.reciprocal (Multiset.mem_add.mpr (Or.inl hx)))
  have hm : Marked q (mate q x) := (h.1 x hx).move
    (mate_in (c.weil _ (Multiset.mem_add.mpr (Or.inl hx))))
  have e := pair_mate hn c.positive y
  rw [mate_mate c.positive,pairValue,mul_comm] at e
  apply h.2 _ hy
  apply marked_transfer hm _ hn
  rw [← e]
  exact hv

lemma Separated.ends (h : Separated q A B) (c : Sound q (A+B)) :
    dEnd (A+B) = (dEnd A).lcm (dEnd B) := by
  apply Nat.dvd_antisymm _ (Nat.lcm_dvd
    (end_dvd.mpr fun _ hx _ hy => end_value (Multiset.mem_add.mpr (.inl hx))
      (Multiset.mem_add.mpr (.inl hy)))
    (end_dvd.mpr fun _ hx _ hy => end_value (Multiset.mem_add.mpr (.inr hx))
      (Multiset.mem_add.mpr (.inr hy))))
  apply end_dvd.mpr
  intro x hx y hy
  rcases Multiset.mem_add.mp hx with h1|h1 <;> rcases Multiset.mem_add.mp hy with h2|h2
  · exact (end_value h1 h2).trans (Nat.dvd_lcm_left _ _)
  · exact finite_dvd.mpr fun e => False.elim (h.no_cross c h1 h2
      (by rw [← inv_div]; exact finite_inv e))
  · exact finite_dvd.mpr fun e => False.elim (h.no_cross c h2 h1 e)
  exact (end_value h1 h2).trans (Nat.dvd_lcm_right _ _)

lemma Separated.classes (h : Separated q A B) (c : Sound q (A+B)) :
    dNS q (A+B) = (dNS q A).lcm (dNS q B) := by
  apply Nat.dvd_antisymm _ (Nat.lcm_dvd (ns_increases (Multiset.le_add_right ..))
    (ns_increases (Multiset.le_add_left ..)))
  apply ns_dvd.mpr
  intro x hx y hy
  rcases Multiset.mem_add.mp hx with h1|h1
  · rw [Multiset.erase_add_left_pos _ h1] at hy
    rcases Multiset.mem_add.mp hy with h2|h2
    · exact (ns_value h1 h2).trans (Nat.dvd_lcm_left _ _)
    exact finite_dvd.mpr fun e => False.elim (h.no_product c h1 h2 e)
  rw [Multiset.erase_add_right_pos _ h1] at hy
  rcases Multiset.mem_add.mp hy with h2|h2
  · rw [pairValue,mul_comm]
    exact finite_dvd.mpr fun e => False.elim (h.no_product c h2 h1 e)
  exact (ns_value h1 h2).trans (Nat.dvd_lcm_right _ _)

end FrobDef
