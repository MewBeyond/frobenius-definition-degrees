import FrobDef.Traces

/-!
Compute the effect of products on the periods when one factor has no marked label or one
factor has only marked labels.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
variable {A B : Multiset Ω} {x y z : Ω} {q n : ℕ}

lemma none_marked {F : BaseField} (h : Sound F.q B) (hb : F.Ordinary B) (hy : y ∈ B) :
    ¬Marked F.q y := fun he =>
  F.no_ordinary (J := .ordinary) (A := B) hb hy (h.nz hy) he rfl

lemma trivial_order (a : Sound q A) (h : ∀ x ∈ A, ¬ Marked q x) (hv : dNS q A = 1) :
    dEnd A = 1 := by
  apply Nat.eq_one_of_dvd_one
  exact a.diagonal.mpr ⟨dvd_of_eq hv,fun _ hx => finite_dvd.mpr fun hh => False.elim (h _ hx hh)⟩

lemma mixed_order (a : Sound q A) (b : Sound q B) (hv : dEnd B = 1)
    (h : ∀ x ∈ A, Marked q x ∨ x ∈ B) (u : ∀ y ∈ B, ¬ Marked q y)
    (hx : x ∈ A) (hy : y ∈ B) : finiteOrder (pairValue q x y) = 1 := by
  apply Nat.eq_one_of_dvd_one
  rcases h x hx with hm|hm
  · apply finite_dvd.mpr
    intro he
    have hn := u _ (b.reciprocal hy)
    exfalso
    apply hn
    have hh := pair_mate (b.nz (b.reciprocal hy)) b.positive x
    rw [mate_mate b.positive] at hh
    rw [hh] at he
    exact marked_transfer hm (by rw [← inv_div]; exact finite_inv he) (a.nz hx)
  · exact b.end_pair.mp (dvd_of_eq hv) x hm y hy

lemma joint_ns (a : Sound q A) (b : Sound q B) (hv : dEnd B = 1)
    (h : ∀ x ∈ A, Marked q x ∨ x ∈ B) (u : ∀ y ∈ B, ¬ Marked q y)
    (ha : dNS q A = 1) : dNS q (A+B) = 1 := by
  apply Nat.eq_one_of_dvd_one
  apply ns_dvd.mpr
  intro x hx y hy
  rcases Multiset.mem_add.mp hx with hx|hx
  · rw [Multiset.erase_add_left_pos _ hx] at hy
    rcases Multiset.mem_add.mp hy with hy|hy
    · exact (ns_value hx hy).trans (dvd_of_eq ha)
    exact dvd_of_eq (mixed_order a b hv h u hx hy)
  rw [Multiset.erase_add_right_pos _ hx] at hy
  rcases Multiset.mem_add.mp hy with hy|hy
  · rw [pairValue,mul_comm]
    exact dvd_of_eq (mixed_order a b hv h u hy hx)
  exact b.end_pair.mp (dvd_of_eq hv) x hx y (Multiset.mem_of_mem_erase hy)

lemma joint_end (a : Sound q A) (c : Sound q (A+B))
    (h : ∀ y ∈ B, ¬ Marked q y) (hd : dNS q (A+B) = 1) :
    dEnd (A+B) = dEnd A := by
  apply Nat.dvd_antisymm
  · refine c.diagonal.mpr ⟨by rw [hd]; exact one_dvd _,?_⟩
    intro x hx
    rcases Multiset.mem_add.mp hx with h'|h'
    · exact a.all_angles h'
    exact finite_dvd.mpr fun e => False.elim (h x h' e)
  exact end_dvd.mpr fun _ hx _ hy => end_value (Multiset.mem_add.mpr (Or.inl hx))
    (Multiset.mem_add.mpr (Or.inl hy))

end FrobDef
