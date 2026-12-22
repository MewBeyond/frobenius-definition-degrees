import FrobDef.Incidence

/-!
The special case of Schinzel's determinant bound for rows that split into at most two
directed incidence rows.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open Matrix
namespace Rectification

variable {V : Type} [DecidableEq V] {n : ℕ}

def RowBound (c : Fin n → V) (s : Finset (Fin n)) (M : Matrix (Fin n) (Fin n) ℤ) :=
  (∀ i ∉ s, ∃ x y, M i = arc c x y) ∧
  (∀ i ∈ s, ∃ x y z t, M i = arc c x y + arc c z t)

lemma reduce_rows {c : Fin n → V} {s : Finset (Fin n)} {i : Fin n}
    {M : Matrix (Fin n) (Fin n) ℤ} (hi : i ∉ s) (h : RowBound c (insert i s) M)
    (x y : V) : RowBound c s (M.updateRow i (arc c x y)) := by
  constructor
  · intro j hj
    by_cases he : j = i
    · subst j
      exact ⟨x,y,updateRow_self⟩
    rw [updateRow_ne he]
    exact h.1 _ (by simp [he,hj])
  intro j hj
  rw [updateRow_ne (ne_of_mem_of_not_mem hj hi)]
  exact h.2 _ (mem_insert_of_mem hj)

lemma det_rows {c : Fin n → V} (hc : Function.Injective c)
    (M : Matrix (Fin n) (Fin n) ℤ) (s : Finset (Fin n)) (h : RowBound c s M) :
    |M.det| ≤ (2:ℤ)^s.card := by
  induction s using Finset.induction_on generalizing M with
  | empty =>
    simpa only [card_empty,pow_zero] using unimodular hc M fun i => h.1 i (notMem_empty _)
  | @insert i s hi ih =>
    obtain ⟨x,y,z,t,he⟩ := h.2 i (mem_insert_self _ _)
    have hd := det_updateRow_add M i (arc c x y) (arc c z t)
    rw [← he,updateRow_eq_self] at hd
    rw [hd,card_insert_of_notMem hi,pow_succ,mul_two]
    exact (abs_add_le _ _).trans
      (add_le_add (ih _ (reduce_rows hi h x y)) (ih _ (reduce_rows hi h z t)))

lemma det_pairs {c : Fin n → V} (hc : Function.Injective c)
    (M : Matrix (Fin n) (Fin n) ℤ) (h : ∀ i, ∃ x y z t, M i = arc c x y + arc c z t) :
    |M.det| ≤ (2:ℤ)^n := by
  simpa only [card_univ,Fintype.card_fin] using det_rows hc M univ
    ⟨by simp,fun i _ => h i⟩

end Rectification

end FrobDef
