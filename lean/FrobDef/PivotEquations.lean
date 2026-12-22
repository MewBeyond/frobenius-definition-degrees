import FrobDef.MaxMinor

/-!
An enlarged determinant vanishes by maximality. Expansion along the added column
propagates the pivot equations to all rows.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open Matrix
namespace Rectification

variable {I V : Type} {n : ℕ} {R : Matrix I V ℤ}
    {r : Fin n → I} {c : Fin n → V}

def prepend {α : Type} (a : α) (f : Fin n → α) : Fin (n+1) → α :=
  Fin.cons a f

lemma prepend_zero {α : Type} (a : α) (f : Fin n → α) : prepend a f 0 = a := rfl

lemma prepend_succ {α : Type} (a : α) (f : Fin n → α) (j : Fin n) :
    prepend a f j.succ = f j := Fin.cons_succ _ _ _

def cofactor (R : Matrix I V ℤ) (s : Fin (n+1) → I) (c : Fin n → V) (i : Fin (n+1)) :=
  (-1:ℤ)^i.val * (R.submatrix (s ∘ i.succAbove) c).det

lemma expand (R : Matrix I V ℤ) (s : Fin (n+1) → I) (c : Fin n → V) (j : V) :
    (R.submatrix s (prepend j c)).det =
      ∑ i, cofactor R s c i * R (s i) j := by
  rw [det_succ_column_zero]
  apply sum_congr rfl
  intro i _
  have he : (prepend j c) ∘ Fin.succ = c := funext (prepend_succ _ _)
  rw [submatrix_submatrix,he,submatrix_apply,prepend_zero,cofactor]
  ring

variable [Fintype V]

lemma MaxMinor.relation (h : MaxMinor R r c) (i : I) (v : V → ℤ) :
    ∑ k, cofactor R (prepend i r) c k * R.mulVec v (prepend i r k) = 0 := by
  simp only [mulVec,dotProduct,mul_sum,← mul_assoc]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  rw [← sum_mul,← expand,h.next,zero_mul]

lemma MaxMinor.complete (h : MaxMinor R r c) {v : V → ℤ}
    (he : ∀ j, R.mulVec v (r j) = 0) (i : I) : R.mulVec v i = 0 := by
  have hh := h.relation i v
  have he' : (prepend i r) ∘ Fin.succ = r := funext (prepend_succ _ _)
  rw [Fin.sum_univ_succ] at hh
  simp only [prepend_succ,he,mul_zero,sum_const_zero,add_zero,prepend_zero] at hh
  rw [cofactor,Fin.succAbove_zero,he',Fin.val_zero,pow_zero,one_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left h.nz

end Rectification

end FrobDef
