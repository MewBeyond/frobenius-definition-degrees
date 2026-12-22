import FrobDef.SplitRows

/-!
Choose a largest nonsingular square minor of the relation matrix. A nonzero kernel
vector forces its size below the number of columns.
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

structure MaxMinor (R : Matrix I V ℤ) (r : Fin n → I) (c : Fin n → V) : Prop where
  nz : (R.submatrix r c).det ≠ 0
  next : ∀ (a : Fin (n+1) → I) (b : Fin (n+1) → V), (R.submatrix a b).det = 0

lemma inject_columns (h : (R.submatrix r c).det ≠ 0) : Function.Injective c := by
  intro i j he
  by_contra hn
  exact h (det_zero_of_column_eq hn fun k => by rw [submatrix_apply,submatrix_apply,he])

variable [Fintype V]

lemma minor_bound (h : (R.submatrix r c).det ≠ 0) : n ≤ Fintype.card V := by
  simpa using Fintype.card_le_of_injective _ (inject_columns h)

lemma choose_minor (R : Matrix I V ℤ) : ∃ n r c, MaxMinor (n := n) R r c := by
  classical
  let P (k : ℕ) := ∃ (r : Fin k → I) (c : Fin k → V), (R.submatrix r c).det ≠ 0
  have h0 : P 0 := ⟨Fin.elim0,Fin.elim0,by simp⟩
  let n := Nat.findGreatest P (Fintype.card V)
  obtain ⟨r,c,h⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le (Fintype.card V)) h0
  refine ⟨n,r,c,h,fun a b => ?_⟩
  by_contra he
  exact (Nat.lt_succ_self n).not_ge
    (Nat.le_findGreatest (P := P) (minor_bound he) ⟨a,b,he⟩)

lemma minor_proper (h : MaxMinor R r c) (hs : ∀ i, ∑ j, R i j = 0) :
    n ≤ Fintype.card V - 1 := by
  have hc := minor_bound h.nz
  by_contra he
  have hn : n = Fintype.card V := by omega
  let e : Fin n ≃ V := Equiv.ofBijective c ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inject_columns h.nz,by rw [Fintype.card_fin,hn]⟩)
  have hv : (R.submatrix r c).mulVec (fun _ => 1) = 0 := by
    ext i
    simp only [mulVec,dotProduct,submatrix_apply,mul_one,Pi.zero_apply]
    exact (e.sum_comp (R (r i))).trans (hs _)
  exact one_ne_zero (congrFun (eq_zero_of_mulVec_eq_zero h.nz hv) ⟨0,by omega⟩)

end Rectification

end FrobDef
