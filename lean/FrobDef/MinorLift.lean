import FrobDef.PivotEquations

/-!
Correct an integer representative after scaling by a nonzero minor. All changes to the
scaled representative are multiples of p.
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

variable [Fintype V] [DecidableEq V] {p : ℕ}

def embed (c : Fin n → V) : Matrix V (Fin n) ℤ :=
  Matrix.of fun i j => if i = c j then 1 else 0

lemma pivot_vec (R : Matrix I V ℤ) (r : Fin n → I) (c : Fin n → V)
    (v : Fin n → ℤ) (i : Fin n) :
    R.mulVec ((embed c).mulVec v) (r i) = (R.submatrix r c).mulVec v i := by
  rw [mulVec_mulVec]
  have he (j : Fin n) : (R * embed c) (r i) j = R (r i) (c j) := by
    simp [mul_apply,embed]
  simp only [mulVec,dotProduct,he,submatrix_apply]

lemma MaxMinor.lift (h : MaxMinor R r c) (w : V → ℤ)
    (hw : ∀ i, (R.mulVec w i : ZMod p) = 0) :
    ∃ v : V → ℤ, (∀ i, R.mulVec v i = 0) ∧
      ∀ j, (v j : ZMod p) = ((R.submatrix r c).det : ZMod p) * (w j : ZMod p) := by
  choose t ht using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (hw i)
  let U := R.submatrix r c
  let b := t ∘ r
  let u := (embed c).mulVec (U.cramer b)
  refine ⟨U.det • w - (p:ℤ) • u,h.complete ?_,fun j => ?_⟩
  · intro j
    rw [mulVec_sub,mulVec_smul,mulVec_smul,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul,ht]
    unfold u
    rw [pivot_vec]
    change U.det * ((p : ℤ) * b j) - (p:ℤ) * U.mulVec (U.cramer b) j = 0
    rw [mulVec_cramer,Pi.smul_apply,smul_eq_mul]
    ring
  simp [U]

end Rectification

end FrobDef
