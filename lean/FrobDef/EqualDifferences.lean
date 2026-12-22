import FrobDef.MinorLift

/-!
Encode repeated directed differences by integer rows and record the constant and residue
solutions.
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

variable {p : ℕ}

def Relation (f : V → ZMod p) :=
  {z : V × V × V × V // f z.1 - f z.2.1 = f z.2.2.1 - f z.2.2.2}

def system (f : V → ZMod p) : Matrix (Relation f) V ℤ :=
  Matrix.of fun z j => arc id z.val.1 z.val.2.1 j +
    arc id z.val.2.2.2 z.val.2.2.1 j

lemma system_minor {f : V → ZMod p} {r : Fin n → Relation f} {c : Fin n → V}
    (h : MaxMinor (system f) r c) : |((system f).submatrix r c).det| ≤ (2:ℤ)^n := by
  apply det_pairs (inject_columns h.nz)
  intro i
  exact ⟨(r i).val.1,(r i).val.2.1,(r i).val.2.2.2,(r i).val.2.2.1,rfl⟩

variable [Fintype V]

lemma system_apply {f : V → ZMod p} (w : V → ℤ) (z : Relation f) :
    (system f).mulVec w z = w z.val.1 - w z.val.2.1 +
      (w z.val.2.2.2 - w z.val.2.2.1) := by
  simp [system,mulVec,dotProduct,arc,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib]

lemma system_ones {f : V → ZMod p} (z : Relation f) : ∑ j, system f z j = 0 := by
  simpa [mulVec,dotProduct] using (system_apply (fun _ => 1) z)

lemma system_residues [NeZero p] {f : V → ZMod p} (z : Relation f) :
    ((system f).mulVec (fun j => (f j).val) z : ZMod p) = 0 := by
  rw [system_apply,Int.cast_add,Int.cast_sub,Int.cast_sub]
  simp only [Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [z.property]
  ring

lemma system_unit {f : V → ZMod p} {r : Fin n → Relation f} {c : Fin n → V}
    (h : MaxMinor (system f) r c) (hp : 2^(Fintype.card V-1) < p) :
    (((system f).submatrix r c).det : ZMod p) ≠ 0 := by
  have hn := minor_proper h system_ones
  have hb : |((system f).submatrix r c).det| < (p:ℤ) := (system_minor h).trans_lt
    (by exact_mod_cast lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hn) hp)
  intro he
  exact h.nz (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp he) (by rw [Int.natAbs_natCast]; exact_mod_cast (by simpa using hb : (((system f).submatrix r c).det.natAbs : ℤ) < p)))

end Rectification

end FrobDef
