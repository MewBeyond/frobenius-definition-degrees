import FrobDef.Cycling

/-!
A cyclic face of index two permits two half-payments.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {D : Type} [CommGroup D] [Finite D] {U V C : Subgroup D} {a d : ℕ}

lemma card_mono (hle : U ≤ V) : Nat.card U ≤ Nat.card V :=
  Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hle)

lemma cyclic_cap [IsCyclic D] {p : ℕ} (hp : p.Prime)
    (hu : Nat.card U ∣ p^a) (hv : Nat.card V ∣ p^a)
    (hi : Nat.card ↥(U ⊓ V) ≤ d) : Nat.card U ≤ d ∨ Nat.card V ≤ d := by
  rcases comparable_pp hp hu hv with h|h
  · exact Or.inl (by rwa [inf_eq_left.mpr (cyclic_nested h)] at hi)
  · exact Or.inr (by rwa [inf_eq_right.mpr (cyclic_nested h)] at hi)

omit [Finite D] in
lemma index_pair (hc : C.index = 2) (U : Subgroup D) :
    Nat.card U ≤ 2 * Nat.card ↥(U ⊓ C) := by
  have h := Subgroup.relIndex_dvd_index_of_normal C U
  rw [hc] at h
  have he : Nat.card ↥(U ⊓ C) * C.relIndex U = Nat.card U := by
    rw [inf_comm,← Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (inf_le_right : C ⊓ U ≤ U)).toEquiv, ← Subgroup.inf_relIndex_right C U]
    exact Subgroup.card_mul_index _
  rw [← he,mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (by decide) h)

lemma face_bound [IsCyclic C] (hc : C.index = 2)
    (hu : Nat.card U ∣ 2^a) (hv : Nat.card V ∣ 2^a)
    (hi : Nat.card ↥(U ⊓ V) ≤ d) (hv' : d < Nat.card V)
    (out : ¬ V ≤ C → Nat.card U ≤ 2*d) : Nat.card U ≤ 2*d := by
  by_cases h : V ≤ C
  · have hf := inf_le_right (a := U) (b := C)
    rcases within_cyclic hf h Nat.prime_two
      ((Subgroup.card_dvd_of_le inf_le_left).trans hu) hv with e | e
    · exact (index_pair hc U).trans (Nat.mul_le_mul_left _
        ((card_mono (le_inf inf_le_left e)).trans hi))
    · exact False.elim (hv'.not_ge ((card_mono (le_inf (e.trans inf_le_left) le_rfl)).trans hi))
  · exact out h

end FrobDef
