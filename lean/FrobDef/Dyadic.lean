import FrobDef.Cap

/-!
Above the fourth roots a witness yields either one full payment or a pair of
half-payments. In the second case the receiving orbits are distinct.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Witness

variable {G : GroupQ} {k R t : ℕ} {ζ u v : Ω}

lemma dyadic (w : Witness G R 2 (k+1) u v ζ t)
    (hu : budget G R (2^(k+2)) (u^t) < bill G R (2^(k+2)) u)
    (hv : budget G R (2^(k+2)) (u^t) < bill G R (2^(k+2)) v) :
    bill G R (2^(k+2)) u ≤ 2 * budget G R (2^(k+2)) (u^t) ∧
    bill G R (2^(k+2)) v ≤ 2 * budget G R (2^(k+2)) (u^t) := by
  let f := w.hz.autToPow ℚ
  let C := (level 4).map f
  let U := (fixes u ⊓ slice G R).map f
  let V := (fixes v ⊓ slice G R).map f
  obtain ⟨hc,hi⟩ := dyadic_cyclic k w.hz
  letI : IsCyclic C := hc
  have eu : Nat.card U = bill G R (2^(k+2)) u := multiplier_card w.hz _
  have ev : Nat.card V = bill G R (2^(k+2)) v := multiplier_card w.hz _
  have du := eu.symm ▸ w.dividend u
  have dv := ev.symm ▸ w.dividend v
  rw [← eu] at hu ⊢
  rw [← ev] at hv ⊢
  have hd := Nat.mul_pos (by decide : 0 < 2)
    (budget_pos G R (by positivity : 0 < 2^(k+2)) (u^t))
  have cp : Nat.card ↥(U ⊓ V) ≤ budget G R (2^(k+2)) (u^t) := w.cap
  constructor
  · apply face_bound (C := C) hi du dv cp hv
    intro h
    obtain ⟨_,⟨τ,ht,rfl⟩,hτ⟩ := Set.not_subset.mp h
    have hτ' : τ ∉ level 4 := fun a => hτ ⟨τ,a,rfl⟩
    apply spin_bound w.hz hd
    rintro _ ⟨σ,hs,rfl⟩
    rw [spin_apply]
    apply free_face (Nat.le_add_left _ k) w.hz hτ'
    rw [correction_symm (by positivity) w.hz]
    exact w.crossing ⟨hs.1,hs.2.2⟩ ⟨ht.1,ht.2.2⟩
  · rw [inf_comm] at cp
    apply face_bound (C := C) hi dv du cp hu
    intro h
    obtain ⟨_,⟨σ,hs,rfl⟩,hσ⟩ := Set.not_subset.mp h
    apply spin_bound w.hz hd
    rintro _ ⟨τ,ht,rfl⟩
    rw [spin_apply]
    exact free_face (Nat.le_add_left _ k) w.hz (show σ ∉ level 4 from fun a => hσ ⟨σ,a,rfl⟩)
      (w.crossing ⟨hs.1,hs.2.2⟩ ⟨ht.1,ht.2.2⟩)

end Witness

end FrobDef
