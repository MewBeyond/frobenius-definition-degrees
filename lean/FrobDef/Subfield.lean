import FrobDef.LocalAllocation

/-!
Separate the index above the common field from the simultaneous subfield contribution.
No coprimality between the two prices is needed.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {G : GroupQ} {R b : ℕ} {u v : Ω}

lemma level_order {A B : GroupQ} (h : A ≤ B) (R : ℕ) :
    (level R).relIndex A ∣ (level R).relIndex B := by
  rw [← Subgroup.relIndex_sup_right,← Subgroup.relIndex_sup_right B]
  exact ⟨_,(Subgroup.relIndex_mul_relIndex _ _ _ le_sup_right (sup_le_sup_right h _)).symm⟩

lemma joint_price (h : Full G R) (hr : 0 < R) (hb : b ∣ R)
    (he : enriched G b u) :
    width (slice G R) u * b.totient ∣ width G u := by
  have hb' := Nat.pos_of_dvd_of_pos hb hr
  have hf := h.of_dvd hb
  let A := fixes u ⊓ G
  have hc : (level R).relIndex A ∣ (level R).relIndex (level b ⊓ G) :=
    level_order (le_inf he inf_le_right) _
  obtain ⟨r,heq⟩ := hc
  have key : (level R).relIndex A * width G u =
      width (slice G R) u * ((level R).relIndex (level b ⊓ G) * b.totient) := by
    rw [← hf.price hb',Subgroup.relIndex_inf_mul_relIndex,
      inf_eq_left.mpr (level_anti hb),slice,width,width,Subgroup.relIndex_inf_mul_relIndex,
      Subgroup.relIndex_inf_mul_relIndex,inf_comm]
  have hpos : 0 < (level R).relIndex A :=
    Nat.pos_of_dvd_of_pos (level_order (A := A) (B := G) inf_le_right _)
      (by rw [h.price hr]; exact Nat.totient_pos.mpr hr)
  use r
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [key,heq]; ac_rfl

lemma conjugate_slice (R : ℕ) {σ τ : Γ} (hs : σ ∈ G) (ht : τ ∈ slice G R) :
    σ * τ * σ⁻¹ ∈ slice G R :=
  ⟨(level_normal _).conj_mem τ ht.1 σ,G.mul_mem (G.mul_mem hs ht.2) (G.inv_mem hs)⟩

lemma suborbit_le (h : v ∈ block G u) (R : ℕ) :
    width (slice G R) u ≤ width (slice G R) v := by
  obtain ⟨σ,hs,rfl⟩ := mem_block.mp h
  rw [← card_block,← card_block]
  apply card_le_card_of_injOn σ _ σ.injective.injOn
  intro z hz
  obtain ⟨τ,ht,rfl⟩ := mem_block.mp hz
  refine mem_block.mpr ⟨_,conjugate_slice _ hs ht,?_⟩
  change σ (τ (σ.symm (σ u))) = _
  rw [σ.symm_apply_apply]

lemma block_reverse (h : v ∈ block G u) : u ∈ block G v := by
  rw [block_eq h]; exact mem_self _ _

lemma suborbit_eq (h : v ∈ block G u) (R : ℕ) :
    width (slice G R) v = width (slice G R) u :=
  le_antisymm (suborbit_le (block_reverse h) R) (suborbit_le h R)

lemma enrich_move (h : v ∈ block G u) (he : enriched G b u) :
    enriched G b v := by
  obtain ⟨σ,hs,rfl⟩ := mem_block.mp h
  intro τ ht
  have hc : σ⁻¹ * τ * σ ∈ level b := by
    apply he
    refine ⟨?_,G.mul_mem (G.mul_mem (G.inv_mem hs) ht.2) hs⟩
    change σ.symm (τ (σ u)) = u
    rw [mem_fixes.mp ht.1,σ.symm_apply_apply]
  simpa only [← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right] using (level_normal b).conj_mem _ hc σ

lemma equal_width (h : v ∈ block G u) : width G v = width G u := by
  rw [← card_block,← card_block,block_eq h]

end FrobDef
