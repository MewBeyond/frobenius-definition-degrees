import FrobDef.Translations

/-!
Stabilizer images in the group of cyclotomic multipliers.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {n d r : ℕ} {ζ x y : Ω} {G B : GroupQ} {σ τ : Γ}

def spin (ζ : Ω) (a : (ZMod n)ˣ) := ζ ^ (a : ZMod n).val / ζ

section
variable [NeZero n] (hz : IsPrimitiveRoot ζ n)

lemma spin_apply (σ : Γ) : spin ζ (hz.autToPow ℚ σ) = step ζ σ := by
  rw [spin,hz.autToPow_spec ℚ,step]

include hz in
lemma spin_inj : Function.Injective (spin (n := n) ζ) := by
  intro a b h
  apply Units.ext
  apply ZMod.val_injective
  exact hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    ((div_left_inj' (hz.ne_zero (NeZero.ne n))).mp h)

lemma multiplier_ker : (hz.autToPow ℚ).ker = level n := by
  rw [level_eq hz (NeZero.pos n)]
  ext σ
  rw [MonoidHom.mem_ker,← map_one (hz.autToPow ℚ), (spin_inj hz).eq_iff.symm,
    spin_apply,spin_apply,step,step,div_left_inj' (hz.ne_zero (NeZero.ne n))]
  rfl

lemma multiplier_card (G : GroupQ) :
    Nat.card (G.map (hz.autToPow ℚ)) = (level n).relIndex G := by
  rw [← Subgroup.relIndex_ker,multiplier_ker]

lemma splitting (B : GroupQ) (x : Ω) :
    Nat.card ((fixes x ⊓ B).map (hz.autToPow ℚ)) * width B x =
    width (level n ⊓ B) x * Nat.card (B.map (hz.autToPow ℚ)) := by
  rw [multiplier_card,multiplier_card,width,width,Subgroup.relIndex_inf_mul_relIndex,
      Subgroup.relIndex_inf_mul_relIndex,inf_comm]

include hz in
lemma spin_bound {U : Subgroup (ZMod n)ˣ} (hd : 0 < d)
    (h : ∀ u ∈ U, spin ζ u ^ d = 1) : Nat.card U ≤ d := by
  haveI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨z,hz'⟩ := primitive hd
  choose i hi he using fun u : U => hz'.eq_pow_of_pow_eq_one (h _ u.property)
  rw [← Nat.card_fin d]
  apply Nat.card_le_card_of_injective (fun u => (⟨i u,hi u⟩ : Fin d))
  intro u v e
  apply Subtype.ext
  apply spin_inj hz
  rw [← he u,← he v,show i u = i v from congrArg Fin.val e]

end

lemma orbit_image {D : Type} [CommGroup D] (f : Γ →* D)
    (hy : y ∈ block G x) (r : ℕ) :
    (fixes y ⊓ (level r ⊓ G)).map f ≤ (fixes x ⊓ (level r ⊓ G)).map f := by
  obtain ⟨σ,hs,rfl⟩ := mem_block.mp hy
  rintro _ ⟨τ,ht,rfl⟩
  refine ⟨σ⁻¹ * τ * σ, ⟨?_,?_,?_⟩,?_⟩
  · change σ.symm (τ (σ x)) = x
    rw [mem_fixes.mp ht.1,σ.symm_apply_apply]
  · simpa only [inv_inv] using (level_normal r).conj_mem τ ht.2.1 σ⁻¹
  · exact G.mul_mem (G.mul_mem (G.inv_mem hs) ht.2.2) hs
  · rw [map_mul,map_mul,map_inv,mul_comm _ (f τ),mul_assoc,inv_mul_cancel,mul_one]

end FrobDef
