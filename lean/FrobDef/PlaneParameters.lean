import FrobDef.PlaneLabels

/-!
The signed normalized representatives give distinct spectra and exhaust the minimal
ones.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
namespace Singer

variable {F : BaseField} {l q : ℕ} [NeZero l] {S T : Finset (ZMod l)}
    {ζ x : Ω}

def Normalized (q l : ℕ) [NeZero l] :=
  {S : Finset (ZMod l) // Planar q S ∧ center S = 1}

abbrev Parameter (q l : ℕ) [NeZero l] := Bool × Normalized q l

def pointOf (ζ : Ω) (c : Parameter q l) := signed c.1 c.2.val ζ

def labels (ζ : Ω) (c : Parameter q l) := (block ⊤ (pointOf ζ c)).val

variable [Fact l.Prime]

lemma parameter_injective (he : l = F.q^2+F.q+1) (hz : IsPrimitiveRoot ζ l) :
    Function.Injective (labels (q := F.q) (l := l) ζ) := by
  have hp : l.Prime := Fact.out
  rintro ⟨b,⟨S,hS,h₁⟩⟩ ⟨c,⟨T,hT,h₂⟩⟩ h
  have hm : signed b S ζ ∈ block ⊤ (signed c T ζ) := by
    change (block ⊤ (signed b S ζ)).val = (block ⊤ (signed c T ζ)).val at h
    rw [← Finset.val_inj.mp h]
    exact mem_self _ _
  obtain ⟨σ,_,hσ⟩ := mem_block.mp hm
  obtain ⟨a,ha,hs⟩ := unit_action hz σ
  rw [signed_move hz c T ha hs] at hσ
  obtain ⟨rfl,hd⟩ := labels_unique he hp hz (dilate_planar hT ha) hS hσ
  rw [← hd,dilate_center ha,h₂,mul_one] at h₁
  have hi : T = S := by simpa [dilate,h₁] using hd
  clear hd
  subst S
  rfl

lemma normal_form (hz : IsPrimitiveRoot ζ l) (hv : OffCenter q ζ l x) :
    ∃ c : Parameter q l, pointOf ζ c ∈ block ⊤ x := by
  obtain ⟨S,hS,hc,h⟩ := hv
  have hm : ∃ b, x = signed b S ζ :=
    h.elim (fun hx => ⟨false,hx⟩) (fun hx => ⟨true,hx⟩)
  obtain ⟨b,rfl⟩ := hm
  have ht := inv_ne_zero hc
  exact ⟨⟨b,⟨_,dilate_planar hS ht,by rw [dilate_center ht,inv_mul_cancel₀ hc]⟩⟩,
    signed_block hz b S ht⟩

lemma point_off (ζ : Ω) (c : Parameter q l) : OffCenter q ζ l (pointOf ζ c) := by
  obtain ⟨b,S,hS,hc⟩ := c
  refine ⟨S,hS,by rw [hc]; exact one_ne_zero,?_⟩
  cases b
  · exact Or.inl rfl
  exact Or.inr rfl

end Singer

end FrobDef
