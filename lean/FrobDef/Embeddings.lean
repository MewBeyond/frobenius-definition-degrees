import FrobDef.CoefficientField

/-!
The period can be computed using any embedding of the coefficient field.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open Polynomial
open scoped Classical
universe u
variable {K : Type u} [Field K] [NumberField K]

lemma conjugate_maps (ι κ : K →+* Ω) : ∃ σ : Γ, ∀ z, σ (ι z) = κ z := by
  obtain ⟨x,hx⟩ := Field.exists_primitive_element ℚ K
  have h (η : K →+* Ω) : minpoly ℚ (η x) = minpoly ℚ x := by
    let f : K →ₐ[ℚ] Ω := ⟨η,fun c => DFunLike.congr_fun
      (RingHom.ext_rat (η.comp (algebraMap ℚ K)) iq) c⟩
    exact minpoly.algHom_eq f f.injective x
  have hc : IsConjRoot ℚ (κ x) (ι x) := (h κ).trans (h ι).symm
  obtain ⟨σ,hσ⟩ := hc.exists_algEquiv
  refine ⟨σ,fun a => ?_⟩
  have ha : a ∈ IntermediateField.adjoin ℚ ({x} : Set K) := by rw [hx]; trivial
  refine IntermediateField.adjoin_induction ℚ (p := fun z _ => σ (ι z) = κ z)
    ?_ ?_ ?_ ?_ ?_ ha
  · intro _ hy
    rw [Set.mem_singleton_iff.mp hy,hσ]
  · intro t
    change σ ((ι.comp (algebraMap ℚ K)) t) = (κ.comp (algebraMap ℚ K)) t
    rw [RingHom.ext_rat (ι.comp (algebraMap ℚ K)) iq,
      RingHom.ext_rat (κ.comp (algebraMap ℚ K)) iq]
    exact σ.commutes t
  · intro y z _ _ hy hz
    rw [map_add,map_add,hy,hz,map_add]
  · intro y _ hy
    rw [map_inv₀,map_inv₀,hy,map_inv₀]
  · intro y z _ _ hy hz
    rw [map_mul,map_mul,hy,hz,map_mul]

lemma torsion_transport {f : K[X]} (ι κ : K →+* Ω) (hf : f ≠ 0) :
    torsion ι f ∣ torsion κ f := by
  obtain ⟨σ,hσ⟩ := conjugate_maps ι κ
  have hs {x : Ω} (hx : x ∈ zeros ι f) : σ x ∈ zeros κ f := by
    rw [mem_zeros hf] at hx ⊢
    have he : σ.toRingEquiv.toRingHom.comp ι = κ := RingHom.ext hσ
    have hh := congrArg σ.toRingEquiv.toRingHom hx
    rw [eval₂_eq_eval_map, ← eval₂_hom,eval₂_eq_eval_map,Polynomial.map_map,he,eval_map,map_zero] at hh
    exact hh
  refine period_dvd.mpr fun x hx y hy => ?_
  have ht := ratio_dvd (hs hx) (hs hy)
  have he : orderOf (σ (x/y)) = orderOf (x/y) :=
    orderOf_injective σ.toRingEquiv.toRingHom.toMonoidHom σ.injective _
  unfold finiteOrder at ht
  rw [← map_div₀,he] at ht
  exact ht

theorem torsion_independent {f : K[X]} (ι κ : K →+* Ω) (hf : f ≠ 0) :
    torsion ι f = torsion κ f :=
  Nat.dvd_antisymm (torsion_transport ι κ hf) (torsion_transport κ ι hf)

end FrobDef
