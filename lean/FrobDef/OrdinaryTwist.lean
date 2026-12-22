import FrobDef.BoundaryOrbit

/-!
The trace-one conjugates over the field of two elements remain ordinary after
multiplication by a root of unity.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical

namespace Geometry

variable {F : BaseField} {G : Geometry F} {A B : G.Obj} {J : Family}
    {l m n k M g : ℕ} {x y ζ : Ω}

lemma ordinary_conjugate (s : G.StructureData) (hx : x ∈ G.roots A)
    (hz : IsPrimitiveRoot ζ n) (hn : 0 < n) (hy : y ∈ block ⊤ (x*ζ)) :
    ∃ z ∈ G.roots A, y^n = z^n ∧ F.val y = F.val z := by
  obtain ⟨σ,_,rfl⟩ := mem_block.mp hy
  have he : σ x ∈ G.roots A := (s.sound A).closed hx (mem_block.mpr ⟨σ,trivial,rfl⟩)
  have hh : σ (x*ζ)^n = (σ x)^n := by
    rw [← map_pow,mul_pow,hz.pow_eq_one,mul_one,map_pow]
  have ht := congrArg F.val hh
  have hv := (twist_weil ((s.sound A).weil _ hx) hz hn).nz
  rw [F.val_pow ((map_ne_zero_iff σ σ.injective).mpr hv),
    F.val_pow ((s.sound A).nz he)] at ht
  exact ⟨_,he,hh,mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') ht⟩

lemma ordinary_index (s : G.StructureData) (ho : G.fits .ordinary A) (hx : x ∈ G.roots A)
    (hz : IsPrimitiveRoot ζ n) (hn : 0 < n) : F.IndexOK (x*ζ) 1 := by
  have hh (y) (hy : y ∈ block ⊤ (x*ζ)) : F.val y = 0 ∨ F.val y = F.f := by
    obtain ⟨z,hz',_,hv⟩ := ordinary_conjugate s hx hz hn hy
    rw [hv]
    exact (show F.Ordinary (G.roots A) from ho) _ hz'
  constructor
  · intro y hy he
    have hv := twist_weil ((s.sound A).weil _ hx) hz hn
    have h0 : y ≠ 0 := clean_block _ hv.nz _ hy
    have ht := F.add h0 h0
    rw [← sq,(mate_eq h0).mp he,F.val_q] at ht
    exfalso
    apply F.exponent
    rcases hh _ hy with hi|hi <;> linarith
  intro y hy
  rcases hh _ hy with he|he
  · exact ⟨0,by rw [he]; simp⟩
  exact ⟨width F.place.D y,by rw [he,Int.cast_natCast]; ring⟩

end Geometry

end FrobDef
