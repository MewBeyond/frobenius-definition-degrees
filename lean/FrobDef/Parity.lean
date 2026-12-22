import FrobDef.Weil

/-!
A nonreal orbit is even, whereas a real Weil orbit has size at most two.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical

variable {q : ℕ} {x y : Ω}

lemma mate_eq (hx : x ≠ 0) : mate q x = x ↔ x^2 = q := by
  rw [mate,div_eq_iff hx,sq,eq_comm]

lemma angle_one (hq : 0 < q) : angle q x = 1 ↔ x^2 = q := div_eq_one_iff_eq (cast_ne hq)

lemma real_iff_mate (h : Weil q x) (ι : Arch) :
    conjugation (ι x) = ι x ↔ mate q x = x := by
  rw [← complex_mate h]; exact ι.injective.eq_iff

lemma real_degree (h : x^2 = q) : degree x ≤ 2 := by
  have hs : block ⊤ x ⊆ {x,-x} := by
    intro y hy
    obtain ⟨σ,_,rfl⟩ := mem_block.mp hy
    rw [mem_insert,mem_singleton]
    exact eq_or_eq_neg_of_sq_eq_sq _ _ (by rw [← map_pow,h,map_natCast])
  rw [← block_size]
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (by rw [card_singleton]))

lemma conjugates_from_trace (hx : x ≠ 0) (hy : y ≠ 0)
    (e : y + mate q y = x + mate q x) : y = x ∨ y = mate q x := by
  rw [← sub_eq_zero,← sub_eq_zero (a := y) (b := mate q x),← mul_eq_zero]
  linear_combination y * e - (mate_mul q hy) + (mate_mul q hx)

lemma nonreal_even (h : Weil q x) (hn : mate q x ≠ x) : 2 ∣ degree x := by
  let t := x + mate q x
  have ht : fixes x ≤ fixes t := by
    intro σ hs
    rw [mem_fixes]; unfold t
    rw [map_add,mate_map,mem_fixes.mp hs]
  have he : block (fixes t ⊓ ⊤) x = {x,mate q x} := by
    ext y
    rw [mem_block,mem_insert,mem_singleton]
    constructor
    · rintro ⟨σ,hs,rfl⟩
      refine conjugates_from_trace h.nz ((map_ne_zero_iff σ σ.injective).mpr h.nz) ?_
      rw [← mate_map,← map_add]
      exact hs.1
    rintro (rfl|rfl)
    · exact ⟨1,(fixes _ ⊓ ⊤ : GroupQ).one_mem,rfl⟩
    obtain ⟨σ,_,hs⟩ := mem_block.mp (mate_in h)
    have hm : σ (mate q x) = x := by
      apply mul_left_cancel₀ (show mate q x ≠ 0 from hs ▸
        (map_ne_zero_iff σ σ.injective).mpr h.nz)
      have hg := congrArg σ (mate_mul q h.nz)
      rw [map_mul,hs,map_natCast,mul_comm] at hg
      rw [hg,mate_mul q h.nz]
    refine ⟨σ,⟨?_,trivial⟩,hs⟩
    change σ t = t; unfold t; rw [map_add,hm,hs,add_comm]
  have hs := width_tower ⊤ ht
  rw [width_top,width_top,← card_block,he,card_pair hn.symm] at hs
  exact ⟨_,hs.symm⟩

lemma large_even (h : Weil q x) (hd : 2 < degree x) : 2 ∣ degree x :=
  nonreal_even h (fun e => hd.not_ge (real_degree ((mate_eq h.nz).mp e)))

end FrobDef
