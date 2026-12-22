import FrobDef.Extremes
import FrobDef.Marks

/-!
The one-entry alternative and its consequence for Weil numbers.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {p q : ℕ} {x ζ : Ω}

section
variable [Fact p.Prime] {a : ZMod p → ℤ}

lemma Flat.unique (h : Flat a q) (hs : 6^(occupied a).card < p) :
    (occupied a).card ≤ 1 := by
  obtain ⟨c,v,hc⟩ := compress hs
  obtain ⟨b,hb,he⟩ := hc.hole
  rcases (occupied a).eq_empty_or_nonempty with h0|h0
  · simp [h0]
  obtain ⟨i,hi,hmin⟩ := (occupied a).exists_min_image v h0
  obtain ⟨j,hj,hmax⟩ := (occupied a).exists_max_image v h0
  have e : j = i := by
    by_contra hne
    have hb' := h b
    have hd := h (j-i)
    rw [if_neg hb,he,mul_zero] at hb'
    rw [if_neg (sub_ne_zero.mpr hne),← hb'] at hd
    exact (hc.extreme i j hi hj hmin hmax) ((mul_eq_zero.mp hd).resolve_left
      (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  apply card_le_one.mpr
  intro y hy z hz
  apply hc.injective
  exact le_antisymm ((hmax y hy).trans (e.symm ▸ hmin z hz))
    ((hmax z hz).trans (e.symm ▸ hmin y hy))

lemma off_zero (h : Flat a q) (hs : 6^(occupied a).card < p) :
    corr a 0 = q := by
  obtain ⟨c,v,hc⟩ := compress hs
  obtain ⟨b,hb,he⟩ := hc.hole
  have hb' := h b
  rw [if_neg hb,he,mul_zero,add_zero] at hb'
  have hz := h 0
  rw [if_pos rfl,← hb',zero_add] at hz
  exact mul_left_cancel₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero) hz

theorem short_autocorrelation (hz : IsPrimitiveRoot ζ p) (hw : Weil q x)
    (ha : Expansion ζ a x) (hs : 6^(occupied a).card < p) :
    ∃ i : ZMod p, x = (a i : Ω) * ζ^i.val ∧ (a i)^2 = (q : ℤ) := by
  have he : (occupied a).Nonempty := by
    by_contra e
    exact hw.nz (ha.trans (sum_eq_zero fun j _ => by
      have hz : a j = 0 := Classical.byContradiction fun h => e ⟨j,(mem_occ j).mpr h⟩
      rw [hz,Int.cast_zero,zero_mul]))
  obtain ⟨i,hi⟩ := he
  have h := expansion_flat hz hw ha
  have eq : ∀ j, j ≠ i → a j = 0 := fun j hji => Classical.byContradiction fun hj =>
    hji (card_le_one.mp (h.unique hs) _ ((mem_occ _).mpr hj) _ hi)
  refine ⟨i,ha.trans (sum_eq_single_of_mem i (mem_univ _) ?_),?_⟩
  · intro j _ e; rw [eq j e,Int.cast_zero,zero_mul]
  have hc := off_zero h hs
  rw [zero_shift,sum_eq_single_of_mem i (mem_univ _)] at hc
  · exact hc
  intro j _ e; rw [eq j e]; norm_num

end

theorem rigid (hp : p.Prime) (hz : IsPrimitiveRoot ζ p) (hw : Weil q x)
    (hf : Fixed p x) (hl : 6^(2*q) < p) :
    ∃ b : ℤ, ∃ j : ℕ, x = (b : Ω) * ζ^j ∧ b^2 = (q : ℤ) := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,ha⟩ := as_sum hp hz hf hw.integral
  obtain ⟨t,ht⟩ := gap_support (expansion_flat hz hw ha)
  obtain ⟨i,he⟩ := short_autocorrelation hz hw (remove_common hp hz ha t)
    (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) ht) hl)
  exact ⟨a i-t,i.val,he⟩

end FrobDef
