import FrobDef.SharpGap
import FrobDef.Rectify
import FrobDef.Rigidity

/-!
If all nonzero correlations vanish, a support with a unique directed difference must be
a singleton.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {l q : ℕ} [Fact l.Prime] {a : ZMod l → ℤ} {x ζ : Ω}

lemma corr_vanish (h : Flat a q) (he : squares a = q)
    {k : ZMod l} (hk : k ≠ 0) : corr a k = 0 := by
  have hb := h k
  rw [gap_id h,he,sub_self,if_neg hk,mul_zero,zero_add] at hb
  exact (mul_eq_zero.mp hb).resolve_left (by exact_mod_cast (Fact.out : l.Prime).ne_zero)

lemma rigid_support (h : Flat a q) (he : squares a = q) (ht : 2^(q-1) < l) :
    (occupied a).card ≤ 1 := by
  by_contra! hn
  have hs : (occupied a).card ≤ q := by exact_mod_cast (support_squares _).trans_eq he
  obtain ⟨i,hi,j,hj,hne,hu⟩ := Rectification.unique_difference hn
    (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_right hs 1)) ht)
  have hv := corr_vanish h he (sub_ne_zero.mpr hne)
  have hm (k : ZMod l) (_ : k ∈ (univ : Finset (ZMod l))) (hk : k ≠ i) :
      a (k+(j-i)) * a k = 0 := by
    by_contra hh
    exact hk (hu k ((mem_occ _).mpr (right_ne_zero_of_mul hh))
      _ ((mem_occ _).mpr (left_ne_zero_of_mul hh)) (by abel)).1
  rw [corr,sum_eq_single_of_mem i (mem_univ _) hm,add_sub_cancel] at hv
  exact mul_ne_zero ((mem_occ _).mp hj) ((mem_occ _).mp hi) hv

theorem sharp_autocorrelation (hz : IsPrimitiveRoot ζ l) (hw : Weil q x)
    (ha : Expansion ζ a x) (he : squares a = q) (ht : 2^(q-1) < l) :
    ∃ i : ZMod l, x = (a i : Ω) * ζ^i.val ∧ (a i)^2 = (q:ℤ) := by
  have hn : (occupied a).Nonempty := by
    by_contra e
    exact hw.nz (ha.trans (sum_eq_zero fun j _ => by
      have h : a j = 0 := Classical.byContradiction fun h => e ⟨j,(mem_occ j).mpr h⟩
      rw [h,Int.cast_zero,zero_mul]))
  obtain ⟨i,hi⟩ := hn
  have hs := rigid_support (expansion_flat hz hw ha) he ht
  have eq : ∀ j, j ≠ i → a j = 0 := fun j hji => Classical.byContradiction fun hj =>
    hji (card_le_one.mp hs _ ((mem_occ _).mpr hj) _ hi)
  refine ⟨i,ha.trans (sum_eq_single_of_mem i (mem_univ _) ?_),?_⟩
  · intro j _ e; rw [eq j e,Int.cast_zero,zero_mul]
  rw [squares,sum_eq_single_of_mem i (mem_univ _)] at he
  · exact he
  intro j _ e; rw [eq j e]; norm_num

end FrobDef
