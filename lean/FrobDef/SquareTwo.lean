import FrobDef.Roots

/-!
The exceptional square root in the dyadic tower.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {ζ y : Ω} {σ τ : Γ}

def realPartTwice (ζ : Ω) := ζ + ζ⁻¹

lemma real_square (h : IsPrimitiveRoot ζ 8) : realPartTwice ζ ^ 2 = 2 := by
  have he : ζ^4 = -1 := IsPrimitiveRoot.eq_neg_one_of_two_right
    (h.pow (by decide) (show 8 = 4*2 from rfl))
  have hn := h.ne_zero (by decide)
  unfold realPartTwice
  field_simp
  linear_combination he

lemma real_fixed (h : IsPrimitiveRoot ζ 8) : Fixed 8 (realPartTwice ζ) := by
  intro σ hs
  rw [mem_fixes,realPartTwice,map_add,map_inv₀,mem_level.mp hs _ h.pow_eq_one]

lemma root_two_action (h : IsPrimitiveRoot ζ 8) (hy : y^2 = 2)
    (he : τ (realPartTwice ζ) = realPartTwice ζ) : τ y = y := by
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (hy.trans (real_square h).symm) with rfl | rfl
  · exact he
  rw [map_neg,he]

lemma dyadic_actors (hy : y^2 = 2) :
    ∃ σ τ : Γ, σ ∈ level 4 ∧ σ y = -y ∧ τ y = y ∧
      ∀ z : Ω, z^4 = 1 → τ z = z⁻¹ := by
  obtain ⟨z,hz⟩ := primitive (by decide : 0 < 8)
  obtain ⟨σ,_,hs⟩ := move_generator (by decide) hz (full_top _) (by decide : Nat.Coprime 5 8)
  obtain ⟨τ,ht⟩ := inverse_conj (by decide) hz
  have hs' : σ z = -z := by
    have he : z^4 = -1 := IsPrimitiveRoot.eq_neg_one_of_two_right
      (hz.pow (by decide) (show 8 = 4*2 from rfl))
    rw [hs,show 5 = 4+1 by rfl,pow_succ,he,neg_one_mul]
  have h4 : IsPrimitiveRoot (z^2) 4 := hz.pow (by decide) rfl
  refine ⟨σ,τ,?_,?_,root_two_action hz hy ?_,?_⟩
  · rw [level_eq h4 (by decide),mem_fixes,map_pow,hs',neg_sq]
  · have e : σ (realPartTwice z) = -(realPartTwice z) := by
      rw [realPartTwice,map_add,map_inv₀,hs',inv_neg,neg_add]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ (hy.trans (real_square hz).symm) with rfl|rfl
    · exact e
    rw [map_neg,e]
  · rw [realPartTwice,map_add,map_inv₀,ht,inv_inv,add_comm]
  · intro w hw
    obtain ⟨i,_,rfl⟩ := h4.eq_pow_of_pow_eq_one hw
    rw [map_pow,map_pow,ht,inv_pow,inv_pow]

lemma contains_sqrt_two (hy : y^2 = 2) : Fixed 8 y := by
  obtain ⟨z,hz⟩ := primitive (by decide : 0 < 8)
  exact fun _ h => root_two_action hz hy (real_fixed hz h)

lemma four_excludes (hy : y^2 = 2) : ¬ Fixed 4 y := by
  obtain ⟨σ,_,hs,he,_⟩ := dyadic_actors hy
  intro h
  rw [mem_fixes.mp (h hs)] at he
  have : y = 0 := by linear_combination he / 2
  rw [this] at hy
  norm_num at hy

lemma fixed_commute {m : ℕ} (hm : 0 < m) (h : Fixed m y) (σ τ : Γ) :
    σ (τ y) = τ (σ y) := by
  have hc := h.transport (mem_block.mpr ⟨τ*σ,trivial,rfl⟩)
  exact (cross_apply σ τ y).symm.trans (mem_fixes.mp (hc (cross_level hm σ τ)))

theorem no_quartic {m : ℕ} (hm : 0 < m) (hy : y^4 = 2) : ¬ Fixed m y := by
  have hn : y ≠ 0 := by intro h; rw [h] at hy; norm_num at hy
  obtain ⟨σ,τ,_,hs,ht,hr⟩ := dyadic_actors
    (show (y^2)^2 = 2 by rw [← pow_mul]; exact hy)
  have hs' : step y σ ^ 2 = -1 := by
    rw [step,div_pow,← map_pow,hs,neg_div,div_self (pow_ne_zero _ hn)]
  have ht' : τ y = y ∨ τ y = -y := eq_or_eq_neg_of_sq_eq_sq _ _
    (by rw [← map_pow,ht])
  intro h
  have he : τ (step y σ) = step y σ := by
    rw [step,map_div₀,← fixed_commute hm h σ τ]
    rcases ht' with e|e
    · rw [e]
    rw [e,map_neg,neg_div_neg_eq]
  have he' := hr (step y σ) (by rw [show 4 = 2*2 from rfl,pow_mul,hs']; norm_num)
  rw [he] at he'
  have hc : step y σ^2 = 1 := by
    rw [sq]; nth_rw 1 [he']; rw [inv_mul_cancel₀ (step_ne hn _)]
  rw [hc] at hs'
  norm_num at hs'

end FrobDef
