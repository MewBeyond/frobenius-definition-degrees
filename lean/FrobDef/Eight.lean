import FrobDef.SquareTwo
import FrobDef.LocalAllocation
import FrobDef.Parity

/-!
The order-eight test can force the split alternative. The two orbits are those of 1+i
and a square root of two.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

lemma half_mandatory {x y : Ω} (hx : degree x = 2) (hy : degree y = 2)
    (hn : block ⊤ x ≠ block ⊤ y) :
    splitCase ⊤ 2 2 2 x y ∧ ¬ earn ⊤ 2 2 2 x ∧ ¬ earn ⊤ 2 2 2 y := by
  have he : level 2 = ⊤ := Subgroup.index_eq_one.mp
    ((level_index (by decide : 0 < 2)).trans (by decide))
  have hw (z : Ω) : width (slice ⊤ 2) z = degree z := by rw [slice,he,inf_idem,width_top]
  rw [splitCase,earn,earn,hw,hw,hx,hy]
  exact ⟨⟨rfl,le_rfl,hn,by decide,by decide⟩,by norm_num,by norm_num⟩

theorem order_eight {ζ : Ω} (hz : IsPrimitiveRoot ζ 8) :
    let x := 1+ζ^2
    let y := realPartTwice ζ
    x/y = ζ ∧ degree x = 2 ∧ degree y = 2 ∧
      Disjoint (block ⊤ x) (block ⊤ y) ∧
      splitCase ⊤ 2 2 2 x y ∧ ¬ earn ⊤ 2 2 2 x ∧ ¬ earn ⊤ 2 2 2 y := by
  let x := 1+ζ^2
  let y := realPartTwice ζ
  have h₄ : IsPrimitiveRoot (ζ^2) 4 := hz.pow (by decide) rfl
  have he : fixes x = level 4 := by
    rw [level_eq h₄ (by decide)]
    ext σ
    simp only [mem_fixes,x,map_add,map_one,add_right_inj]
  have hx : degree x = 2 := by rw [degree,he,level_index (by decide)]; decide
  have hf : Fixed 4 x := he.ge
  have h := real_square hz
  have hn := four_excludes h
  have hy : degree y = 2 := by
    have hl : 1 < degree y := by
      have hu := degree_pos y
      by_contra e
      have ht : fixes y = ⊤ := Subgroup.index_eq_one.mp (show degree y = 1 by omega)
      exact hn (by change level 4 ≤ fixes y; rw [ht]; exact le_top)
    exact le_antisymm (real_degree (q := 2) (by simpa [y] using h)) hl
  have hd : Disjoint (block ⊤ x) (block ⊤ y) := by
    refine Finset.disjoint_left.mpr fun a ha hb => hn ?_
    have hv : y ∈ block ⊤ a := by rw [block_eq hb]; exact mem_self _ _
    exact (hf.transport ha).transport hv
  have hne : block ⊤ x ≠ block ⊤ y := fun e => hn
    (hf.transport (by rw [e]; exact mem_self _ _))
  refine ⟨?_,hx,hy,hd,half_mandatory hx hy hne⟩
  have hy0 : realPartTwice ζ ≠ 0 := by intro h0; rw [h0] at h; norm_num at h
  rw [div_eq_iff hy0,realPartTwice,mul_add,mul_inv_cancel₀ (hz.ne_zero (by decide)),sq,add_comm]

end FrobDef
