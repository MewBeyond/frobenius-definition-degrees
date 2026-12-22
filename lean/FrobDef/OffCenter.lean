import FrobDef.PlanarValue
import FrobDef.SingleOrbit

/-!
At prime Singer parameters the first moment, computed in Z/l, specifies exactly which
translates give the full cyclotomic field.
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

def OffCenter (q : ℕ) (ζ : Ω) (l : ℕ) [NeZero l] (x : Ω) :=
  ∃ S : Finset (ZMod l), Planar q S ∧ center S ≠ 0 ∧
    (x = value S ζ ∨ x = -value S ζ)

lemma ratio_action (he : l = F.q^2+F.q+1) (hp : l.Prime)
    (hz : IsPrimitiveRoot ζ l) (h : Planar F.q S) :
    ∃ (σ : Γ) (t : ZMod l), σ ζ ≠ ζ ∧ (center S = 0 ↔ t = 0) ∧
      σ (value S ζ) = value S ζ * wave ζ t := by
  letI : Fact l.Prime := ⟨hp⟩
  obtain ⟨t,ht⟩ := hall he h
  have hn := away he
  obtain ⟨σ,_,hσ⟩ := move_generator hp.pos hz (full_top _)
    ((Nat.coprime_primes F.hp hp).mpr hn.ne)
  refine ⟨σ,t,?_,shift_center he h ht,value_move he ht hz hσ⟩
  rw [hσ]
  exact fun hv => F.hp.ne_one (hz.pow_inj hn hp.one_lt (hv.trans (pow_one _).symm))

lemma necessary (he : l = F.q^2+F.q+1) (hp : l.Prime)
    (hz : IsPrimitiveRoot ζ l) (hx : fixes x = level l) (hw : Weil F.q x) :
    OffCenter F.q ζ l x := by
  obtain ⟨S,hS,hs⟩ := classification he hp hz hw hx.ge
  refine ⟨S,hS,?_,hs⟩
  obtain ⟨σ,t,hσ,ht,hd⟩ := ratio_action he hp hz hS
  intro hc
  rw [ht.mp hc,wave_zero,mul_one] at hd
  apply hσ
  apply mem_fixes.mp
  rw [← level_eq hz hp.pos,← hx,mem_fixes]
  change x = value S ζ ∨ x = - value S ζ at hs
  rcases hs with rfl | rfl
  · exact hd
  rw [map_neg,hd]

lemma enough (he : l = F.q^2+F.q+1) (hp : l.Prime)
    (hz : IsPrimitiveRoot ζ l) (h : Planar F.q S) (hc : center S ≠ 0) :
    F.Test .all l (value S ζ) := by
  obtain ⟨σ,t,_,ht,hd⟩ := ratio_action he hp hz h
  have hv : t ≠ 0 := fun H => hc (ht.mpr H)
  have hw := value_weil hp hz h
  have hf : Fixed l (value S ζ) := value_fixed hz
  have hm : IsPrimitiveRoot (σ (value S ζ)/value S ζ) l := by
    rw [hd,mul_div_cancel_left₀ _ hw.nz]
    exact prim hp hz hv
  have hx : fixes (value S ζ) = level l := by
    refine le_antisymm ?_ hf
    rw [level_eq hm hp.pos]
    intro τ hg
    rw [mem_fixes,map_div₀,fixed_commute hp.pos hf τ σ,mem_fixes.mp hg]
  refine ⟨hw,hx,singer_index he hp hw hx,trivial,?_⟩
  have h5 : 5 ≤ l := by nlinarith [F.q_two]
  have hy : IsPrimitiveRoot (value S ζ / σ (value S ζ)) l := by
    rw [← inv_div]; exact hm.inv
  apply BaseField.motion_of_power (t := 1) hp h5 hf (mem_block.mpr ⟨σ,trivial,rfl⟩) hw.nz
  · rw [pow_one,hy.pow_eq_one]
  rw [pow_one]; exact hy.ne_one hp.one_lt

theorem parameter_test (he : l = F.q^2+F.q+1) (hp : l.Prime)
    (hz : IsPrimitiveRoot ζ l) :
    F.Test .all l x ↔ OffCenter F.q ζ l x := by
  refine ⟨fun h => necessary he hp hz h.2.1 h.1,?_⟩
  rintro ⟨S,h,hc,rfl|rfl⟩
  · exact enough he hp hz h hc
  exact (enough he hp hz h hc).neg

end Singer

end FrobDef
