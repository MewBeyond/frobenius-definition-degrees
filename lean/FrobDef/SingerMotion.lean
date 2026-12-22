import FrobDef.SingerSum
import FrobDef.SquareTwo
import FrobDef.OrdinaryTwist
import FrobDef.InternalPair

/-!
Multiplication of a Singer sum by a primitive root yields a nontrivial internal ratio
under the characteristic multiplier.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
namespace Singer

variable {F : BaseField} {l q : ℕ} {K : Type} [Field K] {z c u v : K}
    {ζ x : Ω}

lemma power_letter [NeZero l] (h : IsPrimitiveRoot u l) (i : ZMod l) (b : ℕ) :
    letter u (i*(b:ZMod l)) = (letter u i)^b := by
  rw [letter,ZMod.val_mul,mod_exp h,pow_mul,ZMod.val_natCast,
    pow_right_comm,mod_exp h,pow_right_comm]
  rfl

variable [NeZero l] [CharP K F.p]

lemma multiplier (hp : l.Prime) (hn : F.p < l) (hu : IsPrimitiveRoot u l)
    (hz : IsPrimitiveRoot ζ l) {σ : Γ} (hs : σ ζ = ζ^F.p) :
    σ (liftSum l F.q u ζ) = liftSum l F.q u ζ := by
  letI : Fact l.Prime := ⟨hp⟩
  have hc : (F.p : ZMod l) ≠ 0 :=
    fun e => hn.not_ge (Nat.le_of_dvd F.hp.pos ((ZMod.natCast_eq_zero_iff _ _).mp e))
  rw [liftSum,map_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulRight₀ _ hc)
    (fun i => (word l F.q u i : Ω)*ζ^i.val))
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul,map_intCast,map_pow,hs]
  change _ = (word l F.q u (i*(F.p:ZMod l)) : Ω)*letter ζ (i*(F.p:ZMod l))
  rw [power_letter hz,word,word,power_letter hu,line_frobenius,pow_right_comm]
  rfl

lemma shifted_root (he : l = F.q^2+F.q+1) (hp : l.Prime)
    (hn : F.p < l) (hu : IsPrimitiveRoot u l) (hz : IsPrimitiveRoot ζ l) :
    ∃ x, Weil F.q x ∧ fixes x = level l ∧ BaseField.Motion l x := by
  let a := liftSum l F.q u ζ
  have hw := weil he hp hu hz
  have hx := twist_weil hw hz hp.pos
  have hf : Fixed l (a*ζ) := by
    intro τ h
    rw [mem_fixes,map_mul,show τ a = a from mem_fixes.mp (fixed (word l F.q u) hz h),mem_level.mp h _ hz.pow_eq_one]
  obtain ⟨σ,_,hs⟩ := move_generator hp.pos hz (full_top _)
    ((Nat.coprime_primes F.hp hp).mpr hn.ne)
  have hb : σ (a*ζ)/(a*ζ) = ζ^(F.p-1) := by
    have ha : a ≠ 0 := hw.nz
    have hv := hz.ne_zero hp.ne_zero
    rw [map_mul,show σ a = a from multiplier hp hn hu hz hs,hs,mul_div_mul_left _ _ ha,
      div_eq_iff hv,← pow_succ,Nat.sub_add_cancel F.hp.pos]
  have hc : ¬ l ∣ F.p-1 := fun hd => by
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt F.hp.one_lt) hd
    omega
  have hm : IsPrimitiveRoot (σ (a*ζ)/(a*ζ)) l := by
    rw [hb]; exact hz.pow_of_coprime _ (hp.coprime_iff_not_dvd.mpr hc).symm
  refine ⟨a*ζ,hx,le_antisymm ?_ hf,?_⟩
  · rw [level_eq hm hp.pos]
    intro τ ht
    rw [mem_fixes,map_div₀,fixed_commute hp.pos hf τ σ,mem_fixes.mp ht]
  have h5 : 5 ≤ l := by nlinarith [F.q_two]
  have hv : IsPrimitiveRoot ((a*ζ)/σ (a*ζ)) l := by rw [← inv_div]; exact hm.inv
  apply BaseField.motion_of_power (t := 1) hp h5 hf (mem_block.mpr ⟨σ,trivial,rfl⟩) hx.nz
  · rw [pow_one,hv.pow_eq_one]
  rw [pow_one]; exact hv.ne_one hp.one_lt

end Singer

end FrobDef
