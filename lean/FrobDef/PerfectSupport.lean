import FrobDef.BoundaryEquality

/-!
At the quadratic boundary the equality patterns are signed incidence vectors of cyclic
planar difference sets.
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

variable [NeZero l] {a : ZMod l → ℤ}

def Planar (q : ℕ) (S : Finset (ZMod l)) : Prop :=
  S.card = q+1 ∧ ∀ h ≠ 0, #{i : ZMod l | i ∈ S ∧ i+h ∈ S} = 1

def SignedPlanar (q : ℕ) (ζ : Ω) (l : ℕ) [NeZero l] (x : Ω) :=
  ∃ S : Finset (ZMod l), Planar q S ∧
    (x = ∑ i ∈ S, ζ^i.val ∨ x = -∑ i ∈ S, ζ^i.val)

lemma support (ha : Expansion ζ a x) (ht : ∑ i, a i = (q:ℤ)+1)
    (hs : squares a = (q:ℤ)+1) (hc : ∀ j ≠ 0, corr a j = 1) :
    ∃ S : Finset (ZMod l), Planar q S ∧ x = ∑ i ∈ S, ζ^i.val := by
  let S := univ.filter (fun i => a i = 1)
  have hb (i) : a i = if i ∈ S then 1 else 0 := by
    rcases bit_test (ht.trans hs.symm) i with h|h <;> simp [S,h]
  refine ⟨S,⟨?_,?_⟩,?_⟩
  · have hv : ∑ i, a i = (S.card : ℤ) := by
      rw [sum_congr rfl (fun i _ => hb i),sum_boole]
      simp
    exact_mod_cast hv.symm.trans ht
  · intro j hj
    have hv : corr a j = (#{i : ZMod l | i ∈ S ∧ i+j ∈ S} : ℤ) := by
      rw [corr,← sum_boole]
      refine sum_congr rfl fun i _ => ?_
      rw [hb i,hb (i+j)]
      split_ifs <;> simp_all only [mul_zero,mul_one] <;> tauto
    exact_mod_cast hv.symm.trans (hc j hj)
  rw [ha,← univ_inter S,← sum_ite_mem]
  refine sum_congr rfl fun i _ => ?_
  rw [hb]
  split <;> simp

theorem classification (he : l = F.q^2+F.q+1) (hp : l.Prime)
    (hz : IsPrimitiveRoot ζ l) (hw : Weil F.q x) (hf : Fixed l x) :
    SignedPlanar F.q ζ l x := by
  letI : Fact l.Prime := ⟨hp⟩
  obtain ⟨a,ha⟩ := as_sum hp hz hf hw.integral
  obtain ⟨b,hb⟩ := strict_row (expansion_flat hz hw ha) F.hq
  have hx := remove_common hp hz ha b
  have hd := expansion_flat hz hw hx
  obtain ⟨hs,ht⟩ := edge_energy he hp hd hb
  have hc (j) (hj : j ≠ 0) := edge_corr he hp hd hb hj
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with h|h
  · obtain ⟨S,hS,hu⟩ := support hx h hs hc
    exact ⟨_,hS,Or.inl hu⟩
  let c := fun i => -(a i-b)
  have ha' : Expansion ζ c (-x) := by
    simp only [Expansion,c,Int.cast_neg,neg_mul,sum_neg_distrib]
    exact congrArg Neg.neg hx
  have ht' : ∑ i, c i = (F.q:ℤ)+1 := by simp only [c,sum_neg_distrib,h,neg_neg]
  have hs' : squares c = (F.q:ℤ)+1 := by simpa only [squares,c,neg_sq] using hs
  have hc' (j) (hj : j ≠ 0) : corr c j = 1 := by simpa only [corr,c,neg_mul_neg] using hc j hj
  obtain ⟨S,hS,hu⟩ := support ha' ht' hs' hc'
  exact ⟨_,hS,Or.inr (neg_eq_iff_eq_neg.mp hu)⟩

end Singer

end FrobDef
