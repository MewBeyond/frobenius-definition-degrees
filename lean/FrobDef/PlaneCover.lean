import FrobDef.PlaneFrobenius

/-!
A positive coefficient in excess of one forces an entire translate into the dilated
support.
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

open AddMonoidAlgebra

lemma cover (h : Planar q S) (T : Finset (ZMod l)) (j : ZMod l) :
    ∑ i ∈ S, hits T S (-i+j) = T.card + if j ∈ T then q else 0 := by
  have he : area ℕ S * (reverseArea ℕ S * area ℕ T) =
      T.card • area ℕ univ + single 0 q * area ℕ T := by
    rw [← mul_assoc,mul_comm (area ℕ S),plane_identity ℕ h,add_mul,
      mul_comm _ (area ℕ T),area_mul_all,Nat.cast_id]
  have hv := congrArg (fun a : AddMonoidAlgebra ℕ (ZMod l) => a j) he
  change (area ℕ S * (reverseArea ℕ S * area ℕ T)) j =
    T.card • (area ℕ univ j) + (single (0 : ZMod l) q * area ℕ T) j at hv
  conv_lhs at hv => rw [area,sum_mul,at_sum]
  simp_rw [single_mul_apply,one_mul,at_product,Nat.cast_id,at_all,smul_eq_mul,
    mul_one,neg_zero,zero_add,at_area,mul_ite,mul_one,mul_zero] at hv
  exact hv

lemma all_positive [Fact l.Prime] (hn : F.p < l) (h : Planar F.q S) (j : ZMod l) :
    0 < hits (dilate F.p S) S j := by
  letI : Fact F.p.Prime := ⟨F.hp⟩
  by_contra! e
  have he := plane_mod hn h j
  rw [Nat.eq_zero_of_le_zero e,Nat.cast_zero] at he
  exact zero_ne_one he

lemma exists_dense (h : T.card = S.card) (hp : 0 < q) (hs : Planar q S) :
    ∃ t, 1 < hits T S t := by
  obtain ⟨j,hj⟩ := card_pos.mp (by have := hs.1; omega : 0 < T.card)
  by_contra! he
  have hv := sum_le_sum (s := S) (fun i _ => he (-i+j))
  rw [cover hs,if_pos hj,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at hv
  omega

lemma dense_cover (h : T.card = S.card) (hs : Planar q S)
    (hh : ∀ a, 0 < hits T S a) {t : ZMod l} (ht : 1 < hits T S t) :
    ∀ i ∈ S, i+t ∈ T := by
  intro i hi
  by_contra e
  have hv := sum_lt_sum (s := S) (f := fun _ => 1) (g := fun j => hits T S (-j+(i+t)))
    (fun j _ => hh _) ⟨i,hi,by dsimp only; rw [neg_add_cancel_left]; exact ht⟩
  rw [cover hs,if_neg e,add_zero,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,h] at hv
  exact lt_irrefl _ hv

end Singer

end FrobDef
