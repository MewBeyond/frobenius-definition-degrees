import FrobDef.PlanarValue

/-!
Translation and multiplication by a unit preserve planarity. Each translation class has
a unique member of prescribed exponent sum.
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

omit [NeZero l] in
lemma image_mem_iff (e : Equiv.Perm (ZMod l)) (i : ZMod l) :
    e i ∈ S.image e ↔ i ∈ S := by
  rw [mem_image]
  simp only [e.injective.eq_iff,exists_eq_right]

lemma image_planar (hs : Planar q S) (e : Equiv.Perm (ZMod l))
    (h : ∀ k ≠ 0, ∃ j ≠ 0, ∀ i, e (i+j) = e i + k) :
    Planar q (S.image e) := by
  refine ⟨by rw [card_image_of_injective _ e.injective,hs.1],fun k hk => ?_⟩
  obtain ⟨j,hj,hv⟩ := h k hk
  refine Eq.trans (Eq.symm (card_equiv e ?_)) (hs.2 j hj)
  intro i
  simp only [mem_filter,mem_univ,true_and,image_mem_iff,← hv]

def translate (t : ZMod l) (S : Finset (ZMod l)) := S.image (fun i => i+t)

lemma translate_planar (hs : Planar q S) (t : ZMod l) : Planar q (translate t S) := by
  apply image_planar hs (Equiv.addRight t)
  intro k hk
  exact ⟨k,hk,fun i => add_right_comm i k t⟩

lemma translate_center (hs : Planar q S) (t : ZMod l) :
    center (translate t S) = center S + ((q+1 : ℕ):ZMod l) * t := by
  rw [center,translate,sum_image (add_left_injective t).injOn,sum_add_distrib,
    sum_const,hs.1,nsmul_eq_mul]
  rfl

variable [Fact l.Prime] {a : ZMod l}

lemma dilate_planar (hs : Planar q S) (ha : a ≠ 0) :
    Planar q (dilate a S) := by
  apply image_planar hs (Equiv.mulLeft₀ a ha)
  intro k hk
  refine ⟨k/a,div_ne_zero hk ha,fun i => ?_⟩
  change a*(i+k/a) = a*i+k
  rw [mul_add,mul_div_cancel₀ _ ha]

omit [NeZero l] in
lemma dilate_center (ha : a ≠ 0) : center (dilate a S) = a * center S := by
  rw [center,center,dilate,sum_image (mul_right_injective₀ ha).injOn,mul_sum]

theorem unique_translation (he : l = F.q^2+F.q+1) (hs : Planar F.q S) :
    ∃! t, center (translate t S) = 1 := by
  have ht := (independent he).2.2
  refine ⟨(1-center S)/((F.q+1:ℕ):ZMod l),?_,?_⟩
  · dsimp only; rw [translate_center hs,mul_div_cancel₀ _ ht,add_sub_cancel]
  intro t h
  rw [translate_center hs] at h
  rw [eq_div_iff ht,mul_comm]
  exact eq_sub_of_add_eq' h

end Singer

end FrobDef
