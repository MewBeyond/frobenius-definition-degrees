import FrobDef.Base

/-!
A directed incidence row may lose either endpoint when we restrict the columns. All
square minors have absolute value at most one.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open Matrix
namespace Rectification

variable {V : Type} [DecidableEq V] {n : ℕ}

def arc {ι : Type} (c : ι → V) (x y : V) (i : ι) : ℤ :=
  (if c i = x then 1 else 0) - (if c i = y then 1 else 0)

lemma arc_sole {c : Fin n → V} (hc : Function.Injective c) {x y : V}
    (h : ∑ j, arc c x y j ≠ 0) :
    ∃ i, |arc c x y i| = 1 ∧ ∀ j, j ≠ i → arc c x y j = 0 := by
  by_cases hx : ∃ i, c i = x
  · obtain ⟨i,rfl⟩ := hx
    by_cases hy : ∃ j, c j = y
    · obtain ⟨j,rfl⟩ := hy
      simp [arc,hc.eq_iff,sum_sub_distrib] at h
    have hm (j) : c j ≠ y := fun e => hy ⟨_,e⟩
    exact ⟨i,by simp [arc,hm],fun j hj => by simp [arc,hm,hc.eq_iff,hj]⟩
  have hm (j) : c j ≠ x := fun e => hx ⟨_,e⟩
  by_cases hy : ∃ j, c j = y
  · obtain ⟨j,rfl⟩ := hy
    exact ⟨j,by simp [arc,hm],fun i hi => by simp [arc,hm,hc.eq_iff,hi]⟩
  have hn (j) : c j ≠ y := fun e => hy ⟨_,e⟩
  simp [arc,hm,hn] at h

lemma some_sum {M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ} (h : M.det ≠ 0) :
    ∃ i, ∑ j, M i j ≠ 0 := by
  by_contra! e
  have he : M.mulVec (fun _ => 1) = 0 := by
    ext i
    simp [mulVec,dotProduct,e]
  exact one_ne_zero (congrFun (eq_zero_of_mulVec_eq_zero h he) 0)

lemma unimodular {c : Fin n → V} (hc : Function.Injective c)
    (M : Matrix (Fin n) (Fin n) ℤ) (hr : ∀ i, ∃ x y, M i = arc c x y) :
    |M.det| ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : M.det = 0
    · simp [h]
    obtain ⟨i,hi⟩ := some_sum h
    obtain ⟨x,y,he⟩ := hr i
    obtain ⟨j,hj,hj'⟩ := arc_sole hc (by rwa [he] at hi : ∑ k, arc c x y k ≠ 0)
    rw [det_succ_row M i,sum_eq_single_of_mem j (mem_univ _) (fun k _ hk => by
      rw [he,hj' k hk,mul_zero,zero_mul]),abs_mul,abs_mul,abs_pow,abs_neg,abs_one,
      one_pow,one_mul,he,hj,one_mul]
    apply ih (hc.comp Fin.succAbove_right_injective)
    intro k
    obtain ⟨u,v,hh⟩ := hr (i.succAbove k)
    exact ⟨u,v,funext fun l => congrFun hh (j.succAbove l)⟩

end Rectification

end FrobDef
