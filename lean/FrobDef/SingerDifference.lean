import FrobDef.SingerIndices
import FrobDef.Correlation

/-!
Recover the size and correlations of the Singer support by counting the ordered pairs.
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

def word (l q : ℕ) (u : K) (j : ZMod l) : ℤ := if Line q (letter u j) then 1 else 0

lemma corr_zero (q l : ℕ) [NeZero l] (u : K) :
    corr (word l q u) 0 = ∑ j, word l q u j := by
  rw [corr]
  refine sum_congr rfl fun i _ => ?_
  rw [add_zero,word]
  split <;> simp

lemma corr_total [NeZero l] (a : ZMod l → ℤ) : ∑ h, corr a h = (∑ j, a j)^2 := by
  apply Int.cast_injective (α := Ω)
  simpa [transform] using corr_origin (ζ := 1) a

variable [NeZero l] [CharP K F.p]

lemma corr_nonzero (he : l = F.q^2+F.q+1) (hp : l.Prime) (hu : IsPrimitiveRoot u l)
    {i : ZMod l} (hi : i ≠ 0) : corr (word l F.q u) i = 1 := by
  obtain ⟨j,⟨ha,hb⟩,hc⟩ := unique_pair he hp hu hi
  rw [corr,sum_eq_single j]
  · simp [word,ha,hb]
  · intro k _ hk
    by_cases h₁ : Line F.q (letter u k)
    · have h₂ : ¬ Line F.q (letter u (k+i)) := fun e => hk (hc k ⟨h₁,e⟩)
      simp [word,h₂]
    simp [word,h₁]
  simp

lemma weight (he : l = F.q^2+F.q+1) (hp : l.Prime) (hu : IsPrimitiveRoot u l) :
    ∑ j, word l F.q u j = (F.q:ℤ)+1 := by
  let a := word l F.q u
  let r : ℤ := ∑ j, a j
  have hv (h : ZMod l) : corr a h = 1 + if h = 0 then r-1 else 0 := by
    by_cases hn : h = 0
    · subst h
      rw [if_pos rfl,show corr a 0 = r from corr_zero _ _ _]; ring
    rw [if_neg hn,add_zero]
    exact corr_nonzero he hp hu hn
  have h₁ : (l : ℤ) + (r-1) = r^2 := by
    have ht := corr_total a
    simp_rw [hv,sum_add_distrib] at ht
    simpa [ZMod.card] using ht
  have hr : 0 ≤ r := sum_nonneg fun j _ => by unfold a word; split <;> simp
  have h₂ : (l : ℤ) = F.q^2+(F.q:ℤ)+1 := by exact_mod_cast he
  change r = _
  nlinarith [show (0:ℤ) < F.q by exact_mod_cast F.hq]

lemma correlations (he : l = F.q^2+F.q+1) (hp : l.Prime) (hu : IsPrimitiveRoot u l)
    (i : ZMod l) : corr (word l F.q u) i = 1 + if i = 0 then (F.q:ℤ) else 0 := by
  by_cases hi : i = 0
  · subst i; rw [corr_zero,weight he hp hu,if_pos rfl,add_comm]
  rw [if_neg hi,add_zero,corr_nonzero he hp hu hi]

end Singer

end FrobDef
