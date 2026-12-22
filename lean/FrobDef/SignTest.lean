import FrobDef.OrbitPeriod

/-!
Negation preserves the test and every local index condition, so either orientation of
the new block is available.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
variable {l q m n : ℕ} {x y z : Ω} {A B C : Multiset Ω} {F : BaseField} {J : Family}

lemma neg_in (h : y ∈ block ⊤ x) : -y ∈ block ⊤ (-x) := by
  obtain ⟨σ,_,rfl⟩ := mem_block.mp h
  exact mem_block.mpr ⟨σ,trivial,map_neg σ _⟩

lemma neg_out (h : y ∈ block ⊤ (-x)) : -y ∈ block ⊤ x := by
  simpa only [neg_neg] using neg_in h

lemma neg_fixes (x : Ω) : fixes (-x) = fixes x := by
  ext σ
  rw [mem_fixes,mem_fixes,map_neg,neg_inj]

lemma BaseField.val_neg (F : BaseField) (x : Ω) : F.val (-x) = F.val x := by
  by_cases hx : x = 0
  · rw [hx,neg_zero]
  have h := F.val_pow (neg_ne_zero.mpr hx) 2
  rw [neg_sq,F.val_pow hx] at h
  exact mul_left_cancel₀ (by norm_num : (2 : ℕ) ≠ (0:ℚ)) h.symm

lemma BaseField.IndexOK.neg (hi : F.IndexOK x m) : F.IndexOK (-x) m := by
  constructor
  · intro y hy he
    refine hi.1 _ (neg_out hy) ?_
    rw [mate,div_neg,← show mate F.q y = (F.q : Ω) / y from rfl,he]
  intro y hy
  have hv := hi.2 _ (neg_out hy)
  rwa [F.val_neg,width,neg_fixes] at hv

lemma BaseField.Test.neg (ht : F.Test J l x) : F.Test J l (-x) := by
  obtain ⟨hw,he,hi,hJ,y,hy,hu,hv⟩ := ht
  have h2 (k) (z : Ω) : (-z)^(2*k) = z^(2*k) := by rw [pow_mul,neg_sq,← pow_mul]
  refine ⟨⟨neg_ne_zero.mpr hw.nz,hw.integral.neg,fun ι => ?_⟩,(neg_fixes x).trans he,
    hi.neg,?_,(-y),neg_in hy,by rw [h2,h2,hu],by rwa [neg_sq,neg_sq]⟩
  · rw [map_neg,map_neg,neg_mul_neg,hw.absolute]
  cases J with
  | all => trivial
  | ordinary =>
    intro z hz
    have h := (show F.Ordinary _ from hJ) _ (neg_out (show z ∈ block ⊤ (-x) from hz))
    rwa [F.val_neg] at h
  | supersingular =>
    obtain ⟨m,hm,h⟩ := hJ
    exact ⟨m,hm,fun z hz => (h2 m z).symm.trans (h _ (neg_out (show z ∈ block ⊤ (-x) from hz)))⟩

end FrobDef
