import FrobDef.Spectrum

/-!
Relate the multiset of endomorphism ratios to the distinct-label products. Only the
squares of single occurrences may be missing.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
variable {A B : Multiset Ω} {x y z : Ω} {q n : ℕ}

lemma end_dvd : dEnd A ∣ n ↔ ∀ x ∈ A, ∀ y ∈ A, finiteOrder (x/y) ∣ n := by
  rw [dEnd,span_dvd]
  constructor
  · exact fun h x hx y hy => h _ (in_end.mpr ⟨x,hx,y,hy,rfl⟩)
  · intro h z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := in_end.mp hz
    exact h x hx y hy

lemma end_period (A : Multiset Ω) : dEnd A = period A.toFinset := by
  have e (n) : dEnd A ∣ n ↔ period A.toFinset ∣ n := by
    simp only [period_dvd,end_dvd,Multiset.mem_toFinset]
  exact Nat.dvd_antisymm ((e _).mpr (dvd_refl _)) ((e _).mp (dvd_refl _))

lemma ns_dvd : dNS q A ∣ n ↔ ∀ x ∈ A, ∀ y ∈ A.erase x, finiteOrder (pairValue q x y) ∣ n := by
  rw [dNS,span_dvd]
  constructor
  · exact fun h x hx y hy => h _ (in_ns.mpr ⟨x,hx,y,hy,rfl⟩)
  · intro h z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := in_ns.mp hz
    exact h x hx y hy

lemma ns_value (hx : x ∈ A) (hy : y ∈ A.erase x) :
    finiteOrder (pairValue q x y) ∣ dNS q A := ns_dvd.mp (dvd_refl _) x hx y hy

lemma end_value (hx : x ∈ A) (hy : y ∈ A) :
    finiteOrder (x/y) ∣ dEnd A := end_dvd.mp (dvd_refl _) x hx y hy

lemma Sound.end_pair (h : Sound q A) :
    dEnd A ∣ n ↔ ∀ x ∈ A, ∀ y ∈ A, finiteOrder (pairValue q x y) ∣ n := by
  rw [end_dvd]
  refine ⟨fun e x hx y hy => ?_,fun e x hx y hy => ?_⟩
  · have ha := pair_mate (h.nz (h.reciprocal hy)) h.positive x
    rw [mate_mate h.positive] at ha
    rw [ha]; exact e _ hx _ (h.reciprocal hy)
  have ha := e _ hx _ (h.reciprocal hy)
  rwa [pair_mate (h.nz hy) h.positive] at ha

theorem Sound.divides (h : Sound q A) : dNS q A ∣ dEnd A :=
  ns_dvd.mpr fun x hx y hy =>
    h.end_pair.mp (dvd_refl _) x hx y (Multiset.mem_of_mem_erase hy)

lemma Sound.diagonal (h : Sound q A) :
    dEnd A ∣ n ↔ dNS q A ∣ n ∧ ∀ x ∈ A, finiteOrder (angle q x) ∣ n := by
  refine ⟨fun hn => ⟨h.divides.trans hn,fun x hx => ?_⟩,fun ⟨hd,he⟩ => ?_⟩
  · rw [← pair_self]
    exact h.end_pair.mp hn x hx x hx
  apply h.end_pair.mpr
  intro x hx y hy
  by_cases hxy : y = x
  · subst y; rw [pair_self]; exact he _ hx
  exact (ns_value hx ((Multiset.mem_erase_of_ne hxy).mpr hy)).trans hd

lemma Sound.all_angles (h : Sound q A) (hx : x ∈ A) :
    finiteOrder (angle q x) ∣ dEnd A := (h.diagonal.mp (dvd_refl _)).2 _ hx

end FrobDef
