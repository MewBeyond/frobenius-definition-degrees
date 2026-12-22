import FrobDef.ForcedParity
import FrobDef.Padding

/-!
Sharp simultaneous values at the threshold and in every larger dimension. For a
nonsquare field the pure family has an unavoidable factor two.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical

namespace Geometry

variable {F : BaseField} {G : Geometry F} {A B : G.Obj} {J : Family}
    {l m n k M g : ℕ} {x y ζ : Ω}

lemma odd_support (h : F.PureTarget M) : Nat.Coprime 2 M := by
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  intro he
  have hs := (h.2 2 (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,he,by have := h.1; omega⟩)).1
  omega

lemma pure_even (s : G.StructureData) (r : G.RankData) (h : G.fits .supersingular A)
    (hf : Odd F.f) (ha : 2 ≤ G.dim A) : 2 ∣ G.nsDegree A := by
  rw [← supersingular_equal s r h ha,r.ends]
  obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp
    (show 0 < (G.roots A).card by rw [s.size]; omega)
  exact marked_even (s.sound A) hx (((scalar_iff (s.sound A)).mp h) _ hx) hf

lemma forced_value (s : G.StructureData) (r : G.RankData) (h : F.PureTarget M)
    (ha : G.fits J A) (hg : 2 ≤ G.dim A) (hd : M ∣ G.nsDegree A) :
    factor F J * M ∣ G.nsDegree A := by
  rw [factor]
  split
  · rename_i e
    obtain ⟨rfl,hf⟩ := e
    exact (odd_support h).mul_dvd_of_dvd_of_dvd (pure_even s r ha hf hg) hd
  rwa [one_mul]

theorem exact_pair (s : G.StructureData) (hs : G.SimpleData) (e : G.EllipticData)
    (D : G.RestrictionData) (b : G.ProductData) (r : G.RankData)
    (h : F.Target J M) (g : ℕ) :
    (∃ A : G.Obj, G.fits J A ∧ G.dim A = g ∧
      G.endDegree A = factor F J * M ∧ G.nsDegree A = factor F J * M) ↔
      F.dimensionCost J M ≤ g := by
  constructor
  · rintro ⟨A,ha,rfl,he,_⟩
    exact lower s r h ha (by rw [he]; exact dvd_mul_left _ _)
  intro hg
  obtain ⟨E,u⟩ := choose_seed s e J
  obtain ⟨A,ha,he,hm,hv⟩ := attained s hs D b r h.support u
  obtain ⟨B,hB,hg',hd,hw⟩ := pad s u b r ha (he.le.trans hg) hv
  have h2 : 2 ≤ G.dim B := (dimension_two h.support J).trans (hg.trans_eq hg'.symm)
  have hn := forced_value s r h.support hB h2 (hm.trans hd)
  have ht : G.endDegree B ∣ factor F J * M := by
    rw [r.ends]
    exact hw.bound u.period
  have hi := (all_definitions s r B).1
  exact ⟨B,hB,hg',Nat.dvd_antisymm ht (hn.trans hi),Nat.dvd_antisymm (hi.trans ht) hn⟩

theorem forced_both (s : G.StructureData) (r : G.RankData) (h : F.PureTarget M)
    (ha : G.fits .supersingular A) (hf : Odd F.f) (hd : M ∣ G.endDegree A) :
    2*M ∣ G.endDegree A ∧ 2*M ∣ G.nsDegree A := by
  have h2 := (dimension_two h .supersingular).trans (lower s r (Or.inr ⟨rfl,h⟩) ha hd)
  have he := supersingular_equal s r ha h2
  rw [he] at hd ⊢
  have hv := (odd_support h).mul_dvd_of_dvd_of_dvd (pure_even s r ha hf h2) hd
  exact ⟨hv,hv⟩

end Geometry

end FrobDef
