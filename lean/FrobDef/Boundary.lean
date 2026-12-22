import FrobDef.SevenClass
import FrobDef.GeometricPrices

/-!
The explicit small-prime correction at seven, with exact degrees in the ordinary family.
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

lemma ordinary_equal (s : G.StructureData) (r : G.RankData) (hA : G.fits .ordinary A) :
    G.endDegree A = G.nsDegree A := by
  rw [r.ends,r.ns]
  have hh := s.sound A
  apply Nat.dvd_antisymm _ hh.divides
  exact hh.diagonal.mpr ⟨dvd_refl _,fun _ hx =>
    finite_dvd.mpr fun hy => False.elim (none_marked hh hA hx hy)⟩

lemma cost_seven : cost 7 = 6 := by
  have h : Nat.Prime 7 := by decide
  have e : part 7 7 = 7 := by rw [part,depth,h.factorization_self]; rfl
  simp [cost,priced,h.primeFactors,sum_filter,e,Nat.totient_prime h]

theorem seven_boundary (s : G.StructureData) (hs : G.SimpleData) (e : G.EllipticData)
    (b : G.ProductData) (r : G.RankData) (hq : F.q = 2) (g : ℕ) :
    (∃ A, G.fits .ordinary A ∧ G.dim A = g ∧ G.endDegree A = 7 ∧ G.nsDegree A = 7) ↔
      3 ≤ g := by
  constructor
  · rintro ⟨A,_,rfl,ha,_⟩
    have ht := broad_cost s r (dvd_of_eq ha.symm)
    rw [cost_seven] at ht
    omega
  intro hg
  obtain ⟨E,A,u,ha,hv,hg',hd⟩ := make_seven s hs e hq
  obtain ⟨B,hB,hg'',hn,hw⟩ := pad s u b r ha (hg'.trans hg) hv
  have he : G.endDegree B = 7 := by
    apply Nat.dvd_antisymm
    · rw [r.ends]
      simpa [factor] using hw.bound u.period
    rw [ordinary_equal s r hB]
    rw [← r.ends A,ordinary_equal s r ha] at hd
    exact hd.trans hn
  exact ⟨B,hB,hg'',he,(ordinary_equal s r hB).symm.trans he⟩

lemma seven_lower (s : G.StructureData) (r : G.RankData) (hd : 7 ∣ G.endDegree A) :
    3 ≤ G.dim A := by
  have he := broad_cost s r hd
  rw [cost_seven] at he
  omega

end Geometry

end FrobDef
