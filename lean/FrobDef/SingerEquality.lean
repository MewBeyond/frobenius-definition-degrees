import FrobDef.SingerIndex
import FrobDef.ExactSquarefree

/-!
The Singer construction realizes half price at the quadratic boundary, proving sharpness
in the unrestricted family.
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

theorem boundary_test (he : l = F.q^2+F.q+1) (hp : l.Prime) :
    F.Eligible .all l ∧ (F.f = 1 → F.Eligible .ordinary l) ∧
    ¬ F.Eligible .supersingular l := by
  have hn := away he
  have h5 : 5 ≤ l := by nlinarith [F.q_two]
  letI : Fact l.Prime := ⟨hp⟩
  obtain ⟨ζ,hz⟩ := primitive hp.pos
  obtain ⟨x,hw,hx,hm⟩ := shifted_root he hp (away he) (reduce_primitive hp hn.ne hz) hz
  have hi := singer_index he hp hw hx
  exact ⟨⟨x,hw,hx,hi,trivial,hm⟩,fun hf =>
    ⟨x,hw,hx,hi,prime_base_ordinary hp hn.ne hw hx.ge hf,hm⟩,fun h =>
    Nat.not_even_iff_odd.mpr (odd_exp he hp)
      ((BaseField.test_iff hp h5 hn.ne (Or.inr rfl)).mp h).1⟩

theorem boundary_cost (he : l = F.q^2+F.q+1) (hp : l.Prime) :
    Odd F.f ∧ F.threshold = l ∧ F.adjustedCost .all l = (l-1)/2 ∧
    (F.f = 1 → F.adjustedCost .ordinary l = (l-1)/2) ∧
    F.adjustedCost .supersingular l = l-1 := by
  obtain ⟨hA,hO,hS⟩ := boundary_test he hp
  have ho := odd_exp he hp
  refine ⟨ho,by rw [BaseField.threshold,if_neg (Nat.not_even_iff_odd.mpr ho),he],?_,?_,?_⟩
  · rw [BaseField.adjustedCost,hp.primeFactors,sum_singleton,BaseField.demand,
      if_pos hA,Nat.totient_prime hp]
  · intro hf
    rw [BaseField.adjustedCost,hp.primeFactors,sum_singleton,BaseField.demand,
      if_pos (hO hf),Nat.totient_prime hp]
  rw [BaseField.adjustedCost,hp.primeFactors,sum_singleton,BaseField.demand,
    if_neg hS,Nat.totient_prime hp,Nat.mul_div_cancel_left _ (by decide)]

theorem exact_boundary {G : Geometry F} (s : G.StructureData) (hs : G.SimpleData)
    (e : G.EllipticData) (D : G.RestrictionData) (b : G.ProductData) (r : G.RankData)
    (he : l = F.q^2+F.q+1) (hp : l.Prime) {J : Family}
    (hJ : J = .all ∨ J = .ordinary ∧ F.f = 1) (g : ℕ) :
    (∃ A, G.fits J A ∧ G.dim A = g ∧ G.endDegree A = l ∧ G.nsDegree A = l) ↔
      (l-1)/2 ≤ g := by
  have h : F.PureTarget l := by
    refine ⟨hp.one_lt,?_⟩
    rw [hp.primeFactors]
    intro k hk
    rw [mem_singleton.mp hk]
    exact ⟨by nlinarith [F.q_two],(away he).ne⟩
  have hv := Geometry.exact_squarefree s hs e D b r h hp.squarefree J g
  obtain ⟨_,_,hall,hord,_⟩ := boundary_cost he hp
  rcases hJ with rfl|⟨rfl,hf⟩
  · simpa [Geometry.factor,hall] using hv
  simpa [Geometry.factor,hord hf] using hv

end Singer

end FrobDef
