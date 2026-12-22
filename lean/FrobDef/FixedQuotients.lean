import FrobDef.FieldTraces
import FrobDef.NecessaryQuotients
import FrobDef.OrdinaryPeriods

/-!
Exact mixed periods in a stable dimension range and the full quotient set in each dimension.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace Geometry

variable {F : BaseField} {G : Geometry F} {d g n : ℕ}

theorem mixed_periods (s : G.StructureData) (b : G.ProductData) (r : G.RankData)
    (e : G.EllipticData) (D : G.RestrictionData)
    (h : F.TracePeriod n) (hd : 0 < d) (hg : d < g) :
    ∃ C, G.dim C = g ∧ G.nsDegree C = d ∧ G.endDegree C = d.lcm n := by
  obtain ⟨A,hA,he,hm⟩ := elliptic_marked s e h
  have hn := dimension_one s r hA
  obtain ⟨B,hB,hb,hv,hu⟩ := ordinary_periods s b r e D hd (show d ≤ g-1 by omega)
  have hs : Separated F.q (G.roots A) (G.roots B) :=
    ⟨hm,fun _ hx => none_marked (s.sound B) hb hx⟩
  obtain ⟨C,hc⟩ := b.2 A B
  have hdim := s.size C
  rw [hc,Multiset.card_add,s.size,s.size,hA,hB] at hdim
  have hw := s.sound C
  rw [hc] at hw
  rw [r.ns] at hn hv
  rw [r.ends] at hu
  refine ⟨C,by omega,?_,?_⟩
  · rw [r.ns,hc,hs.classes hw,hn,hv,Nat.lcm_one_left]
  rw [r.ends,hc,hs.ends hw,he,hu,Nat.lcm_comm]

def HasQuotient (G : Geometry F) (g n : ℕ) : Prop :=
  ∃ A, G.dim A = g ∧ G.endDegree A / G.nsDegree A = n

lemma Example.quotient (h : G.Example n g) : G.HasQuotient g n := by
  obtain ⟨A,ha,hv,hu⟩ := h
  exact ⟨A,ha,by rw [hu,hv,Nat.div_one]⟩

theorem fixed_table (s : G.StructureData) (b : G.ProductData) (r : G.RankData)
    (e : G.EllipticData) (D : G.RestrictionData) (hg : 0 < g) :
    G.HasQuotient g n ↔ F.QuotientTable g n := by
  constructor
  · rintro ⟨A,rfl,rfl⟩
    rw [r.ends,r.ns]
    exact BaseField.quotient_necessary (s.sound A) (s.invariants A) (s.size A)
      (s.determinant A)
  rintro (rfl|h|⟨rfl,ho,hp,hg'⟩)
  · exact (example_one s b r e hg).quotient
  · obtain ⟨A,hA,he,hm⟩ := elliptic_marked s e h
    obtain ⟨B,hB,hb⟩ := ordinary_seed s e
    exact (example_lift s b r hb hB hA he (fun z hz => Or.inl (hm z hz)) hg).quotient
  have h : F.TracePeriod 6 := Or.inr (Or.inr (Or.inr ⟨rfl,ho,hp⟩))
  obtain ⟨C,hC,hv,hu⟩ := mixed_periods (g := g) s b r e D h (show 0 < 2 by decide) (by omega)
  exact ⟨C,hC,by rw [hu,hv]; decide⟩

end Geometry

end FrobDef
