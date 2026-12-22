import FrobDef.Geometry

/-!
Identify the integral descent degrees with the two finite spectral periods and
specialize the comparison result.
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

lemma RankData.ends (r : G.RankData) (A : G.Obj) :
    G.endDegree A = dEnd (G.roots A) :=
  (r A).1.degree_eq (by decide)

lemma RankData.ns (r : G.RankData) (A : G.Obj) :
    G.nsDegree A = dNS F.q (G.roots A) :=
  (r A).2.degree_eq (by decide)

lemma common_eq (s : G.StructureData) (r : G.RankData) (A : G.Obj) :
    G.commonDegree A = G.nsDegree A := by
  rw [commonDegree,r.ends,r.ns,Nat.gcd_eq_right_iff_dvd]
  exact (s.sound A).divides

lemma all_definitions (s : G.StructureData) (r : G.RankData) (A : G.Obj) :
    G.nsDegree A ∣ G.endDegree A ∧ QuotientValue (G.endDegree A / G.nsDegree A) ∧
    (G.endDegree A = G.nsDegree A ∨
      ∃ x ∈ G.roots A, mate F.q x ≠ x ∧ (G.roots A).filter (Marked F.q) = {x,mate F.q x} ∧
        Exception (orderOf (angle F.q x)) ∧
        G.endDegree A = (G.nsDegree A).lcm (orderOf (angle F.q x))) := by
  rw [r.ends,r.ns]
  exact ⟨(s.sound A).divides,quotient_list (s.sound A),(discrepancy (s.sound A)).2⟩

lemma dimension_one (s : G.StructureData) (r : G.RankData) (h : G.dim A = 1) :
    G.nsDegree A = 1 := by
  rw [r.ns]
  apply ns_one F.hq
  · rw [s.size,h,mul_one]
  rw [s.determinant,h,pow_one]

lemma supersingular_equal (s : G.StructureData) (r : G.RankData)
    (ha : G.fits .supersingular A) (h : 2 ≤ G.dim A) :
    G.endDegree A = G.nsDegree A := by
  rw [r.ends,r.ns]
  exact pure_coincidence (s.sound A) (by rw [s.size]; omega)
    ((scalar_iff (s.sound A)).mp ha)

lemma lower (s : G.StructureData) (r : G.RankData) (h : F.Target J M)
    (ha : G.fits J A) (hd : M ∣ G.endDegree A) :
    F.dimensionCost J M ≤ G.dim A :=
  BaseField.dimension_lower (s.sound A) (s.invariants A) ha h
    ((r.ends A) ▸ hd) (s.size A)

end Geometry

end FrobDef
