import FrobDef.ResidueTest
import FrobDef.Boundary

/-!
Evaluate the entire squarefree cost at q equal to two.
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

theorem field_two_test (s : G.StructureData) (hs : G.SimpleData)
    (e : G.EllipticData) (hq : F.q = 2) (hl : l.Prime)
    (h5 : 5 ≤ l) (hn : F.p ≠ l) :
    F.Eligible J l ↔ l = 7 ∧ J ≠ .supersingular := by
  refine ⟨BaseField.only_seven hq hl h5 hn,?_⟩
  rintro ⟨rfl,hJ⟩
  obtain ⟨_,A,_,ha,_,hg,hd⟩ := make_seven s hs e hq
  have hf : G.fits J A := by
    cases J with
    | all => trivial
    | ordinary => exact ha
    | supersingular => exact False.elim (hJ rfl)
  have hp : F.PureTarget 7 := ⟨by decide,by
    rw [hl.primeFactors]; exact fun _ h => (mem_singleton.mp h).symm ▸ ⟨h5,hn⟩⟩
  have hv := BaseField.adjusted_lower (s.sound A) (s.invariants A) hf hp hd (s.size A)
  by_contra he
  rw [BaseField.adjustedCost,hl.primeFactors,sum_singleton,BaseField.demand,if_neg he,
    Nat.totient_prime hl] at hv
  omega

theorem field_two_cost (s : G.StructureData) (hs : G.SimpleData)
    (e : G.EllipticData) (hq : F.q = 2) (h : F.PureTarget M) (J : Family) :
    F.adjustedCost J M = ∑ l ∈ M.primeFactors, if l = 7 ∧ J ≠ .supersingular then 3 else l-1 := by
  refine sum_congr rfl fun l hl => ?_
  have hp := Nat.prime_of_mem_primeFactors hl
  have ht := h.2 l hl
  rw [BaseField.demand,field_two_test s hs e hq hp ht.1 ht.2,Nat.totient_prime hp]
  split
  · rename_i he
    rw [he.1]
  · omega

end Geometry

end FrobDef
