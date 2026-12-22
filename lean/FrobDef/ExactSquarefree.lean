import FrobDef.OrientedAssembly
import FrobDef.ExactDegrees

/-!
Exact common values in all dimensions, using the finite test when the target is
squarefree, including the small primes.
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

lemma signed_goal (s : G.StructureData) (hs : G.SimpleData)
    (e : G.EllipticData) (D : G.RestrictionData) (b : G.ProductData)
    (r : G.RankData) (h : F.PureTarget M) (hf : Squarefree M)
    (hg : F.adjustedCost J M ≤ g) :
    ∃ A, G.fits J A ∧ G.dim A = g ∧
      G.endDegree A = factor F J * M ∧ G.nsDegree A = factor F J * M := by
  obtain ⟨E,u⟩ := choose_seed s e J
  obtain ⟨A,ha,he,hv,hu⟩ := signed_assembly s hs D b u (primes_of M) h.2
    (g - F.adjustedCost J M)
  have hdim := he.trans (Nat.add_sub_of_le hg)
  have hm : M ∣ G.nsDegree A := by
    rw [r.ns]
    apply whole_dvd (by have := h.1; omega)
    intro l hl
    rw [squarefree_part hf hl]
    exact hv l hl
  have ht : G.endDegree A ∣ factor F J * M := by
    rw [radical,Nat.prod_primeFactors_of_squarefree hf] at hu
    rw [r.ends]
    refine dvd_trans (end_dvd.mpr ?_) hu
    intro x hx y hy
    exact end_value (Multiset.mem_add.mpr (Or.inl hx)) (Multiset.mem_add.mpr (Or.inl hy))
  have h₂ := (adjusted_two h J).trans (hg.trans_eq hdim.symm)
  have hn := forced_value s r h ha h₂ hm
  have hi := (all_definitions s r A).1
  exact ⟨A,ha,hdim,Nat.dvd_antisymm ht (hn.trans hi),Nat.dvd_antisymm (hi.trans ht) hn⟩

theorem exact_squarefree (s : G.StructureData) (hs : G.SimpleData)
    (e : G.EllipticData) (D : G.RestrictionData) (b : G.ProductData)
    (r : G.RankData) (h : F.PureTarget M) (hf : Squarefree M) (J : Family) (g : ℕ) :
    (∃ A, G.fits J A ∧ G.dim A = g ∧
      G.endDegree A = factor F J * M ∧ G.nsDegree A = factor F J * M) ↔
      F.adjustedCost J M ≤ g := by
  refine ⟨?_,signed_goal s hs e D b r h hf⟩
  rintro ⟨A,ha,rfl,he,_⟩
  apply BaseField.adjusted_lower (s.sound A) (s.invariants A) ha h _ (s.size A)
  rw [← r.ends A,he]; exact dvd_mul_left _ _

end Geometry

end FrobDef
