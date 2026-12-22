import FrobDef.PreserveOld

/-!
Adjoin the blocks in sequence while preserving a common bound on the periods, including
comparisons with the auxiliary elliptic curve.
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

variable {E : G.Obj} {S : Finset ℕ}

lemma odd_radical (hp : Primes S) (hb : ∀ l ∈ S, 5 ≤ l) : Odd (radical S) := by
  induction S using Finset.induction_on with
  | empty => simp [radical]
  | @insert l S hl ih =>
    have ho := ih (hp.sub (subset_insert _ _)) (fun _ h => hb _ (mem_insert_of_mem h))
    have h5 := hb l (mem_insert_self _ _)
    rw [radical,prod_insert hl]
    exact ((hp l (mem_insert_self _ _)).odd_of_ne_two (by omega)).mul ho

lemma signed_assembly (s : G.StructureData) (hs : G.SimpleData)
    (D : G.RestrictionData) (b : G.ProductData) (u : G.Seed J E)
    (hp : Primes S) (hb : ∀ l ∈ S, 5 ≤ l ∧ F.p ≠ l) (t : ℕ) :
    ∃ A : G.Obj, G.fits J A ∧ G.dim A = (∑ l ∈ S, F.demand J l / 2) + t ∧
      (∀ l ∈ S, l ∣ dNS F.q (G.roots A)) ∧
      dEnd (G.roots A + G.roots E) ∣ factor F J * radical S := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨A,hA,hg,hv⟩ := from_units s u b t 1
    refine ⟨A,hA,by simpa,by simp,?_⟩
    rw [radical,prod_empty]
    exact over_existing u.period (by decide) hv
  | @insert l S hl ih =>
    have hp' := hp.sub (subset_insert l S)
    have hb' p (h : p ∈ S) := hb p (mem_insert_of_mem h)
    obtain ⟨A,hA,hg,hv,he⟩ := ih hp' hb'
    obtain ⟨V,hh⟩ := b.2 A E
    have ha : Sound F.q (G.roots A + G.roots E) := by rw [← hh]; exact s.sound V
    obtain ⟨h5,hn⟩ := hb l (mem_insert_self _ _)
    obtain ⟨B,hB,hg',hv',he'⟩ := preserve s hs D u ha le_add_self he
      (odd_radical hp' fun p h => (hb' p h).1) (hp l (mem_insert_self _ _)) h5 hn
    obtain ⟨C,hC,hc,h₁,h₂,hh'⟩ := merge s b hB hA
    refine ⟨C,hC,by rw [hc,hg,hg',sum_insert hl,add_assoc],?_,?_⟩
    · intro p h
      rcases mem_insert.mp h with rfl|h'
      · exact hv'.trans h₁
      exact (hv p h').trans h₂
    rw [hh',add_assoc,radical,prod_insert hl,mul_comm l,← mul_assoc]
    exact he'

end Geometry

end FrobDef
