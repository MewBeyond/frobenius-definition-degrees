import FrobDef.LocalChoice
import FrobDef.Padding

/-!
The exact squarefree minimum at all supported primes, with the small-prime test allowed
independently at each prime.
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

lemma choice_sum (s : G.StructureData) (hs : G.SimpleData) (e : G.EllipticData)
    (D : G.RestrictionData) (b : G.ProductData) (J : Family)
    {S : Finset ℕ} (hp : Primes S) (h5 : ∀ l ∈ S, 5 ≤ l) :
    ∃ A : G.Obj, G.fits J A ∧ G.dim A = ∑ l ∈ S, F.demand J l / 2 ∧
      ∀ l ∈ S, l ∣ dNS F.q (G.roots A) := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨A,hA,he⟩ := vacant s b J
    exact ⟨_,hA,by simpa,by simp⟩
  | @insert l S hl ih =>
    have hb := mem_insert_self l S
    obtain ⟨A,hA,h₁,h₂⟩ := single_choice s hs e D J (hp _ hb) (h5 _ hb)
    obtain ⟨B,hB,h₃,h₄⟩ := ih (hp.sub (subset_insert _ _))
      (fun _ he => h5 _ (mem_insert_of_mem he))
    obtain ⟨C,hC,he,h₅,h₆,_⟩ := merge s b hA hB
    refine ⟨C,hC,by rw [he,h₁,h₃,sum_insert hl],fun p hp => ?_⟩
    rcases mem_insert.mp hp with rfl|h
    · exact h₂.trans h₅
    exact (h₄ p h).trans h₆

lemma adjusted_two (h : F.PureTarget M) (J : Family) : 2 ≤ F.adjustedCost J M := by
  obtain ⟨l,hl,hd⟩ := Nat.exists_prime_and_dvd h.1.ne'
  have he := Nat.mem_primeFactors.mpr ⟨hl,hd,by have := h.1; omega⟩
  have h5 := (h.2 _ he).1
  refine le_trans ?_ (single_le_sum (f := fun i => F.demand J i / 2)
    (fun _ _ => Nat.zero_le _) he)
  simp only [BaseField.demand,Nat.totient_prime hl]
  split <;> omega

lemma adjusted_upper (s : G.StructureData) (hs : G.SimpleData) (e : G.EllipticData)
    (D : G.RestrictionData) (b : G.ProductData) (r : G.RankData) (J : Family)
    (h : F.PureTarget M) (hf : Squarefree M) :
    ∃ A : G.Obj, G.fits J A ∧ G.dim A = F.adjustedCost J M ∧ M ∣ G.nsDegree A := by
  obtain ⟨A,ha,hg,hd⟩ := choice_sum s hs e D b J (primes_of M) fun l hl => (h.2 l hl).1
  refine ⟨A,ha,hg,?_⟩
  rw [r.ns]
  apply whole_dvd (by have := h.1; omega)
  intro l hl
  rw [squarefree_part hf hl]
  exact hd l hl

theorem all_squarefree (s : G.StructureData) (hs : G.SimpleData) (e : G.EllipticData)
    (D : G.RestrictionData) (b : G.ProductData) (r : G.RankData)
    (J : Family) (h : F.PureTarget M) (hf : Squarefree M)
    {d : G.Obj → ℕ} (hd : G.Between d) :
    IsLeast (G.Dimensions d J M) (F.adjustedCost J M) := by
  obtain ⟨A,hA,he,hm⟩ := adjusted_upper s hs e D b r J h hf
  refine ⟨⟨lt_of_lt_of_le (by decide : 0 < 2) (adjusted_two h J),A,hA,he,hm.trans (hd A).1⟩,?_⟩
  rintro _ ⟨_,B,hB,hg,hb⟩
  have hx := hb.trans (hd B).2
  rw [r.ends] at hx
  exact (BaseField.adjusted_lower (s.sound B) (s.invariants B) hB h hx (s.size B)).trans_eq hg

end Geometry

end FrobDef
