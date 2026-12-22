import FrobDef.Combine

/-!
The dimension lower bound is attained for endomorphisms, for classes and for any period
between the two under divisibility.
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

lemma one_power (s : G.StructureData) (hs : G.SimpleData) {E : G.Obj}
    (D : G.RestrictionData) (u : G.Seed J E) (hl : l.Prime) (h5 : 5 ≤ l)
    (hne : F.p ≠ l) (k : ℕ) :
    ∃ A : G.Obj, G.fits J A ∧ G.dim A = F.amount J l (l^(k+1)) / 2 ∧
      l^(k+1) ∣ dNS F.q (G.roots A) ∧ G.OverSeed E A (l^(k+1)) := by
  rw [BaseField.amount]
  split
  · rename_i hd
    obtain ⟨A,ha,hb,hc,_,he⟩ := discounted s hs hl h5 hne hd k
    exact ⟨A,ha,hb,hc,fun z hz => ⟨F.scale,u.contains hd.1 hd.2.1,he z hz⟩⟩
  obtain ⟨A,ha,hb,hc,he⟩ := full_price s D u hl (by omega) k
  exact ⟨A,ha,by rw [Nat.mul_div_cancel_left _ (by decide),hb],hc,he⟩

theorem attained (s : G.StructureData) (hs : G.SimpleData) {E : G.Obj}
    (D : G.RestrictionData) (b : G.ProductData) (r : G.RankData)
    (h : F.PureTarget M) (u : G.Seed J E) :
    ∃ A : G.Obj, G.fits J A ∧ G.dim A = F.dimensionCost J M ∧ M ∣ G.nsDegree A ∧
      G.OverSeed E A M := by
  have hi (l) (hl : l ∈ M.primeFactors) := one_power s hs D u (primes_of _ l hl)
    (h.2 l hl).1 (h.2 l hl).2 (depth M l)
  obtain ⟨A,hA,hd,hm,he⟩ := assemble (a := fun p => F.amount J p (part M p) / 2)
    (m := part M) (S := M.primeFactors) (E := E) (M := M) s b (fun l hl => by
      obtain ⟨A,hA,hg,hn,hv⟩ := hi l hl
      exact ⟨A,hA,hg,hn,hv.raise (part_dvd hl)⟩)
  exact ⟨A,hA,hd,by rw [r.ns]; exact whole_dvd (lt_trans (by decide) h.1) hm,he⟩

def Between (G : Geometry F) (d : G.Obj → ℕ) : Prop :=
  ∀ A, G.nsDegree A ∣ d A ∧ d A ∣ G.endDegree A

def Dimensions (G : Geometry F) (d : G.Obj → ℕ) (J : Family) (M : ℕ) :=
  {g : ℕ | 0 < g ∧ ∃ A : G.Obj, G.fits J A ∧ G.dim A = g ∧ M ∣ d A}

lemma dimension_two (h : F.PureTarget M) (J : Family) : 2 ≤ F.dimensionCost J M := by
  obtain ⟨l,hl,hd⟩ := Nat.exists_prime_and_dvd h.1.ne'
  have he := Nat.mem_primeFactors.mpr ⟨hl,hd,by have := h.1; omega⟩
  have h4 : 4 ≤ (part M l).totient := by
    rw [part,Nat.totient_prime_pow_succ hl]
    exact le_trans (by have := (h.2 l he).1; omega) (Nat.le_mul_of_pos_left _ (pow_pos hl.pos _))
  refine le_trans ?_ (single_le_sum (f := fun i => F.amount J i (part M i) / 2)
    (fun _ _ => Nat.zero_le _) he)
  simp only [BaseField.amount]
  split <;> omega

lemma dimension_pos (h : F.PureTarget M) (J : Family) : 0 < F.dimensionCost J M :=
  lt_of_lt_of_le (by decide : 0 < 2) (dimension_two h J)

theorem inverse_minimum (s : G.StructureData) (hs : G.SimpleData) (e : G.EllipticData)
    (D : G.RestrictionData) (b : G.ProductData) (r : G.RankData)
    (h : F.Target J M) {d : G.Obj → ℕ} (hd : G.Between d) :
    IsLeast (G.Dimensions d J M) (F.dimensionCost J M) := by
  obtain ⟨E,u⟩ := choose_seed s e J
  obtain ⟨A,hA,he,hm,_⟩ := attained s hs D b r h.support u
  refine ⟨⟨dimension_pos h.support J,A,hA,he,hm.trans (hd A).1⟩,?_⟩
  rintro _ ⟨_,B,hB,hg,hb⟩
  exact (lower s r h hB (hb.trans (hd B).2)).trans_eq hg

end Geometry

end FrobDef
