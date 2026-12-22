import FrobDef.OrientedSum
import FrobDef.TestReduction

/-!
An auxiliary copy of the elliptic seed is kept in the period calculation. It does not
contribute to the dimension.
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

lemma factor_one (hp : l.Prime) (h5 : 5 ≤ l) (hn : F.p ≠ l) (he : F.Eligible J l) :
    factor F J = 1 := by
  rw [factor,if_neg]
  rintro ⟨rfl,ho⟩
  exact Nat.not_even_iff_odd.mpr ho ((BaseField.test_iff hp h5 hn (Or.inr rfl)).mp he).1

lemma oriented_choice (s : G.StructureData) (hs : G.SimpleData)
    {V : Multiset Ω} (ha : Sound F.q V) (hd : dEnd V ∣ m)
    (hl : l.Prime) (h5 : 5 ≤ l) (hn : F.p ≠ l)
    (ht : F.Eligible J l) (ho : Odd (m*l)) :
    ∃ B : G.Obj, G.fits J B ∧ G.dim B = l.totient / 2 ∧
      l ∣ dNS F.q (G.roots B) ∧ dEnd (G.roots B + V) ∣ m*l := by
  obtain ⟨x,hx⟩ := ht
  obtain ⟨z,hz,h⟩ := orient_test ha hd hx ho
  obtain ⟨B,h₁,h₂,h₃,hB⟩ := realize_test s hs hl h5 hz
  refine ⟨B,h₁,h₂,h₃,?_⟩
  rw [hB]
  exact oriented_block ha hd hl h5 hn hz h

lemma preserve (s : G.StructureData) (hs : G.SimpleData)
    (D : G.RestrictionData) (u : G.Seed J E)
    {V : Multiset Ω} (ha : Sound F.q V) (hsu : G.roots E ≤ V)
    (hd : dEnd V ∣ factor F J * m) (ho : Odd m)
    (hl : l.Prime) (h5 : 5 ≤ l) (hn : F.p ≠ l) :
    ∃ B : G.Obj, G.fits J B ∧ G.dim B = F.demand J l / 2 ∧
      l ∣ dNS F.q (G.roots B) ∧ dEnd (G.roots B + V) ∣ factor F J * m * l := by
  rw [BaseField.demand]
  split
  · rename_i he
    refine oriented_choice s hs ha hd hl h5 hn he ?_
    rw [factor_one hl h5 hn he,one_mul]
    exact ho.mul (hl.odd_of_ne_two (by omega))
  obtain ⟨B,hb,hg,hv,hh⟩ := full_price s D u hl (by omega) 0
  simp only [Nat.zero_add,pow_one] at hg hv hh
  refine ⟨B,hb,by rw [Nat.mul_div_cancel_left _ (by decide),hg],hv,over_existing hd hl.pos ?_⟩
  intro x hx
  obtain ⟨y,hy,hy'⟩ := hh x hx
  exact ⟨_,Multiset.mem_of_le hsu hy,hy'⟩

end Geometry

end FrobDef
