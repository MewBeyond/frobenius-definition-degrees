import FrobDef.Inverse

/-!
Adding suitable elliptic factors gives examples in every larger dimension.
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

lemma end_between (s : G.StructureData) (r : G.RankData) : G.Between G.endDegree :=
  fun A => ⟨(all_definitions s r A).1,dvd_refl _⟩

lemma ns_between (s : G.StructureData) (r : G.RankData) : G.Between G.nsDegree :=
  fun A => ⟨dvd_refl _,(all_definitions s r A).1⟩

lemma common_between (s : G.StructureData) (r : G.RankData) : G.Between G.commonDegree :=
  fun A => by rw [common_eq s r A]; exact ns_between s r A

variable {E : G.Obj}

lemma from_units (s : G.StructureData) (u : G.Seed J E) (b : G.ProductData)
    (g M : ℕ) : ∃ A : G.Obj, G.fits J A ∧ G.dim A = g ∧ G.OverSeed E A M := by
  induction g with
  | zero =>
    obtain ⟨A,ha,hg⟩ := vacant s b J
    have he : G.roots A = 0 := Multiset.card_eq_zero.mp (by rw [s.size,hg,mul_zero])
    exact ⟨A,ha,hg,by simp [OverSeed,he]⟩
  | succ g ih =>
    obtain ⟨A,hA,hg,h⟩ := ih
    obtain ⟨B,hB,hb,_,_,he⟩ := merge s b hA u.fits
    exact ⟨B,hB,by rw [hb,hg,u.size],h.join (fun _ hx => ⟨_,hx,rfl⟩) he⟩

lemma pad (s : G.StructureData) (u : G.Seed J E) (b : G.ProductData)
    (r : G.RankData) (h : G.fits J A) (hd : G.dim A ≤ g) (hv : G.OverSeed E A M) :
    ∃ B : G.Obj, G.fits J B ∧ G.dim B = g ∧ G.nsDegree A ∣ G.nsDegree B ∧
      G.OverSeed E B M := by
  obtain ⟨C,hC,hg,hv'⟩ := from_units s u b (g-G.dim A) M
  obtain ⟨B,hB,he,hh,_,h'⟩ := merge s b h hC
  exact ⟨B,hB,by rw [he,hg,Nat.add_sub_of_le hd],by rw [r.ns,r.ns]; exact hh,hv.join hv' h'⟩

end Geometry

end FrobDef
