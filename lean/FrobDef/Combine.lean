import FrobDef.Inherited

/-!
Assemble the primary classes over a common reference. The empty product starts the
induction.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical

lemma ns_increases {q : ℕ} {S T : Multiset Ω} (h : S ≤ T) : dNS q S ∣ dNS q T :=
  ns_dvd.mpr fun x hx _ hy => ns_value (Multiset.mem_of_le h hx)
    (Multiset.mem_of_le (Multiset.erase_le_erase x h) hy)

namespace Geometry

variable {F : BaseField} {G : Geometry F} {A B : G.Obj} {J : Family}
    {n : ℕ} {S : Finset ℕ}

lemma match_union (s : G.StructureData) (ha : G.fits J A) (hb : G.fits J B)
    {C : G.Obj} (he : G.roots C = G.roots A + G.roots B) : G.fits J C := by
  cases J with
  | all => trivial
  | ordinary =>
    change F.Ordinary (G.roots C)
    rw [he]
    intro x hx
    exact (Multiset.mem_add.mp hx).elim
      ((show F.Ordinary (G.roots A) from ha) x) ((show F.Ordinary (G.roots B) from hb) x)
  | supersingular =>
    apply (scalar_iff (s.sound C)).mpr
    rw [he]; intro x hx
    exact (Multiset.mem_add.mp hx).elim (((scalar_iff (s.sound A)).mp ha) x)
      (((scalar_iff (s.sound B)).mp hb) x)

lemma merge (s : G.StructureData) (b : G.ProductData) (ha : G.fits J A) (hb : G.fits J B) :
    ∃ C : G.Obj, G.fits J C ∧ G.dim C = G.dim A + G.dim B ∧
      dNS F.q (G.roots A) ∣ dNS F.q (G.roots C) ∧ dNS F.q (G.roots B) ∣ dNS F.q (G.roots C) ∧
      G.roots C = G.roots A + G.roots B := by
  obtain ⟨C,h⟩ := b.2 A B
  refine ⟨C,match_union s ha hb h,?_,ns_increases (by rw [h]; exact le_self_add),
    ns_increases (by rw [h]; exact le_add_self),h⟩
  have he := s.size C
  rw [h,Multiset.card_add,s.size,s.size] at he; omega

lemma vacant (s : G.StructureData) (b : G.ProductData) (J : Family) :
    ∃ A : G.Obj, G.fits J A ∧ G.dim A = 0 := by
  obtain ⟨A,h⟩ := b.1
  have he : G.roots A = 0 := Multiset.card_eq_zero.mp (by rw [s.size,h,mul_zero])
  refine ⟨A,?_,h⟩
  cases J with
  | all => trivial
  | ordinary => change F.Ordinary _; simp [he,BaseField.Ordinary]
  | supersingular => exact (scalar_iff (s.sound A)).mpr (by simp [he])

lemma assemble (s : G.StructureData) (b : G.ProductData) {E : G.Obj} {M : ℕ}
    {a m : ℕ → ℕ}
    (h : ∀ p ∈ S, ∃ A : G.Obj, G.fits J A ∧ G.dim A = a p ∧
      m p ∣ dNS F.q (G.roots A) ∧ G.OverSeed E A M) :
    ∃ A : G.Obj, G.fits J A ∧ G.dim A = ∑ p ∈ S, a p ∧
      (∀ p ∈ S, m p ∣ dNS F.q (G.roots A)) ∧ G.OverSeed E A M := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨A,hA,e⟩ := vacant s b J
    have he : G.roots A = 0 := Multiset.card_eq_zero.mp (by rw [s.size,e,mul_zero])
    exact ⟨A,hA,by simpa,by simp,by simp [OverSeed,he]⟩
  | @insert p S hp ih =>
    obtain ⟨A,hA,h₁,h₂,hA'⟩ := h p (mem_insert_self _ _)
    obtain ⟨B,hB,h₃,h₄,hB'⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    obtain ⟨C,hC,e,h₅,h₆,he⟩ := merge s b hA hB
    refine ⟨C,hC,by rw [e,h₁,h₃,sum_insert hp],fun l hl => ?_,hA'.join hB' he⟩
    rcases mem_insert.mp hl with rfl|h'
    · exact h₂.trans h₅
    exact (h₄ l h').trans h₆

end Geometry

end FrobDef
