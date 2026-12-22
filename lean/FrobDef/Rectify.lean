import FrobDef.EqualDifferences

/-!
Rectification for small subsets of a prime cyclic group. This gives the prime case of
the unique-difference estimate of Leung and Schmidt by an integral lift.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Rectification

variable {p : ℕ} [Fact p.Prime] {V : Type} [Fintype V]

theorem rectify {f : V → ZMod p} (hf : Function.Injective f)
    (h : 2^(Fintype.card V-1) < p) :
    ∃ v : V → ℤ, Function.Injective v ∧ ∀ i j k l : V,
      f i - f j = f k - f l ↔ v i - v j = v k - v l := by
  classical
  obtain ⟨n,r,c,hm⟩ := choose_minor (system f)
  have hn := system_unit hm h
  obtain ⟨v,hv,he⟩ := hm.lift _ system_residues
  simp only [Int.cast_natCast,ZMod.natCast_zmod_val] at he
  refine ⟨v,?_,fun i j k l => ⟨fun e => ?_,fun e => ?_⟩⟩
  · intro i j e
    apply hf
    apply mul_left_cancel₀ hn
    rw [← he,← he,e]
  · have ht := hv (⟨(i,j,k,l),e⟩ : Relation f)
    rw [system_apply] at ht
    dsimp only at ht
    omega
  apply mul_left_cancel₀ hn
  rw [mul_sub,mul_sub,← he,← he,← he,← he,← Int.cast_sub,← Int.cast_sub,e]

theorem unique_difference {S : Finset (ZMod p)} (hn : 1 < S.card)
    (h : 2^(S.card-1) < p) :
    ∃ i ∈ S, ∃ j ∈ S, j ≠ i ∧
      ∀ k ∈ S, ∀ t ∈ S, t-k = j-i → k = i ∧ t = j := by
  have hs : 1 < Fintype.card S := by rwa [Fintype.card_coe]
  letI : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp hs
  obtain ⟨v,hv,he⟩ := rectify (f := fun x : S => x.val) Subtype.val_injective
    (by rwa [Fintype.card_coe])
  obtain ⟨i,_,hi⟩ := univ.exists_min_image v univ_nonempty
  obtain ⟨j,_,hj⟩ := univ.exists_max_image v univ_nonempty
  have hlo (x : S) := hi x (mem_univ _)
  have hhi (x : S) := hj x (mem_univ _)
  refine ⟨i,i.property,j,j.property,?_,fun k hk t ht hd => ?_⟩
  · intro e
    have eq : j = i := Subtype.ext e
    obtain ⟨x,hx⟩ := exists_ne i
    exact hx (hv (le_antisymm ((hhi x).trans_eq (congrArg v eq)) (hlo x)))
  have hd' := (he ⟨t,ht⟩ ⟨k,hk⟩ j i).mp hd
  have hk' := hlo ⟨k,hk⟩
  have ht' := hhi ⟨t,ht⟩
  have ek : (⟨k,hk⟩ : S) = i := hv (by omega)
  have et : (⟨t,ht⟩ : S) = j := hv (by omega)
  exact ⟨congrArg Subtype.val ek,congrArg Subtype.val et⟩

end Rectification

end FrobDef
