import FrobDef.Extraction

/-!
Finite supports of nonzero roots and their orders over a chosen embedding of a number
field.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open Polynomial
open scoped Classical
universe u

variable {K : Type u} [Field K] {ι : K →+* Ω} {f g : K[X]} {x : Ω}

def zeros (ι : K →+* Ω) (f : K[X]) : Finset Ω := (f.map ι).roots.toFinset

def torsion (ι : K →+* Ω) (f : K[X]) := period (zeros ι f)

lemma mem_zeros (hf : f ≠ 0) : x ∈ zeros ι f ↔ f.eval₂ ι x = 0 := by
  rw [zeros,Multiset.mem_toFinset,mem_roots (Polynomial.map_ne_zero hf),
    Polynomial.IsRoot.def,eval_map]

lemma zeros_size (ι : K →+* Ω) (f : K[X]) : (zeros ι f).card ≤ f.natDegree := by
  rw [← natDegree_map (p := f) ι]
  exact (Multiset.toFinset_card_le _).trans (card_roots' _)

lemma zeros_live (ι : K →+* Ω) (hf : 0 < f.natDegree) : (zeros ι f).Nonempty := by
  have hd : (f.map ι).degree ≠ 0 := by
    intro h
    have := natDegree_eq_of_degree_eq_some (p := f.map ι) (n := 0) h
    rw [natDegree_map] at this; omega
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root _ hd
  exact ⟨x, Multiset.mem_toFinset.mpr ((mem_roots (Polynomial.map_ne_zero
    (ne_zero_of_natDegree_gt hf))).mpr hx)⟩

lemma ne_of_eval (h : f.eval 0 ≠ 0) : f ≠ 0 := fun he => h (by rw [he,eval_zero])

lemma clean_iff (hf : f ≠ 0) : Clean (zeros ι f) ↔ f.eval 0 ≠ 0 := by
  have e : (0 : Ω) ∈ zeros ι f ↔ f.eval 0 = 0 := by
    rw [mem_zeros hf,← ι.map_zero,eval₂_at_apply,ι.injective.eq_iff]
  exact ⟨fun h he => h 0 (e.mpr he) rfl,fun h _ hx he => h (e.mp (he ▸ hx))⟩

lemma clean_poly (ι : K →+* Ω) (h : f.eval 0 ≠ 0) : Clean (zeros ι f) :=
  (clean_iff (ne_of_eval h)).mpr h

lemma zeros_mul (ι : K →+* Ω) (hf : f ≠ 0) (hg : g ≠ 0) :
    zeros ι (f*g) = zeros ι f ∪ zeros ι g := by
  ext x
  rw [mem_zeros (mul_ne_zero hf hg),mem_union,mem_zeros hf,mem_zeros hg,
    eval₂_mul,mul_eq_zero]

lemma zeros_stable {G : GroupQ} (h : ∀ σ ∈ G, ∀ a, σ (ι a) = ι a) (hf : f ≠ 0) :
    Stable G (zeros ι f) := by
  intro x hx y hy
  obtain ⟨σ,hσ,rfl⟩ := mem_block.mp hy
  rw [mem_zeros hf] at hx ⊢
  have he : σ.toRingEquiv.toRingHom.comp ι = ι := RingHom.ext (h σ hσ)
  have hh := congrArg σ.toRingEquiv.toRingHom hx
  rw [eval₂_eq_eval_map, ← eval₂_hom,eval₂_eq_eval_map,Polynomial.map_map,he,eval_map,map_zero] at hh
  exact hh

end FrobDef
