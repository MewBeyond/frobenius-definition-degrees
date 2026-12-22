import FrobDef.Examples
import FrobDef.Polynomials

/-!
A rational polynomial realizes any nonempty finite stable support. Apply this to both
the divisibility and the exact-order inverse problems.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open Polynomial
open scoped Classical

abbrev iq := algebraMap ℚ Ω

def rational (S : Finset Ω) : ℚ[X] := ∏ x ∈ reps ⊤ S, minpoly ℚ x

variable {S : Finset Ω} {M : ℕ}

lemma rational_ne (S : Finset Ω) : rational S ≠ 0 :=
  prod_ne_zero_iff.mpr fun x _ => minpoly.ne_zero (intQ x)

lemma rational_size (h : Stable ⊤ S) : (rational S).natDegree = S.card := by
  rw [rational,natDegree_prod _ _ (fun x _ => minpoly.ne_zero (intQ x)),← split_card h]
  exact sum_congr rfl (fun x _ => by rw [width_top,deg_eq])

lemma root_orbit (x y : Ω) : y ∈ block ⊤ x ↔ (minpoly ℚ x).eval₂ iq y = 0 := by
  rw [mem_block,← aeval_def,← Polynomial.mem_rootSet_of_ne (minpoly.ne_zero (intQ x)),
    ← orbit_full,MulAction.mem_orbit_iff]
  exact ⟨fun ⟨σ,_,h⟩ => ⟨σ,h⟩,fun ⟨σ,h⟩ => ⟨σ,trivial,h⟩⟩

lemma roots_rational (h : Stable ⊤ S) : zeros iq (rational S) = S := by
  ext y
  rw [mem_zeros (rational_ne _),rational,eval₂_finset_prod,prod_eq_zero_iff]
  conv_rhs => rw [← rep_cover h,mem_biUnion]
  simp only [root_orbit]

lemma stable_over_Q {f : ℚ[X]} (h : f ≠ 0) : Stable ⊤ (zeros iq f) :=
  zeros_stable (fun σ _ a => σ.commutes a) h

structure ValidPoly {K : Type*} [Field K] (f : K[X]) : Prop where
  positive : 0 < f.natDegree
  constant : f.eval 0 ≠ 0

theorem rational_lower (hm : 0 < M) {f : ℚ[X]} (hf : ValidPoly f)
    (hd : M ∣ torsion iq f) : minimumDegree M ≤ f.natDegree :=
  (inverse_bound hm (stable_over_Q (ne_of_eval hf.constant))
    (clean_poly iq hf.constant) (zeros_live iq hf.positive) hd).trans (zeros_size _ _)

theorem rational_attainment (hm : 0 < M) :
    ∃ f : ℚ[X], ValidPoly f ∧ torsion iq f = M ∧ f.natDegree = minimumDegree M := by
  obtain ⟨S,hs,hc,he,ht,ha⟩ := exact_set hm
  refine ⟨rational S,⟨by rw [rational_size hs]; exact card_pos.mpr he,
    (clean_iff (ι := iq) (rational_ne S)).mp ?_⟩,?_,(rational_size hs).trans ha⟩
  · rwa [roots_rational hs]
  rw [torsion,roots_rational hs,ht]

theorem rational_minimum (hm : 0 < M) :
    IsLeast {d | ∃ f : ℚ[X], ValidPoly f ∧ M ∣ torsion iq f ∧ f.natDegree = d}
      (minimumDegree M) := by
  obtain ⟨f,hf,ht,hd⟩ := rational_attainment hm
  exact ⟨⟨f,hf,dvd_of_eq ht.symm,hd⟩,
    fun _ ⟨_,hg,hg',e⟩ => (rational_lower hm hg hg').trans_eq e⟩

end FrobDef
