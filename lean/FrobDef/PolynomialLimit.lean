import FrobDef.RadicalCost

/-!
The one-price specialization gives the polynomial limit over a fixed number field.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
open Real Primes
namespace Extremal

open Polynomial
universe u
variable {K : Type u} [Field K] [NumberField K]

def polyValues (ι : K →+* Ω) (d n : ℕ) :=
  ∃ f : K[X], ValidPoly f ∧ f.natDegree = d ∧ torsion ι f = n

lemma polynomial_costs (ι : K →+* Ω) :
    ∃ L C, Constraints (polyValues ι) L C noHalf := by
  obtain ⟨G,hG,hι⟩ := field_group ι
  obtain ⟨m,hm,hfree⟩ := conductor hG
  let L := max m 2
  refine ⟨L,G.index,le_max_right _ _,?_,?_,?_,?_⟩
  · rintro d _ _ ⟨f,_,_,rfl⟩
    exact period_pos _
  · rintro d _ _ ⟨f,hf,rfl,rfl⟩
    rw [mul_comm]
    exact (safe_envelope (zeros_stable hι (ne_of_eval hf.constant)) hG
      (clean_poly ι hf.constant)).trans (Nat.mul_le_mul_right _ (zeros_size ι f))
  · rintro d _ _ ⟨f,hf,rfl,rfl⟩
    let S := eligible L (torsion ι f)
    have hs := eligible_ok L (torsion ι f)
    have hr := hfree (radical S) (radical_pos hs.1)
      (radical_coprime hm (le_max_left _ _) hs)
    have ht := free_squarefree (zeros_stable hι (ne_of_eval hf.constant)) hr
      (clean_poly ι hf.constant) hs.1 (fun p hp =>
        ⟨lt_of_le_of_lt (le_max_right _ _) (hs.2 p hp),
          (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).2.1⟩)
    simpa [S,pay,price,noHalf] using ht.trans (zeros_size ι f)
  intro d S hd hs he
  obtain ⟨f,hf,hd',ht⟩ := enlarge ι (radical_pos hs.1)
    (radical_funds (le_max_right _ _) hd hs he)
  exact ⟨_,⟨f,hf,hd',rfl⟩,ht⟩

theorem polynomial_max (ι : K →+* Ω) {d : ℕ} (hd : 0 < d) :
    IsGreatest {n | polyValues ι d n} (optimum (polyValues ι) d) := by
  obtain ⟨L,C,h⟩ := polynomial_costs ι
  exact h.maximal hd

theorem polynomial_limit (ι : K →+* Ω) (P : Density allP 1) :
    Tendsto (fun d : ℕ => log (optimum (polyValues ι) d:ℝ) / √((d:ℝ) * log d))
      atTop (𝓝 1) := by
  obtain ⟨L,C,h⟩ := polynomial_costs ι
  simpa only [Asymptotic,add_zero,one_mul] using h.sharp (tagged L P zero_density le_rfl)

end Extremal

end FrobDef
