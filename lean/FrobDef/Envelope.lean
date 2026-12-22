import FrobDef.CoefficientField

/-!
Saturate over the rationals for a linear degree bound. Away from one fixed conductor,
work over the coefficient field itself for the leading constant.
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

variable {S : Finset Ω} {G : GroupQ}

def saturate (S : Finset Ω) := S.biUnion (block ⊤)

lemma saturation_sub (S : Finset Ω) : S ⊆ saturate S :=
  fun x h => mem_biUnion.mpr ⟨x,h,mem_self _ _⟩

lemma saturation_stable (S : Finset Ω) : Stable ⊤ (saturate S) := by
  intro x hx
  obtain ⟨y,hy,h⟩ := mem_biUnion.mp hx
  rw [block_eq h]; exact subset_biUnion_of_mem _ hy

lemma saturation_clean (hc : Clean S) : Clean (saturate S) := by
  intro x hx
  obtain ⟨y,hy,h⟩ := mem_biUnion.mp hx
  exact clean_block _ (hc y hy) x h

lemma saturation_bound (hs : Stable G S) (hg : G.index ≠ 0) :
    (saturate S).card ≤ S.card * G.index := by
  have he : saturate S ⊆ (reps G S).biUnion (block ⊤) := by
    intro x hx
    obtain ⟨y,hy,h⟩ := mem_biUnion.mp hx
    have h' : point (block G y) ∈ block ⊤ y := by
      obtain ⟨τ,_,e⟩ := mem_block.mp (point_in G y)
      exact mem_block.mpr ⟨τ,trivial,e⟩
    exact mem_biUnion.mpr ⟨_,rep_mem hy G,by rwa [block_eq h']⟩
  rw [← split_card hs,Finset.sum_mul]
  refine (card_le_card he).trans (card_biUnion_le.trans (sum_le_sum fun x _ => ?_))
  rw [block_size]
  exact degree_le _ _ hg

theorem safe_envelope (hs : Stable G S) (hg : G.index ≠ 0) (hc : Clean S) :
    cost (period S) ≤ S.card * G.index :=
  (cost_bound (full_top _) (saturation_stable _) (saturation_clean hc)
    (period_mono (saturation_sub _))).trans (saturation_bound hs hg)

theorem free_squarefree {F : Finset ℕ} (hs : Stable G S) (hf : Full G (radical F))
    (hc : Clean S) (s : Primes F) (h : ∀ p ∈ F, 2 < p ∧ p ∣ period S) :
    ∑ p ∈ F, (p-1) ≤ S.card := by
  have e : frame F (fun _ => 0) = radical F := by simp [frame,radical]
  have hh := simultaneous_cost s (a := fun _ => 0) (by rwa [e]) hs hc
    (fun p hp => by simpa using (h p hp).1) (fun p hp => by simpa using (h p hp).2)
  exact le_trans (le_of_eq (sum_congr rfl (fun p hp => by
    rw [show 0+1 = (1 : ℕ) from rfl,pow_one,Nat.totient_prime (s p hp)]))) hh

end FrobDef
