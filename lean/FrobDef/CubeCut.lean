import FrobDef.PowerCap

/-!
Separate first powers from higher powers and count the expensive primes above the cube
root.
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

def cubeCut (g : ℕ) := (g:ℝ) ^ ((1:ℝ)/3)

def simplePart (L n : ℕ) := (eligible L n).filter fun p => depth n p = 0

def other (L n : ℕ) := n.primeFactors \ simplePart L n

variable {L g n C p : ℕ}

lemma cube_eq (g : ℕ) : cubeCut g ^ 3 = g := by
  simpa [cubeCut,one_div] using
    (rpow_inv_natCast_pow (Nat.cast_nonneg (α := ℝ) g) (by decide : (3:ℕ) ≠ 0))

lemma cube_one (hg : 0 < g) : 1 ≤ cubeCut g :=
  one_le_rpow (by exact_mod_cast hg) (by norm_num)

lemma simple_sub (L n : ℕ) : simplePart L n ⊆ n.primeFactors :=
  (filter_subset _ _).trans (filter_subset _ _)

lemma other_sub (L n : ℕ) : other L n ⊆ n.primeFactors := sdiff_subset

lemma other_square (hp : p ∈ other L n) (hl : L < p) : p^2 ≤ part n p := by
  obtain ⟨h,he⟩ := mem_sdiff.mp hp
  have h0 : depth n p ≠ 0 :=
    fun e => he (mem_filter.mpr ⟨mem_filter.mpr ⟨h,hl⟩,e⟩)
  exact Nat.pow_le_pow_right (primes_of n _ h).pos (by omega : 2 ≤ depth n p + 1)

lemma few_above {S : Finset ℕ} (hg : 0 < g) (h : cost n ≤ C*g)
    (hs : S ⊆ other L n)
    (he : ∀ p ∈ S, (L:ℝ) + cubeCut g < p) : (S.card:ℝ) ≤ (cap C:ℝ)*cubeCut g := by
  have hc : 0 < cubeCut g := lt_of_lt_of_le zero_lt_one (cube_one hg)
  have hm : (S.card:ℝ) * cubeCut g ^ 2 ≤ (cap C : ℝ)*g := by
    have hbound := le_trans (sum_le_sum_of_subset (f := part n) (hs.trans (other_sub _ _)))
      (parts_le hg h)
    rw [← Nat.cast_mul]
    refine le_trans (b := ((∑ p ∈ S, part n p : ℕ) : ℝ)) ?_ (Nat.cast_le.mpr hbound)
    rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp => ?_
    have hp' := he p hp
    have hl : L < p := by exact_mod_cast (show (L:ℝ) < p by linarith)
    have hle : cubeCut g ≤ (p:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) L]
    exact (pow_le_pow_left₀ hc.le hle 2).trans (by exact_mod_cast other_square (hs hp) hl)
  apply le_of_mul_le_mul_right _ (pow_pos hc 2)
  rw [mul_assoc (cap C:ℝ),← pow_succ',cube_eq]
  exact hm

lemma few_other (L : ℕ) (hg : 0 < g) (h : cost n ≤ C*g) :
    ((other L n).card : ℝ) ≤ (L + 2 + (cap C:ℝ)) * cubeCut g := by
  let S := other L n
  let b (p : ℕ) := (p:ℝ) ≤ L + cubeCut g
  have hc := cube_one hg
  have hs : S.filter b ⊆ range (⌊(L:ℝ) + cubeCut g⌋₊ + 1) := by
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (mem_filter.mp hp).2))
  have hh : ((S.filter b).card:ℝ) ≤ (L:ℝ) + cubeCut g + 1 := by
    have he := card_le_card hs
    rw [card_range] at he
    apply le_trans (Nat.cast_le.mpr he)
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add_right (Nat.floor_le (by positivity)) _
  have hh' := few_above hg h (show (S.filter fun p => ¬ b p) ⊆ other L n from
    filter_subset _ _) (fun _ hp => lt_of_not_ge (mem_filter.mp hp).2)
  change (S.card:ℝ) ≤ _
  have hf := sum_filter_add_sum_filter_not S b (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hf
  rw [← hf]
  nlinarith [Nat.cast_nonneg (α := ℝ) L]

end Extremal

end FrobDef
