import FrobDef.PrimeInputs

/-!
Extract the completely split primes from the prime ideal count. Higher residue degrees
and a fixed initial segment have zero normalized contribution.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
open Real
namespace Primes

variable {A : Places}

lemma Landau.split (P : Landau A) (H : GroupQ) (h : Presented H) (hi : 0 < H.index) :
    Density (A.splits H) (H.index : ℝ)⁻¹ := by
  obtain ⟨g,f,hg,he,ht⟩ := P H h hi
  have hlim : Tendsto (mass (mark (A.splits H) H.index)) atTop (𝓝 1) := by
    refine transfer (C := H.index) (by positivity) (Eventually.of_forall ?_) ?_ ht
    · intro x l hl
      have hb : (g l : ℝ) ≤ H.index := by exact_mod_cast (hg _ (in_all.mp hl).1).2
      have h0 : (0 : ℝ) ≤ g l := by positivity
      rw [abs_sub_le_iff,ideals,mark]
      split <;> split <;> constructor <;> linarith
    filter_upwards [beyond he] with x hx l hl hs
    obtain ⟨hgf,hf⟩ := hx l hl hs
    obtain ⟨hp,hx'⟩ := in_all.mp hl
    rw [mark,← hf,ideals]
    by_cases h1 : f l = 1
    · rw [h1,mul_one] at hgf
      simp only [h1,hgf,if_true,pow_one,if_pos hx']
    have h2 : 2 ≤ f l := by have := (hg l hp).1; omega
    have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hp.pos
    have hgt := (sqrt_lt' (by linarith : (0 : ℝ) < l)).mp hs
    rw [if_neg h1,if_neg (hgt.trans_le (pow_le_pow_right₀ hl' h2)).not_ge]
  have hne : (H.index : ℝ) ≠ 0 := by positivity
  have hq := hlim.div_const (H.index : ℝ)
  rw [one_div] at hq
  apply hq.congr'
  exact Eventually.of_forall fun x => by
    simp only [mark_mass,mul_div_cancel_right₀ _ hne]

lemma Landau.pnt (P : Landau A) : Density allP 1 := by
  have hi : (level 1).index = 1 := by rw [level_index (by decide),Nat.totient_one]
  have h := P.split (level 1) (presented_level (by decide)) (hi.symm ▸ Nat.zero_lt_one)
  rw [hi,Nat.cast_one,inv_one] at h
  apply change_primes h
  refine Eventually.of_forall fun l _ => iff_true_intro ?_
  exact mem_level.mpr fun z hz => by rw [pow_one] at hz; rw [hz,map_one]

lemma Landau.congruence (P : Landau A) (t : ℕ) :
    Density (fun l => twoPower t ∣ l - 1) ((2:ℝ)^t)⁻¹ := by
  have hi : 0 < (level (twoPower t)).index := by rw [index_two]; positivity
  have h := P.split _ (presented_level (two_pos _)) hi
  rw [index_two,Nat.cast_pow,Nat.cast_ofNat] at h
  apply change_primes h
  filter_upwards [eventually_gt_atTop 2] with l ho hl
  rw [Places.splits,A.lift_eq hl]
  exact (A.localAt l hl).level_test hl ho t

end Primes

end FrobDef
