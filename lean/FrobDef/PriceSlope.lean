import FrobDef.TwoPrices

/-!
Supporting inequality for each of the two prices. The exact integer price differs from
the continuous one by at most one.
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

variable {x c : ℝ} {a b : ℕ → Prop} {S : Finset ℕ}

def excess (x c : ℝ) (p : ℕ) : ℝ :=
  if (p:ℝ) ≤ x*c then 1 - (p:ℝ)/(x*c) else 0

lemma unit_bound {p : ℕ} (hx : 0 < x) (hc : 0 < c)
    (h : (p:ℝ)/c - 1 ≤ price b p) : x - 1 ≤ (price b p:ℝ) + x * excess x c p := by
  unfold excess
  split
  · have e : x * ((p:ℝ)/(x*c)) = (p:ℝ)/c := by field_simp
    rw [mul_sub,mul_one,e]
    linarith
  rename_i ht
  have he := (lt_div_iff₀ hc).mpr (lt_of_not_ge ht)
  linarith

lemma slack_majorant (hx : 0 < x) (hc : 0 < c)
    (hs : ∀ p ∈ S, p.Prime ∧ a p) :
    ∑ p ∈ S, excess x c p ≤ slack a (x*c) := by
  unfold excess
  rw [← sum_filter,slack]
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p hp
    obtain ⟨hm,hle⟩ := mem_filter.mp hp
    exact in_box.mpr ⟨(hs _ hm).1,(hs _ hm).2,hle⟩
  exact fun _ hp _ => sub_nonneg.mpr ((div_le_one (mul_pos hx hc)).mpr (in_box.mp hp).2.2)

lemma group_bound (hx : 0 < x) (hc : 0 < c) (hs : ∀ p ∈ S, p.Prime ∧ a p)
    (h : ∀ p ∈ S, (p:ℝ)/c - 1 ≤ price b p) :
    (S.card:ℝ) * (x-1) ≤ (pay b S:ℝ) + x * slack a (x*c) := by
  have he := sum_le_sum (s := S) (fun p hp => unit_bound hx hc (h p hp))
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,← Nat.cast_sum] at he
  exact he.trans (add_le_add_left (mul_le_mul_of_nonneg_left (slack_majorant hx hc hs) hx.le) _)

def offsets (L : ℕ) (b : ℕ → Prop) (x : ℝ) :=
  slack (fullTag L b) x + slack (halfTag L b) (x*2)

lemma cardinal_bound {L : ℕ} (hL : 2 ≤ L) (hx : 0 < x) (hs : Allowed L S) (b : ℕ → Prop) :
    (S.card:ℝ) * (x-1) ≤ (pay b S:ℝ) + x * offsets L b x := by
  have hf : ∀ p ∈ S.filter (fun p => ¬ b p), p.Prime ∧ fullTag L b p := by
    intro p hp
    obtain ⟨h,hb⟩ := mem_filter.mp hp
    exact ⟨hs.1 _ h,hs.2 _ h,hb⟩
  have hh : ∀ p ∈ S.filter b, p.Prime ∧ halfTag L b p := by
    intro p hp
    obtain ⟨h,hb⟩ := mem_filter.mp hp
    exact ⟨hs.1 _ h,hs.2 _ h,hb⟩
  have h1 := group_bound (b := b) hx (zero_lt_one' ℝ) hf (fun p hp => by
    rw [full_real (hf _ hp).1 (hf _ hp).2.2,div_one])
  rw [mul_one] at h1
  have h2 := group_bound (b := b) hx (by norm_num : (0:ℝ) < 2) hh (fun p hp => by
    rw [half_real (hh _ hp).1 (hL.trans_lt (hh _ hp).2.1) (hh _ hp).2.2]
    linarith)
  have he := sum_filter_add_sum_filter_not S b (fun _ => x-1)
  simp only [sum_const,nsmul_eq_mul] at he
  have hd : (pay b (S.filter b):ℝ) + pay b (S.filter (fun p => ¬ b p)) = pay b S := by
    rw [← Nat.cast_add,pay,pay,pay,sum_filter_add_sum_filter_not]
  rw [offsets,mul_add]
  linarith

end Extremal

end FrobDef
