import FrobDef.Base

/-!
Prime-counting functions with real cutoffs and the prime-number-theorem normalization.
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

def box (b : ℕ → Prop) (x : ℝ) : Finset ℕ :=
  (range (⌊x⌋₊+1)).filter fun l => l.Prime ∧ b l

def allP (_ : ℕ) := True

def count (b : ℕ → Prop) (x : ℝ) : ℝ := (box b x).card

def rate (b : ℕ → Prop) (x : ℝ) : ℝ := count b x * (log x / x)

def Density (b : ℕ → Prop) (δ : ℝ) : Prop := Tendsto (rate b) atTop (𝓝 δ)

variable {a b : ℕ → Prop} {x y : ℝ} {l : ℕ}

lemma in_box : l ∈ box b x ↔ l.Prime ∧ b l ∧ (l : ℝ) ≤ x := by
  rw [box,mem_filter,mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨h,hp,hb⟩
    refine ⟨hp,hb,?_⟩
    by_cases hx : 0 ≤ x
    · exact (Nat.cast_le.mpr h).trans (Nat.floor_le hx)
    rw [Nat.floor_of_nonpos (le_of_not_ge hx)] at h
    exact False.elim (hp.pos.not_ge h)
  exact fun ⟨hp,hb,hx⟩ => ⟨Nat.le_floor hx,hp,hb⟩

lemma in_all : l ∈ box allP x ↔ l.Prime ∧ (l : ℝ) ≤ x := by
  simp [in_box,allP]

lemma total_as_count (b : ℕ → Prop) (x : ℝ) (z : ℝ) :
    (∑ l ∈ box allP x, if b l then z else 0) = count b x * z := by
  have h : (box allP x).filter b = box b x := by
    ext l
    simp only [mem_filter,in_box,allP]
    tauto
  rw [← sum_filter,h,sum_const,nsmul_eq_mul,count]

lemma count_mono (h : ∀ l, l.Prime → a l → b l) (hxy : x ≤ y) : count a x ≤ count b y := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro l hl
  obtain ⟨hp,ha,hx⟩ := in_box.mp hl
  exact in_box.mpr ⟨hp,h _ hp ha,hx.trans hxy⟩

lemma count_nonneg (b : ℕ → Prop) (x : ℝ) : 0 ≤ count b x := Nat.cast_nonneg _

lemma log_ratio_pos (h : 1 ≤ x) : 0 ≤ log x / x :=
  div_nonneg (log_nonneg h) (by linarith)

lemma count_sub (h : ∀ l, l.Prime → b l → a l) (x : ℝ) :
    count (fun l => a l ∧ ¬ b l) x = count a x - count b x := by
  have f (c : ℕ → Prop) := total_as_count c x 1
  simp only [mul_one] at f
  rw [← f,← f a,← f b,← sum_sub_distrib]
  refine sum_congr rfl fun l hl => ?_
  by_cases hb : b l
  · simp [hb,h _ (in_all.mp hl).1 hb]
  simp [hb]

lemma rate_sub (h : ∀ l, l.Prime → b l → a l) (x : ℝ) :
    rate (fun l => a l ∧ ¬ b l) x = rate a x - rate b x := by
  rw [rate,count_sub h,sub_mul]; rfl

end Primes

end FrobDef
