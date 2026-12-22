import FrobDef.Shallow
import FrobDef.OddLayers

/-!
The only analytic input. A prime ideal count in each fixed finite Galois field, and the
decomposition law there outside a finite set. The number and residue degree of primes
above l are g l and f l.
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

structure Places where
  localAt : ∀ l : ℕ, l.Prime → Place l

namespace Places

def lift (A : Places) (l : ℕ) : Γ := if h : l.Prime then (A.localAt l h).frob else 1

def splits (A : Places) (H : GroupQ) (l : ℕ) : Prop := A.lift l ∈ H

lemma lift_eq (A : Places) {l : ℕ} (h : l.Prime) : A.lift l = (A.localAt l h).frob :=
  dif_pos h

end Places

def ideals (g f : ℕ → ℕ) (x : ℝ) (l : ℕ) : ℝ :=
  if (l : ℝ)^(f l) ≤ x then g l else 0

def Landau (A : Places) : Prop :=
  ∀ H : GroupQ, Presented H → 0 < H.index →
    ∃ g f : ℕ → ℕ, (∀ l : ℕ, l.Prime → 0 < f l ∧ g l ≤ H.index) ∧
      (∀ᶠ l in atTop, Nat.Prime l →
        g l * f l = H.index ∧ (f l = 1 ↔ A.splits H l)) ∧
      Tendsto (mass (ideals g f)) atTop (𝓝 1)

def mark (b : ℕ → Prop) (c : ℝ) (_ : ℝ) (l : ℕ) := if b l then c else 0

lemma mark_mass (b : ℕ → Prop) (c : ℝ) (x : ℝ) :
    mass (mark b c) x = rate b x * c := by
  unfold mass mark
  rw [total_as_count,rate]
  ring

lemma beyond {C : ℕ → Prop} (h : ∀ᶠ l in atTop, Nat.Prime l → C l) :
    ∀ᶠ x in atTop, ∀ l ∈ box allP x, √x < (l : ℝ) → C l := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 h
  filter_upwards [sqrt_top.eventually (eventually_ge_atTop (n : ℝ))] with x hx l hl hs
  exact hn l (Nat.cast_le (α := ℝ) |>.mp (hx.trans hs.le)) (in_all.mp hl).1

lemma change_primes {a b : ℕ → Prop} {δ : ℝ} (ha : Density a δ)
    (h : ∀ᶠ l in atTop, Nat.Prime l → (a l ↔ b l)) : Density b δ := by
  have hv : Tendsto (mass (mark a 1)) atTop (𝓝 δ) := by
    simpa only [show mass (mark a 1) = rate a by funext x; rw [mark_mass,mul_one]] using
      (show Tendsto (rate a) _ _ from ha)
  have he : Tendsto (mass (mark b 1)) atTop (𝓝 δ) := by
    refine transfer (C := 1) (by norm_num) (Eventually.of_forall fun x l _ => ?_) ?_ hv
    · unfold mark
      split <;> split <;> norm_num
    filter_upwards [beyond h] with x hx l hl hs
    simp only [mark,hx l hl hs]
  rwa [show mass (mark b 1) = rate b by funext x; rw [mark_mass,mul_one]] at he

end Primes

end FrobDef
