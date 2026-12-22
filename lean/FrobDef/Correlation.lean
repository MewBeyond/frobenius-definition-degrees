import FrobDef.Waves

/-!
The Fourier transform of the integer cyclic autocorrelation.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {p q : ℕ} [NeZero p] {ζ : Ω}

def corr (a : ZMod p → ℤ) (h : ZMod p) : ℤ :=
  ∑ i, a (i+h) * a i

def spectrumAt (ζ : Ω) (a : ZMod p → ℤ) (k : ZMod p) :=
  transform ζ (fun j => (a j : Ω)) k

lemma correlation_transform (hz : IsPrimitiveRoot ζ p) (a : ZMod p → ℤ) (k : ZMod p) :
    transform ζ (fun i => (corr a i : Ω)) k = spectrumAt ζ a k * spectrumAt ζ a (-k) := by
  unfold spectrumAt transform corr
  simp only [Int.cast_sum,Int.cast_mul]
  conv_lhs => simp only [sum_mul]
  rw [sum_comm]
  conv_rhs => rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_mul]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft i)
    (fun j => (a j : Ω) * wave ζ (k*j) * ((a i : Ω) * wave ζ (-k*i))))
  apply sum_congr rfl
  intro h _
  have he : k*h = k*(i+h) + (-k)*i := by ring
  rw [he,wave_add hz]
  rw [show Equiv.addLeft i h = i+h from rfl]
  ring

lemma corr_origin (a : ZMod p → ℤ) :
    transform ζ (fun i => (corr a i : Ω)) 0 = (↑(∑ i, a i) : Ω)^2 := by
  have ht : ∑ h, corr a h = (∑ i, a i)^2 := by
    unfold corr
    rw [sum_comm,sq,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul]; exact congrArg (· * a i) (Equiv.sum_comp (Equiv.addLeft i) a)
  simpa [transform] using congrArg (fun x : ℤ => (x : Ω)) ht

def Flat (a : ZMod p → ℤ) (q : ℕ) : Prop :=
  ∀ h, (p : ℤ) * corr a h = (∑ i, a i)^2 - q + if h = 0 then (p : ℤ) * q else 0

lemma flat_from_values (hz : IsPrimitiveRoot ζ p) (a : ZMod p → ℤ)
    (hs : ∀ k, k ≠ 0 → spectrumAt ζ a k * spectrumAt ζ a (-k) = q) : Flat a q := by
  let S := (↑(∑ i, a i) : Ω)^2
  have hf (k : ZMod p) : transform ζ (fun i => (corr a i : Ω)) k =
      q + if k = 0 then S - q else 0 := by
    by_cases hk : k = 0
    · subst k; rw [corr_origin,if_pos rfl]; unfold S; ring
    rw [correlation_transform hz,hs k hk,if_neg hk,add_zero]
  intro h
  apply Int.cast_injective (α := Ω)
  push_cast
  rw [← inversion hz (fun i => (corr a i : Ω)) h]
  simp_rw [hf,add_mul,sum_add_distrib,← mul_sum,orthogonality hz]
  simp [S,ite_mul]
  split <;> ring

end FrobDef
