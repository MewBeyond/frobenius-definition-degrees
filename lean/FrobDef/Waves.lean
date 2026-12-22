import FrobDef.IntegralBasis

/-!
Finite Fourier inversion in characteristic zero, in the very field containing the
integral expansion.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {p : ℕ} {ζ : Ω}

def wave (ζ : Ω) (i : ZMod p) := ζ^i.val

@[simp] lemma wave_zero (ζ : Ω) : wave ζ (0 : ZMod p) = 1 := by simp [wave]

lemma wave_mul (h : IsPrimitiveRoot ζ p) (a b : ZMod p) :
    wave ζ (a*b) = (ζ^a.val)^b.val := by
  rw [wave,ZMod.val_mul,root_mod h,pow_mul]

lemma wave_add [NeZero p] (h : IsPrimitiveRoot ζ p) (a b : ZMod p) :
    wave ζ (a+b) = wave ζ a * wave ζ b := by
  rw [wave,ZMod.val_add,root_mod h,pow_add,wave,wave]

lemma wave_neg [NeZero p] (h : IsPrimitiveRoot ζ p) (a : ZMod p) :
    wave ζ (-a) = (wave ζ a)⁻¹ := by
  have hn : wave ζ a ≠ 0 := pow_ne_zero _ (h.ne_zero (NeZero.ne _))
  rw [← mul_left_inj' hn,← wave_add h,neg_add_cancel,wave_zero,inv_mul_cancel₀ hn]

lemma wave_ne [NeZero p] (h : IsPrimitiveRoot ζ p) {a : ZMod p} (ha : a ≠ 0) :
    wave ζ a ≠ 1 := by
  intro he
  exact (ZMod.val_lt a).not_ge
    (Nat.le_of_dvd (Nat.pos_of_ne_zero ((ZMod.val_ne_zero a).mpr ha))
      (h.dvd_of_pow_eq_one a.val he))

variable [NeZero p]

lemma orthogonality (h : IsPrimitiveRoot ζ p) (a : ZMod p) :
    ∑ k : ZMod p, wave ζ (k*a) = if a = 0 then (p : Ω) else 0 := by
  split
  · rename_i ha
    simp [ha,ZMod.card]
  rename_i ha
  let S := ∑ k : ZMod p, wave ζ (k*a)
  have he : S * wave ζ a = S := by
    rw [show S = ∑ k : ZMod p, wave ζ (k*a) by rfl,sum_mul]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun k => wave ζ (k*a)))
    exact sum_congr rfl fun k _ => by simp [add_mul,wave_add h]
  exact (mul_eq_zero.mp (show S * (wave ζ a - 1) = 0 by rw [mul_sub,he,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr (wave_ne h ha))

def transform (ζ : Ω) (a : ZMod p → Ω) (k : ZMod p) :=
  ∑ j, a j * wave ζ (k*j)

lemma inversion (h : IsPrimitiveRoot ζ p) (a : ZMod p → Ω) (i : ZMod p) :
    ∑ k, transform ζ a k * wave ζ (k * (-i)) = p * a i := by
  simp only [transform,sum_mul,mul_assoc,← wave_add h,← mul_add]
  rw [sum_comm]
  simp_rw [← mul_sum,orthogonality h]
  simp [← sub_eq_add_neg,sub_eq_zero,mul_comm]

end FrobDef
