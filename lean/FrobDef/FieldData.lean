import FrobDef.LocalOrder
import FrobDef.Spectrum

/-!
A prime power and a normalized extension of its prime valuation. The value at zero is
immaterial.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

structure BaseField where
  p : ℕ
  f : ℕ
  hp : p.Prime
  hf : 0 < f
  place : Place p
  val : Ω → ℚ
  normal : val p = 1
  add : ∀ {x y}, x ≠ 0 → y ≠ 0 → val (x*y) = val x + val y
  triangle : ∀ {x y}, x ≠ 0 → y ≠ 0 → x+y ≠ 0 →
    min (val x) (val y) ≤ val (x+y)
  integral : ∀ {x}, x ≠ 0 → IsIntegral ℤ x → 0 ≤ val x

inductive Family
  | all
  | ordinary
  | supersingular
deriving DecidableEq

def ScalarAfter (q : ℕ) (A : Multiset Ω) :=
  ∃ n : ℕ, 0 < n ∧ ∀ x ∈ A, x^(2*n) = (q : Ω)^n

namespace BaseField

variable (F : BaseField) {x y : Ω}

def q := F.p^F.f

lemma hq : 0 < F.q := pow_pos F.hp.pos _

lemma nonzero : (F.q : Ω) ≠ 0 := cast_ne F.hq

lemma exponent : (F.f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr F.hf.ne'

def Ordinary (A : Multiset Ω) := ∀ x ∈ A, F.val x = 0 ∨ F.val x = F.f

def Matches (J : Family) (A : Multiset Ω) : Prop :=
  match J with
  | .all => True
  | .ordinary => F.Ordinary A
  | .supersingular => ScalarAfter F.q A

def Discount (J : Family) (l : ℕ) : Prop :=
  Even F.f ∧ J ≠ .ordinary ∧ 2 ∣ residueOrder F.p l

lemma val_one : F.val 1 = 0 := by
  have he := F.add (x := 1) (y := 1) one_ne_zero one_ne_zero
  rw [one_mul] at he; linarith

lemma val_pow (hx : x ≠ 0) (n : ℕ) : F.val (x^n) = n * F.val x := by
  induction n with
  | zero => simp [F.val_one]
  | succ n ih =>
    rw [pow_succ,F.add (pow_ne_zero _ hx) hx,ih,Nat.cast_succ]
    ring

lemma val_q : F.val F.q = F.f := by
  rw [q,Nat.cast_pow,F.val_pow (cast_ne F.hp.pos),F.normal,mul_one]

lemma val_torsion (hx : IsOfFinOrder x) : F.val x = 0 := by
  have hn := orderOf_pos_iff.mpr hx
  have h := F.val_pow ((IsPrimitiveRoot.orderOf x).ne_zero hn.ne') (orderOf x)
  rw [pow_orderOf_eq_one,F.val_one] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

lemma half_slope (hx : x ≠ 0) (hm : Marked F.q x) : 2 * F.val x = F.f := by
  have hs := F.add ((IsPrimitiveRoot.orderOf _).ne_zero (orderOf_pos_iff.mpr hm).ne') F.nonzero
  rw [F.val_torsion hm,F.val_q,angle,div_mul_cancel₀ _ F.nonzero,F.val_pow hx] at hs
  norm_num at hs
  exact hs

lemma no_ordinary {A : Multiset Ω} {J : Family} (ha : F.Matches J A)
    (hx : x ∈ A) (he : x ≠ 0) (hm : Marked F.q x) : J ≠ .ordinary := by
  rintro rfl
  have h := F.half_slope he hm
  have hz := F.exponent
  rcases (show F.Ordinary A from ha) x hx with e|e <;> apply hz <;> linarith

end BaseField

end FrobDef
