import FrobDef.Reduction

/-!
Classical local data. A lift of arithmetic Frobenius and the residue action of the
decomposition group. The total function at nonintegral elements carries no conditions.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

structure Place (p : ℕ) where
  residue : Type
  [field : Field residue]
  [char : CharP residue p]
  reduce : Integers →+* residue
  red : Ω → residue
  agrees : ∀ x : Integers, red x = reduce x
  D : GroupQ
  frob : Γ
  belongs : frob ∈ D
  lifting : ∀ x, IsIntegral ℤ x → red (frob x) = red x ^ p
  conjugate : ∀ σ ∈ D, ∀ x, IsIntegral ℤ x →
    ∃ j : ℕ, red (σ x) = red x ^ (p^j)

attribute [instance] Place.field Place.char

namespace Place

variable {p m : ℕ} (P : Place p) {x y : Ω}

lemma red_nat (n : ℕ) : P.red n = (n : P.residue) := by
  exact (show P.red n = P.reduce n by simpa using P.agrees (n : Integers)).trans
    (map_natCast P.reduce _)

lemma red_one : P.red 1 = 1 := by simpa using P.red_nat 1

lemma red_mul (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y) :
    P.red (x*y) = P.red x * P.red y := by
  let a : Integers := ⟨x,hx⟩
  let b : Integers := ⟨y,hy⟩
  change P.red (a*b : Integers) = P.red a * P.red b
  rw [P.agrees,P.agrees,P.agrees,map_mul]

lemma red_pow (hx : IsIntegral ℤ x) (n : ℕ) :
    P.red (x^n) = P.red x ^ n := by
  let a : Integers := ⟨x,hx⟩
  change P.red (a^n : Integers) = P.red a ^ n
  rw [P.agrees,P.agrees,map_pow]

lemma residue_one {A B : Type} [CommRing A] [IsDomain A] [Field B] [CharP B p]
    {n : ℕ} {z : A} (f : A →+* B) (hp : ¬ p ∣ n)
    (hz : z^n = 1) (hr : f z = 1) : z = 1 := by
  by_contra he
  have hs := geom_sum_mul z n
  rw [hz,sub_self] at hs
  have ht := congrArg f ((mul_eq_zero.mp hs).resolve_right (sub_ne_zero.mpr he))
  simp only [map_sum,map_pow,hr,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,map_zero] at ht
  exact hp ((CharP.cast_eq_zero_iff _ p n).mp ht)

lemma away (hm : 0 < m) (hp : ¬ p ∣ m) (hx : x^m = 1) (h : P.red x = 1) : x = 1 := by
  by_contra e
  have hi := IsIntegral.of_pow hm (by rw [hx]; exact isIntegral_one : IsIntegral ℤ (x^m))
  let z : Integers := ⟨x,hi⟩
  have hz : z^m = 1 := by
    apply Subtype.ext
    exact hx
  have he : z ≠ 1 := fun hh => e (congrArg Subtype.val hh)
  exact he (residue_one P.reduce hp hz ((P.agrees z).symm.trans h))

end Place

end FrobDef
