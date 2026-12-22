import FrobDef.FieldData
import FrobDef.Diagonal

/-!
The local index condition includes the real places. Scalar slopes give a parity
obstruction at a prime of the center above the characteristic.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
variable {A B : Multiset Ω} {x y z : Ω} {q n : ℕ}

lemma scalar_iff (ha : Sound q A) : ScalarAfter q A ↔ ∀ x ∈ A, Marked q x := by
  constructor
  · rintro ⟨m,hm,he⟩ x hx
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨m,hm,?_⟩
    rw [angle,div_pow,← pow_mul,he x hx,div_self (pow_ne_zero m (cast_ne ha.positive))]
  intro h
  refine ⟨dEnd A,span_pos _,fun x hx => ?_⟩
  have e := finite_dvd.mp (ha.all_angles hx) (h x hx)
  rwa [angle,div_pow,← pow_mul,div_eq_one_iff_eq (pow_ne_zero _ (cast_ne ha.positive))] at e

namespace BaseField

variable (F : BaseField)

def IndexOK (x : Ω) (e : ℕ) : Prop :=
  (∀ y ∈ block ⊤ x, mate F.q y = y → 2 ∣ e) ∧
  ∀ y ∈ block ⊤ x, ∃ j : ℤ, e * (width F.place.D y : ℚ) * F.val y = (F.f : ℚ)*j

lemma local_half (hx : x ≠ 0) (hm : Marked F.q x) (e : ℕ) :
    (∃ j : ℤ, e * (width F.place.D x : ℚ) * F.val x = (F.f : ℚ)*j) ↔
    2 ∣ e * width F.place.D x := by
  have he := F.half_slope hx hm
  constructor
  · rintro ⟨j,hj⟩
    have hj' : (e : ℚ) * width F.place.D x = 2*j := by
      apply mul_left_cancel₀ F.exponent
      linear_combination 2 * hj - (e * (width F.place.D x : ℚ)) * he
    have hz : (e : ℤ) * (width F.place.D x : ℤ) = 2*j := by exact_mod_cast hj'
    have hd : (2 : ℤ) ∣ (e : ℤ) * (width F.place.D x : ℤ) := ⟨j,hz⟩
    exact_mod_cast hd
  rintro ⟨j,hj⟩
  have hj' : (e : ℚ) * width F.place.D x = 2*j := by exact_mod_cast hj
  exact ⟨j,by rw [hj',Int.cast_natCast]; linear_combination (j : ℚ) * he⟩

lemma forced_even (hx : x ≠ 0) (hm : Marked F.q x) (hi : F.IndexOK x 1) :
    2 ∣ width F.place.D x := by
  simpa only [one_mul] using (F.local_half hx hm 1).mp (hi.2 x (mem_self _ _))

end BaseField

end FrobDef
