import FrobDef.IntegralGap

/-!
Two useful thresholds. In the square case factor the difference of squares before
applying the extremal-difference argument.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {l q : ℕ} [NeZero l] {a : ZMod l → ℤ}

lemma quadratic_gap (h : Flat a q) (hq : 2 ≤ q) (hb : squares a < 2*(q:ℤ))
    (hl : q^2+q+1 < l) : squares a = q := by
  have hc := gap_nonnegative h (by omega : q < l)
  by_contra he
  let k := squares a - q
  have hk : 1 ≤ k := by unfold k; omega
  have hq' : (2:ℤ) ≤ q := by omega
  have hk' : k < (q:ℤ) := by unfold k; omega
  have hm : 0 ≤ (k-1) * ((q:ℤ)*(q-1)-k) :=
    mul_nonneg (by omega) (by nlinarith)
  have hn : ((q:ℤ)^2+q+1) * k < (l:ℤ) * k :=
    mul_lt_mul_of_pos_right (by exact_mod_cast hl) (by omega)
  have ht := pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_squares a) 2
  rw [sq_abs] at ht
  have hh : (∑ i, a i)^2 - q = (l:ℤ)*k := gap_id h
  rw [show squares a = (q:ℤ)+k by unfold k; ring] at ht
  nlinarith only [hm,hn,ht,hh]

lemma square_gap (h : Flat a q) (hl : l.Prime) (hq : q < l)
    (hb : squares a < 2*(q:ℤ)) {b : ℕ} (he : b^2 = q)
    (hu : 2*q+b ≤ l) : squares a = q := by
  have hc := gap_nonnegative h hq
  by_contra hn
  have hp : 0 < squares a - (q:ℤ) := by omega
  let t := |∑ i, a i|
  have hf : t^2 - (b:ℤ)^2 = (l:ℤ)*(squares a-q) := by
    rw [show (b:ℤ)^2 = q by exact_mod_cast he,sq_abs]
    exact gap_id h
  have hh : (b:ℤ) < t := by
    nlinarith [mul_pos (show (0:ℤ) < l by exact_mod_cast hl.pos) hp,show 0 ≤ t from abs_nonneg _]
  have hd : (l:ℤ) ∣ (t-b)*(t+b) := ⟨_,by rw [← hf]; ring⟩
  have ha : t ≤ squares a := abs_sum_le_squares _
  rcases (Nat.prime_iff_prime_int.mp hl).dvd_or_dvd hd with h|h
  · have := Int.le_of_dvd (by omega) h
    omega
  have := Int.le_of_dvd (by omega) h
  omega

end FrobDef
