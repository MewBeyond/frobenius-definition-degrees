import FrobDef.LocalOrder
import FrobDef.SharpFields

/-!
At a prime of the form q squared plus q plus one, the characteristic has order exactly
three times the field exponent.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
namespace Singer

variable {F : BaseField} {l q : ℕ} {K : Type} [Field K] {z c u v : K}
    {ζ x : Ω}

lemma away (h : l = F.q^2+F.q+1) : F.p < l := by
  have hp : F.p ≤ F.q := Nat.le_self_pow F.hf.ne' _
  omega

lemma odd_exp (he : l = F.q^2+F.q+1) (hp : l.Prime) : Odd F.f := by
  apply Nat.not_even_iff_odd.mp
  intro hv
  obtain ⟨b,hb,hq⟩ := F.square_base hv
  have hl : (F.q : ℤ)^2 + F.q + 1 = l := by exact_mod_cast he.symm
  have h : (F.q+1-b)*(F.q+1+b) = l := by
    have h₁ : b ≤ F.q := by nlinarith
    zify [show b ≤ F.q+1 by omega]
    have hu : (b:ℤ)^2 = F.q := by exact_mod_cast hq
    linear_combination hl - hu
  have hd := (Nat.dvd_prime hp).mp (Dvd.intro (F.q+1-b) (by rw [mul_comm,h] :
    (F.q+1+b)*(F.q+1-b) = l))
  have ht : F.q+1+b < l := by nlinarith [F.q_two]
  omega

lemma order (h : l = F.q^2+F.q+1) : residueOrder F.p l = 3*F.f := by
  let d := residueOrder F.p l
  have he : F.p^(3*F.f) = F.q^3 := by rw [mul_comm,pow_mul]; rfl
  have hd : d ∣ 3*F.f := by
    rw [show d = residueOrder _ _ from rfl,residue_iff,he,Nat.modEq_iff_dvd' (by
      exact one_le_pow₀ (show 1 ≤ F.q by have := F.q_two; omega))]
    use F.q-1
    have ht := F.q_two
    zify [show 1 ≤ F.q by omega,one_le_pow₀ (show 1 ≤ F.q by omega) (n := 3)]
    rw [h]; push_cast; ring
  have hd' := Nat.pos_of_dvd_of_pos hd (Nat.mul_pos (by decide) F.hf)
  have hh : 2*F.f < d := by
    by_contra! hu
    have h1 := Nat.one_lt_pow hd'.ne' F.hp.one_lt
    have h2 := Nat.le_of_dvd (Nat.sub_pos_of_lt h1)
      ((Nat.modEq_iff_dvd' h1.le).mp (residue_iff.mp (dvd_refl d)))
    have h3 := Nat.pow_le_pow_right F.hp.pos hu
    rw [mul_comm 2,pow_mul] at h3
    change F.p^d ≤ F.q^2 at h3
    omega
  obtain ⟨j,hj⟩ := hd
  have hj' : j = 1 := by
    by_contra hn
    rcases j.eq_zero_or_pos with h0|h0
    · rw [h0,mul_zero] at hj; have := F.hf; omega
    have := Nat.mul_le_mul_left d (by omega : 2 ≤ j)
    omega
  rw [hj',mul_one] at hj
  exact hj.symm

end Singer

end FrobDef
