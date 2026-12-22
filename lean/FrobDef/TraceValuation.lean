import FrobDef.TraceSquare
import FrobDef.FieldData

/-!
Parity of the integer exponents in the isolated trace tests.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace BaseField

variable (F : BaseField) {p k n : ℕ}

lemma square_valuation (hn : 0 < n) (he : IsSquare n) (p : ℕ) :
    Even (n.factorization p) := by
  obtain ⟨b,rfl⟩ := he
  have hb : b ≠ 0 := by intro e; rw [e,zero_mul] at hn; omega
  rw [Nat.factorization_mul hb hb,Finsupp.add_apply]
  exact ⟨_,rfl⟩

lemma prime_power_parity (hp : p.Prime) (he : IsSquare (p^k)) : Even k := by
  have h := square_valuation (pow_pos hp.pos k) he p
  rwa [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,hp.factorization_self,mul_one] at h

lemma trace_prime (hn : n.Prime) (he : IsSquare (n * F.q)) :
    Odd F.f ∧ F.p = n := by
  have hp : F.p = n := by
    by_contra e
    have h := square_valuation (mul_pos hn.pos F.hq) he n
    have h0 : ¬ n ∣ F.q := fun h => e ((Nat.prime_dvd_prime_iff_eq hn F.hp).mp
      (hn.dvd_of_dvd_pow h)).symm
    rw [Nat.factorization_mul hn.ne_zero F.hq.ne',Finsupp.add_apply,
      hn.factorization_self,Nat.factorization_eq_zero_of_not_dvd h0,Nat.even_iff] at h
    omega
  rw [← hp,q,← pow_succ'] at he
  have ht := Nat.even_iff.mp (prime_power_parity F.hp he)
  exact ⟨Nat.odd_iff.mpr (by omega),hp⟩

lemma trace_square_exists (hf : Odd F.f) :
    ∃ a : ℕ, a^2 = F.p*F.q := by
  have h : Even (F.f+1) := Nat.even_iff.mpr (by have := Nat.odd_iff.mp hf; omega)
  refine ⟨F.p^((F.f+1)/2),?_⟩
  rw [← pow_mul,Nat.div_mul_cancel (even_iff_two_dvd.mp h),q,pow_succ']

end BaseField

end FrobDef
