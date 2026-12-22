import FrobDef.LocalRoots
import FrobDef.Subfield

/-!
Lift the order to odd prime powers. Its parity is unchanged because the kernel has odd
order.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {p l m n : ℕ}

lemma residue_iff : residueOrder p m ∣ n ↔ 1 ≡ p^n [MOD m] := by
  rw [residueOrder,orderOf_dvd_iff_pow_eq_one,eq_comm,
    ← ZMod.natCast_eq_natCast_iff,Nat.cast_one,Nat.cast_pow]

lemma lower_order (h : l ∣ m) : residueOrder p l ∣ residueOrder p m :=
  residue_iff.mpr (Nat.ModEq.of_dvd h (residue_iff.mp (dvd_refl _)))

lemma upper_order (P : Place p) (hp : p.Prime) (hl : l.Prime) (he : p ≠ l) (k : ℕ) :
    residueOrder p (l^(k+1)) ∣ l^k * residueOrder p l := by
  have hc := (Nat.coprime_primes hp hl).mpr he
  have hn := pow_pos hl.pos (k+1)
  have hd : l ∣ l^(k+1) := dvd_pow_self _ (Nat.succ_ne_zero _)
  obtain ⟨ζ,hz⟩ := primitive hn
  have hy := reduce_root hz hn hd
  rw [← local_degree P hp (hc.pow_right _) hn hz,← local_degree P hp hc hl.pos hy,
    width,width,← level_eq hy hl.pos,← level_eq hz hn]
  have ht : (level (l^(k+1))).relIndex (level l) = l^k := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.totient_pos.mpr hl.pos)
    rw [← level_index hl.pos,Subgroup.relIndex_mul_index (level_anti hd),level_index hn,
      level_index hl.pos,Nat.totient_prime_pow_succ hl,Nat.totient_prime hl]
  have he' := Subgroup.relIndex_inf_mul_relIndex (level (l^(k+1))) (level l) P.D
  rw [inf_eq_left.mpr (level_anti hd)] at he'
  rw [← he',← ht]
  exact mul_dvd_mul (level_order (A := level l ⊓ P.D) (B := level l) inf_le_left (l^(k+1))) (dvd_refl _)

lemma parity_lift (P : Place p) (hp : p.Prime) (hl : l.Prime) (he : p ≠ l)
    (ho : l ≠ 2) (k : ℕ) :
    2 ∣ residueOrder p (l^(k+1)) ↔ 2 ∣ residueOrder p l := by
  constructor
  · intro h
    exact (((Nat.coprime_primes Nat.prime_two hl).mpr ho.symm).pow_right k
      ).dvd_of_dvd_mul_left (h.trans (upper_order P hp hl he k))
  exact fun h => h.trans (lower_order (dvd_pow_self _ (Nat.succ_ne_zero _)))

end FrobDef
