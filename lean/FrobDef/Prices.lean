import FrobDef.Invariants
import FrobDef.Unramified
import FrobDef.Rigidity

/-!
Prices are kept in units of Frobenius labels until the last division by two.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical

namespace BaseField

variable (F : BaseField) (J : Family) {l m k : ℕ} {A : Multiset Ω} {x : Ω}

def amount (l m : ℕ) := if F.Discount J l then m.totient else 2 * m.totient

def dimensionCost (M : ℕ) := ∑ l ∈ M.primeFactors, F.amount J l (part M l) / 2

lemma amount_le (l m : ℕ) : F.amount J l m ≤ 2 * m.totient := by
  rw [amount]; split <;> omega

lemma amount_even (l : ℕ) (hm : 2 < m) : 2 ∣ F.amount J l m := by
  rw [amount]
  split
  · exact even_iff_two_dvd.mp (Nat.totient_even hm)
  exact dvd_mul_right _ _

lemma twice_price {M : ℕ} (h : ∀ l ∈ M.primeFactors, 5 ≤ l) :
    2 * F.dimensionCost J M = ∑ l ∈ M.primeFactors, F.amount J l (part M l) := by
  rw [dimensionCost,mul_sum]
  refine sum_congr rfl fun l hl => Nat.mul_div_cancel' (F.amount_even J l ?_)
  have h0 := Nat.pos_of_dvd_of_pos (part_dvd hl)
    (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hl).2.2)
  exact lt_of_lt_of_le (lt_of_lt_of_le (by decide : 2 < 5) (h l hl))
    (Nat.le_of_dvd h0 (p_part M l))

lemma tight_field (hx : x ∈ A)
    (he : enriched ⊤ m x) (hm : 0 < m)
    (h : volume A x < 2 * m.totient) :
    fixes x = level m ∧ A.count x = 1 := by
  have hh : fixes x ≤ level m := by simpa [enriched] using he
  have hp : m.totient ≤ degree x :=
    Nat.le_of_dvd (degree_pos _) ((dvd_of_eq (level_index hm).symm).trans
      (Subgroup.index_dvd_of_le hh))
  have h1 : A.count x = 1 := by
    have ht := Multiset.count_pos.mpr hx
    by_contra e
    have hb := Nat.mul_le_mul hp (by omega : 2 ≤ A.count x)
    rw [mul_comm m.totient] at hb
    exact h.not_ge hb
  refine ⟨le_antisymm hh ?_,h1⟩
  by_contra hn
  have hb := split_ineq hh hn (degree_pos x)
  rw [level_index hm] at hb
  exact h.not_ge (hb.trans (volume_le hx))

end BaseField

end FrobDef
