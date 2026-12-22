import FrobDef.FrobeniusTests

/-!
On a stratum of fixed dyadic valuation, odd order is the difference of two splitting
tests.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

def oddTail (p t l : ℕ) : Prop :=
  Odd (residueOrder p l) ∧ twoPower t ∣ l - 1

variable {p t l : ℕ}

lemma two_step (t : ℕ) : twoPower (t+1) = twoPower t * 2 := pow_succ _ _

lemma tail_subset (p t l : ℕ) (h : oddTail p (t+1) l) : oddTail p t l :=
  ⟨h.1,dvd_trans (by rw [two_step]; exact dvd_mul_right _ _) h.2⟩

lemma nestedTower (p t : ℕ) : towerGroup p t (t+1) ≤ towerGroup p t t :=
  inf_le_inf_left _ (level_anti (by rw [two_step]; exact dvd_mul_right _ _))

lemma layer_parity (hp : p.Prime) (hl : l.Prime) (he : p < l)
    (hd : twoPower t ∣ l - 1) (hn : ¬twoPower (t+1) ∣ l - 1) :
    Odd (residueOrder p l) ↔ residueOrder p l ∣ (l-1) / twoPower t := by
  have hk := Nat.mul_div_cancel' hd
  have hu : Odd ((l-1) / twoPower t) := by
    rw [← Nat.not_even_iff_odd,even_iff_two_dvd]
    intro h
    apply hn
    rw [two_step,← hk,Nat.mul_dvd_mul_iff_left (two_pos _)]
    exact h
  refine ⟨fun h => ?_,hu.of_dvd_nat⟩
  apply ((Nat.coprime_two_right.mpr h).pow_right (t+1)).dvd_of_dvd_mul_left
  rw [← twoPower,hk,residueOrder,orderOf_dvd_iff_pow_eq_one]
  letI : Fact l.Prime := ⟨hl⟩
  exact ZMod.pow_card_sub_one_eq_one (fun e => he.not_ge
    (Nat.le_of_dvd hp.pos ((ZMod.natCast_eq_zero_iff p l).mp e)))

lemma layer_test (P : Place l) (hp : p.Prime) (hl : l.Prime) (he : p < l) (ho : 2 < l)
    (t : ℕ) :
    (oddTail p t l ∧ ¬oddTail p (t+1) l) ↔
      P.frob ∈ towerGroup p t t ∧ P.frob ∉ towerGroup p t (t+1) := by
  simp only [oddTail,towerGroup,Subgroup.mem_inf,P.level_test hl ho]
  by_cases hd : twoPower t ∣ l-1
  · by_cases hn : twoPower (t+1) ∣ l-1
    · simp [hd,hn]
    rw [P.radical_test hl ho hp he hd,← layer_parity hp hl he hd hn]
  · simp [hd]

end FrobDef
