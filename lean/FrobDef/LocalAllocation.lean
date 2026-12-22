import FrobDef.Receipt

/-!
A witness either pays on one orbit or on two distinct dyadic orbits.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

def splitCase (G : GroupQ) (R p k : ℕ) (u v : Ω) : Prop :=
  p = 2 ∧ 2 ≤ k ∧ block G u ≠ block G v ∧
    p^(k-1) ∣ width (slice G R) u ∧ p^(k-1) ∣ width (slice G R) v

namespace Witness

variable {G : GroupQ} {p k R t : ℕ} {ζ u v : Ω}

lemma escape (w : Witness G R p k u v ζ t)
    (hu : budget G R (p^(k+1)) (u^t) < bill G R (p^(k+1)) u)
    (hv : budget G R (p^(k+1)) (u^t) < bill G R (p^(k+1)) v) :
    splitCase G R p k u v := by
  have he : ¬ IsCyclic (ZMod (p^(k+1)))ˣ :=
    fun h => w.small_of_cyclic.elim hu.not_ge hv.not_ge
  have hp : p = 2 := by
    by_contra h
    exact he (ZMod.isCyclic_units_of_prime_pow _ w.hp h _)
  subst p
  cases k with
  | zero => exact False.elim (he ZMod.isCyclic_units_two)
  | succ k =>
    have hk : 2 ≤ k+1 := by
      cases k with
      | zero => exact False.elim (he ZMod.isCyclic_units_four)
      | succ k => omega
    have hb := w.dyadic hu hv
    have ha := w.paid (dvd_pow_self 2 (Nat.succ_ne_zero _))
    refine ⟨rfl,hk,w.cap_unequal hu,?_,?_⟩
    · have h := ha.1 hb.1
      rw [pow_succ',Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at h
      exact h
    · have h := ha.2 hb.2
      rw [pow_succ',Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at h
      exact h

lemma place (w : Witness G R p k u v ζ t) :
    earn G R p k u ∨ earn G R p k v ∨ splitCase G R p k u v := by
  by_cases a : enriched G p u
  · by_cases b : enriched G p v
    · rcases le_or_gt (bill G R (p^(k+1)) u) (budget G R (p^(k+1)) (u^t)) with h|h
      · exact Or.inl (Or.inl ⟨a,w.single.1 h⟩)
      rcases le_or_gt (bill G R (p^(k+1)) v) (budget G R (p^(k+1)) (u^t)) with i|i
      · exact Or.inr (Or.inl (Or.inl ⟨b,w.single.2 i⟩))
      exact Or.inr (Or.inr (w.escape h i))
    exact Or.inl (Or.inl ⟨a,w.single.1 (w.other_left b)⟩)
  by_cases b : enriched G p v
  · exact Or.inr (Or.inl (Or.inl ⟨b,w.single.2 (w.other_right a)⟩))
  exact Or.inl (Or.inr (w.extra a b))

end Witness

end FrobDef
