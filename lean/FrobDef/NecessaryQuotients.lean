import FrobDef.SmallIsolated

/-!
Every quotient in a fixed dimension satisfies the field and size restrictions.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace BaseField

variable {F : BaseField} {g n r : ℕ}

lemma TracePeriod.divisors (h : F.TracePeriod r) (hd : n ∣ r) (hg : 3 ≤ g) :
    F.QuotientTable g n := by
  rcases h with ⟨rfl,h₂⟩ | ⟨rfl,h₃⟩ | ⟨rfl,ho,h₄⟩ | ⟨rfl,ho,h₆⟩
  · rcases (Nat.dvd_prime Nat.prime_two).mp hd with H|H
    · exact Or.inl H
    exact Or.inr (Or.inl (Or.inl ⟨H,h₂⟩))
  · rcases (Nat.dvd_prime Nat.prime_three).mp hd with H|H
    · exact Or.inl H
    exact Or.inr (Or.inl (Or.inr (Or.inl ⟨H,h₃⟩)))
  · have hn := Nat.le_of_dvd (by decide : 0 < 4) hd
    have he : n = 1 ∨ n = 2 ∨ n = 4 := by
      revert hd
      interval_cases n <;> decide
    rcases he with H|H|H
    · exact Or.inl H
    · exact Or.inr (Or.inl (Or.inl ⟨H,.inl ho⟩))
    exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨H,ho,h₄⟩))))
  have hn := Nat.le_of_dvd (by decide : 0 < 6) hd
  have he : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 6 := by
    revert hd
    interval_cases n <;> decide
  rcases he with H|H|H|H
  · exact Or.inl H
  · exact Or.inr (Or.inl (Or.inl ⟨H,.inl ho⟩))
  · exact Or.inr (Or.inr ⟨H,ho,h₆,hg⟩)
  exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨H,ho,h₆⟩))))

theorem quotient_necessary {A : Multiset Ω} (a : Sound F.q A)
    (i : F.Consistent A) (hs : A.card = 2*g) (hd : A.prod = (F.q:Ω)^g) :
    F.QuotientTable g (dEnd A / dNS F.q A) := by
  rcases isolated_or_equal a with he|⟨x,h⟩
  · exact Or.inl (by rw [he,Nat.div_self (by exact span_pos _)])
  have ht := h.trace_period a i
  rcases le_or_gt 3 g with hg|hg
  · exact ht.divisors (h.ratio_dvd a) hg
  rw [h.formula a,h.low_dimension a hs hd (by omega),Nat.lcm_one_left,Nat.div_one]
  exact Or.inr (Or.inl ht)

end BaseField

end FrobDef
