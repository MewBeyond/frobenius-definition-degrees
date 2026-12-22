import FrobDef.InverseBound

/-!
A finite norm and congruence test for the exceptional small primes. The two power
equalities are on conjugates of a single Weil number.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
namespace BaseField

variable {F : BaseField} {S : Finset ℕ} {l m R t M : ℕ} {J : Family}
    {A : Multiset Ω} {x y ζ : Ω}

def Motion (l : ℕ) (x : Ω) := ∃ y ∈ block ⊤ x, x^(2*l) = y^(2*l) ∧ x^2 ≠ y^2

def Test (F : BaseField) (J : Family) (l : ℕ) (x : Ω) :=
  Weil F.q x ∧ fixes x = level l ∧ F.IndexOK x 1 ∧
    F.Matches J (block ⊤ x).val ∧ Motion l x

def Eligible (F : BaseField) (J : Family) (l : ℕ) := ∃ x : Ω, F.Test J l x

def demand (F : BaseField) (J : Family) (l : ℕ) :=
  if F.Eligible J l then l.totient else 2*l.totient

def adjustedCost (F : BaseField) (J : Family) (M : ℕ) :=
  ∑ l ∈ M.primeFactors, F.demand J l / 2

lemma demand_le (F : BaseField) (J : Family) (l : ℕ) : F.demand J l ≤ 2*l.totient := by
  rw [demand]; split <;> omega

theorem finite_test [Fact l.Prime] (hz : IsPrimitiveRoot ζ l) :
    F.Eligible J l ↔ ∃ a : ZMod l → ℤ, squares a < 2*(F.q : ℤ) ∧
      F.Test J l (∑ i, (a i : Ω) * ζ^i.val) := by
  constructor
  · rintro ⟨x,hx⟩
    have hp : l.Prime := Fact.out
    obtain ⟨a,ha⟩ := as_sum hp hz hx.2.1.ge hx.1.integral
    obtain ⟨b,hb⟩ := strict_row (expansion_flat hz hx.1 ha) F.hq
    exact ⟨_,hb,by rw [← remove_common hp hz ha b]; exact hx⟩
  rintro ⟨a,_,ha⟩
  exact ⟨_,ha⟩

lemma sub_matches (ha : F.Matches J A) {B : Multiset Ω}
    (hs : ∀ y ∈ B, y ∈ A) : F.Matches J B := by
  cases J with
  | all => trivial
  | ordinary => exact fun y hy => ha y (hs y hy)
  | supersingular =>
    obtain ⟨n,hn,he⟩ := ha
    exact ⟨n,hn,fun y hy => he y (hs y hy)⟩

lemma conjugate_matches (ha : Sound F.q A) (hJ : F.Matches J A) (hx : x ∈ A) :
    F.Matches J (block ⊤ x).val := by
  exact sub_matches hJ fun y hy => Multiset.mem_toFinset.mp
    (ha.stable x (Multiset.mem_toFinset.mpr hx) (show y ∈ block ⊤ x from hy))

lemma Motion.visible (h : Motion l x) (hl : l.Prime) (hx : x ≠ 0) :
    l ∣ period (block ⊤ x) := by
  obtain ⟨y,hy,he,hd⟩ := h
  have hz := clean_block ⊤ hx y hy
  have eq : (x/y)^(2*l) = 1 := by rw [div_pow,he,div_self (pow_ne_zero _ hz)]
  have ht := isOfFinOrder_iff_pow_eq_one.mpr ⟨_,Nat.mul_pos (by decide) hl.pos,eq⟩
  have hu : orderOf ((x/y)^2) ∣ l := orderOf_dvd_iff_pow_eq_one.mpr (by rw [← pow_mul,eq])
  have hn : orderOf ((x/y)^2) ≠ 1 := by
    intro h₀
    have h₁ := pow_orderOf_eq_one ((x/y)^2)
    rw [h₀,pow_one,div_pow,div_eq_one_iff_eq (pow_ne_zero _ hz)] at h₁
    exact hd h₁
  have ht' := ratio_dvd (mem_self _ _) hy
  rw [finite_eq ht] at ht'
  exact (dvd_of_eq ((Nat.dvd_prime hl).mp hu |>.resolve_left hn).symm).trans
    ((orderOf_pow_dvd 2).trans ht')

end BaseField

end FrobDef
