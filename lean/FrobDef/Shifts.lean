import FrobDef.Multiplier

/-!
Translational divisibility from equal multipliers and commutators. The lifts for the
second argument can move every auxiliary radical.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {n R t d : ℕ} {x y ζ : Ω} {G : GroupQ} {σ τ : Γ}

def slice (G : GroupQ) (R : ℕ) := level R ⊓ G

def budget (G : GroupQ) (R n : ℕ) (x : Ω) :=
  Nat.gcd n (width (slice (slice G R) n) x)

lemma fixes_over (hn : 0 < n) (hz : IsPrimitiveRoot ζ n)
    (e : x = ζ * y) {B : GroupQ} (hb : B ≤ level n) :
    fixes x ⊓ B = fixes y ⊓ B := by
  ext σ
  by_cases hs : σ ∈ B
  · simp only [Subgroup.mem_inf,mem_fixes,e,map_mul,
      show σ ζ = ζ from mem_fixes.mp ((level_eq hz hn) ▸ hb hs),
      mul_right_inj' (hz.ne_zero hn.ne')]
  · simp [hs]

lemma budget_pos (G : GroupQ) (R : ℕ) (hn : 0 < n) (x : Ω) :
    0 < budget G R n x := Nat.gcd_pos_of_pos_left _ hn

lemma budget_bound {u v : Ω} (hn : 0 < n) (hz : IsPrimitiveRoot ζ n)
    (e : u^t = ζ * v^t) (G : GroupQ) (R : ℕ) :
    budget G R n (u^t) ∣ width (slice (slice G R) n) u ∧
    budget G R n (u^t) ∣ width (slice (slice G R) n) v := by
  refine ⟨(Nat.gcd_dvd_right _ _).trans (width_pow _ _ _),?_⟩
  unfold budget
  rw [show width (slice (slice G R) n) (u^t) = width (slice (slice G R) n) (v^t) by
    rw [width,width,← Subgroup.inf_relIndex_right,
      fixes_over hn hz e (show slice (slice G R) n ≤ level n from inf_le_left),
      Subgroup.inf_relIndex_right]]
  exact (Nat.gcd_dvd_right _ _).trans (width_pow _ _ _)

lemma budget_step (hx : x ≠ 0) (hs : σ ∈ slice (slice G R) n)
    (he : step x σ ^ n = 1) : step x σ ^ budget G R n x = 1 :=
  pow_supplies (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one he)
    (orderOf_dvd_of_pow_eq_one (shift_exponent hx inf_le_left hs he))) (pow_orderOf_eq_one _)

lemma step_torsion (hn : 0 < n) (hz : IsPrimitiveRoot ζ n) (τ : Γ) :
    step ζ τ ^ n = 1 :=
  step_pow (hz.ne_zero hn.ne') (by rw [mem_fixes,hz.pow_eq_one,map_one])

lemma shift_of_right (hζ : ζ ≠ 0) (e : x = ζ * y) (ht : τ y = y) :
    τ x = step ζ τ * x := by
  rw [e,map_mul,ht,← mul_assoc,step_self hζ]

lemma equal_shift [NeZero n] (hz : IsPrimitiveRoot ζ n) (hx : x ≠ 0)
    (e : x = ζ * y) (hs : σ ∈ fixes x ⊓ slice G R) (ht : τ ∈ fixes y ⊓ slice G R)
    (hc : hz.autToPow ℚ σ = hz.autToPow ℚ τ) :
    step ζ τ ^ budget G R n x = 1 := by
  have h : τ * σ⁻¹ ∈ slice (slice G R) n := by
    refine ⟨?_,(slice G R).mul_mem ht.2 ((slice G R).inv_mem hs.2)⟩
    change τ * σ⁻¹ ∈ level n
    rw [← multiplier_ker hz,MonoidHom.mem_ker,map_mul,map_inv,hc,mul_inv_cancel]
  have he : step x (τ * σ⁻¹) = step ζ τ := by
    change τ (σ.symm x) / x = _
    rw [show σ.symm x = x by exact σ.symm_apply_eq.mpr (mem_fixes.mp hs.1).symm,
      shift_of_right (hz.ne_zero (NeZero.ne n)) e (mem_fixes.mp ht.1),mul_div_cancel_right₀ _ hx]
  rw [← he]
  exact budget_step hx h (he.symm ▸ step_torsion (NeZero.pos n) hz τ)

end FrobDef
