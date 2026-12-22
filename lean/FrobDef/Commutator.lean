import FrobDef.Shifts

/-!
The commutator of two stabilizer lifts fixes the common power and every root of unity.
Its translation detects the product of the two multiplier differences.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {n R : ℕ} {x y ζ : Ω} {G : GroupQ} {σ τ : Γ}

def cross (σ τ : Γ) := (σ * τ) * (τ * σ)⁻¹

lemma cross_apply (σ τ : Γ) (x : Ω) : cross σ τ (τ (σ x)) = σ (τ x) := by
  change ((σ * τ) * (τ * σ)⁻¹) ((τ * σ) x) = _
  rw [← AlgEquiv.mul_apply,mul_assoc,inv_mul_cancel,mul_one]
  rfl

lemma cross_level (hn : 0 < n) (σ τ : Γ) : cross σ τ ∈ level n := by
  refine mem_level.mpr fun z hz => ?_
  let w := (τ * σ).symm z
  have hw : w ^ n = 1 := by unfold w; rw [← map_pow,hz,map_one]
  have hh : τ (σ w) = z := (τ * σ).apply_symm_apply z
  exact congrArg (cross σ τ) hh.symm |>.trans
    ((cross_apply σ τ w).trans ((commutes_at hn hw σ τ).trans hh))

def correction (ζ : Ω) (σ τ : Γ) := σ (step ζ τ) / step ζ τ

lemma correction_symm (hn : 0 < n) (hz : IsPrimitiveRoot ζ n) (σ τ : Γ) :
    correction ζ σ τ = correction ζ τ σ := by
  simp only [correction,step,map_div₀,commutes_at hn hz.pow_eq_one σ τ]
  have h := hz.ne_zero hn.ne'
  have a := (map_ne_zero_iff σ σ.injective).mpr h
  have b := (map_ne_zero_iff τ τ.injective).mpr h
  field_simp

lemma correction_torsion (hn : 0 < n) (hz : IsPrimitiveRoot ζ n) (σ τ : Γ) :
    correction ζ σ τ ^ n = 1 := by
  rw [correction,div_pow,← map_pow,step_torsion hn hz,map_one,div_one]

lemma unrestricted (hn : 0 < n) (hr : 0 < R) (hz : IsPrimitiveRoot ζ n)
    (hx : x ≠ 0) (e : x = ζ * y)
    (hs : σ ∈ fixes x ⊓ G) (ht : τ ∈ fixes y ⊓ G) :
    correction ζ σ τ ^ budget G R n x = 1 := by
  have hc : cross σ τ ∈ slice (slice G R) n :=
    ⟨cross_level hn _ _,cross_level hr _ _,G.mul_mem (G.mul_mem hs.2 ht.2)
      (G.inv_mem (G.mul_mem ht.2 hs.2))⟩
  have ht' := shift_of_right (hz.ne_zero hn.ne') e (mem_fixes.mp ht.1)
  have hs' := mem_fixes.mp hs.1
  have h := cross_apply σ τ x
  rw [hs',ht',map_mul,mem_level.mp (cross_level hn σ τ) _
    (step_torsion hn hz τ),map_mul,hs'] at h
  have he : step x (cross σ τ) = correction ζ σ τ := by
    rw [step,correction,div_eq_div_iff hx (step_ne (hz.ne_zero hn.ne') τ),mul_comm]
    exact h
  rw [← he]
  exact budget_step hx hc (he.symm ▸ correction_torsion hn hz σ τ)

end FrobDef
