import FrobDef.NoExtra

/-!
Primitive ratios obtained from conjugation, inversion and elementary operations on roots
of unity.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {m n : ℕ} {x y ζ : Ω}

lemma primitive_mul (hx : IsPrimitiveRoot x m) (hy : IsPrimitiveRoot y n)
    (h : m.Coprime n) : IsPrimitiveRoot (x*y) (m*n) := by
  refine ⟨by rw [mul_pow,pow_mul,hx.pow_eq_one,mul_comm m n,pow_mul,hy.pow_eq_one,
    one_pow,one_pow,one_mul],fun a ha => ?_⟩
  rw [mul_pow] at ha
  have h₁ : (x^a)^m = 1 := by rw [← pow_mul,mul_comm,pow_mul,hx.pow_eq_one,one_pow]
  have h₂ : (y^a)^n = 1 := by rw [← pow_mul,mul_comm,pow_mul,hy.pow_eq_one,one_pow]
  have he : (x^a)^n = 1 := by
    have e := congrArg (fun t => t^n) ha
    simp only [mul_pow,h₂,mul_one,one_pow] at e
    exact e
  have h₃ := pow_unique h h₁ he
  rw [h₃,one_mul] at ha
  exact h.mul_dvd_of_dvd_of_dvd (hx.dvd_of_pow_eq_one a h₃) (hy.dvd_of_pow_eq_one a ha)

lemma primitive_minus (hz : IsPrimitiveRoot ζ n) (h : Nat.Coprime 2 n) :
    IsPrimitiveRoot (-ζ) (2*n) := by
  simpa using primitive_mul (IsPrimitiveRoot.neg_one 0 (R := Ω) (by decide)) hz h

lemma primitive_four (hz : IsPrimitiveRoot ζ 4) : IsPrimitiveRoot (-ζ) 4 := by
  have e : ζ^2 = -1 := IsPrimitiveRoot.eq_neg_one_of_two_right
    (hz.pow (by decide) (show 4 = 2*2 from rfl))
  simpa [pow_succ ζ 2,e] using hz.pow_of_coprime 3 (by decide)

lemma inverse_conj (hn : 1 < n) (hz : IsPrimitiveRoot ζ n) :
    ∃ σ : Γ, σ ζ = ζ⁻¹ := by
  have h0 := hz.ne_zero (by omega)
  obtain ⟨σ,_,he⟩ := move_generator (by omega) hz (full_top n)
    ((Nat.coprime_self_sub_right (by omega : 1 ≤ n)).mpr (Nat.coprime_one_right n)).symm
  refine ⟨σ,?_⟩
  rw [he,← mul_left_inj' h0,inv_mul_cancel₀ h0,← pow_succ,Nat.sub_add_cancel hn.le,
    hz.pow_eq_one]

lemma split_ineq {H K : GroupQ} (h : H ≤ K) (he : ¬ K ≤ H) (h0 : 0 < H.index) :
    2*K.index ≤ H.index := by
  have h1 := Subgroup.relIndex_mul_index h
  have h2 : H.relIndex K ≠ 1 := mt Subgroup.relIndex_eq_one.mp he
  have h3 : H.relIndex K ≠ 0 := by
    intro z
    rw [z,zero_mul] at h1
    exact h0.ne' h1.symm
  exact (Nat.mul_le_mul_right _ (by omega : 2 ≤ H.relIndex K)).trans_eq h1

lemma same_index {H K : GroupQ} (h : H ≤ K) (he : H.index = K.index) (h0 : 0 < H.index) :
    H = K := by
  by_contra e
  have hs := split_ineq h (fun a => e (le_antisymm h a)) h0
  omega

end FrobDef
