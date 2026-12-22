import FrobDef.PowerOrder

/-!
If one multiplier moves the first layer, its difference from one is a unit. If both can
move that layer, the translation must have full order.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {p n k d : ℕ} {ζ : Ω} {σ τ : Γ}

lemma motion (hn : 0 < n) (hz : IsPrimitiveRoot ζ n) (σ : Γ) :
    ∃ i : ℕ, ζ^i = step ζ σ ∧
      (∀ m, m ∣ n → (σ ∈ level m ↔ m ∣ i)) ∧
      (∀ τ, correction ζ σ τ = step ζ τ ^ i) := by
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i,_,e⟩ := hz.eq_pow_of_pow_eq_one (step_torsion hn hz σ)
  have aux (z : Ω) (hh : z^n = 1) : σ z = z^i * z := by
    obtain ⟨j,_,rfl⟩ := hz.eq_pow_of_pow_eq_one hh
    rw [map_pow,← step_self (hz.ne_zero hn.ne') σ,← e,mul_pow,← pow_mul,← pow_mul,mul_comm i j]
  refine ⟨i,e,fun m hm => ?_,fun τ => ?_⟩
  · have hu := reduce_root hz hn hm
    rw [level_eq hu (Nat.pos_of_dvd_of_pos hm hn),mem_fixes,
      aux _ (pow_supplies hm hu.pow_eq_one),mul_eq_right₀
        (hu.ne_zero (Nat.pos_of_dvd_of_pos hm hn).ne')]
    exact ⟨hu.dvd_of_pow_eq_one i,fun h => pow_supplies h hu.pow_eq_one⟩
  · rw [correction,aux _ (step_torsion hn hz τ),
      mul_div_cancel_right₀ _ (step_ne (hz.ne_zero hn.ne') τ)]

lemma free_unit (hp : p.Prime) (hk : 0 < k)
    (hz : IsPrimitiveRoot ζ (p^k)) (hs : σ ∉ level p)
    (h : correction ζ σ τ ^ d = 1) : step ζ τ ^ d = 1 := by
  have hn := pow_pos hp.pos k
  obtain ⟨i,_,u,v⟩ := motion hn hz σ
  rw [v,← pow_mul] at h
  exact pow_supplies (pp_strip hp (orderOf_dvd_of_pow_eq_one (step_torsion hn hz τ))
    (mt (u p (dvd_pow_self _ hk.ne')).mpr hs)
    (orderOf_dvd_of_pow_eq_one h)) (pow_orderOf_eq_one _)

lemma free_face (hk : 2 ≤ k)
    (hz : IsPrimitiveRoot ζ (2^k)) (hs : σ ∉ level 4)
    (h : correction ζ σ τ ^ d = 1) : step ζ τ ^ (2*d) = 1 := by
  have hn : 0 < 2^k := by positivity
  obtain ⟨i,_,u,v⟩ := motion hn hz σ
  rw [v,← pow_mul] at h
  exact pow_supplies (two_strip (orderOf_dvd_of_pow_eq_one (step_torsion hn hz τ))
    (mt (u 4 (pow_dvd_pow 2 hk)).mpr hs)
    (orderOf_dvd_of_pow_eq_one h)) (pow_orderOf_eq_one _)

lemma forced_full (hp : p.Prime) (hk : 0 < k)
    (hz : IsPrimitiveRoot ζ (p^k)) (hs : σ ∉ level p) (h : step ζ σ ^ d = 1) :
    p^k ∣ d := by
  obtain ⟨i,hi,u,_⟩ := motion (pow_pos hp.pos k) hz σ
  rw [← hi,← pow_mul] at h
  exact pp_strip hp (dvd_refl _) (mt (u p (dvd_pow_self _ hk.ne')).mpr hs)
    (hz.dvd_of_pow_eq_one _ h)

end FrobDef
