import FrobDef.Tiny

/-!
Bounding all cross-ratios of the examples at once.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {m n : ℕ} {x y : Ω}

def Fixed (m : ℕ) (x : Ω) : Prop := level m ≤ fixes x

lemma Fixed.div (hx : Fixed m x) (hy : Fixed m y) : Fixed m (x/y) := by
  intro σ h
  rw [mem_fixes,map_div₀,mem_fixes.mp (hx h),mem_fixes.mp (hy h)]

lemma Fixed.pow (hx : Fixed m x) (n : ℕ) : Fixed m (x^n) :=
  le_trans hx (fixes_pow _ _)

lemma Fixed.transport (hx : Fixed m x) (h : y ∈ block ⊤ x) : Fixed m y := by
  obtain ⟨τ,_,rfl⟩ := mem_block.mp h
  intro σ hs
  have h' : τ⁻¹ * σ * τ ∈ level m := by
    simpa only [inv_inv] using (level_normal m).conj_mem σ hs τ⁻¹
  have he : τ.symm (σ (τ x)) = x := hx h'
  exact τ.symm_apply_eq.mp he

lemma Fixed.degree_bound (hm : 0 < m) (hx : Fixed m x) : degree x ≤ m.totient :=
  Nat.le_of_dvd (Nat.totient_pos.mpr hm) ((Subgroup.index_dvd_of_le hx).trans
    (dvd_of_eq (level_index hm)))

lemma fixed_root (hx : x^m = 1) : Fixed m x :=
  fun _ h => mem_level.mp h _ hx

lemma Fixed.raise (hx : Fixed m x) (h : m ∣ n) : Fixed n x :=
  (level_anti h).trans hx

lemma level_lcm (hm : 0 < m) :
    level (m.lcm n) = level m ⊓ level n := by
  apply le_antisymm (le_inf (level_anti (Nat.dvd_lcm_left _ _))
    (level_anti (Nat.dvd_lcm_right _ _)))
  intro σ h
  refine mem_level.mpr fun z hz => ?_
  by_cases h0 : z = 0
  · simp [h0]
  have hg := Nat.gcd_pos_of_pos_left n hm
  have he : m.lcm n = (m / m.gcd n) * n := by
    apply Nat.eq_of_mul_eq_mul_right hg
    rw [Nat.lcm_mul_gcd,mul_right_comm,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  have hf : m.lcm n = (n / m.gcd n) * m := by
    apply Nat.eq_of_mul_eq_mul_right hg
    rw [Nat.lcm_mul_gcd,mul_right_comm,Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),mul_comm]
  apply (div_eq_one_iff_eq h0).mp
  apply pow_unique (Nat.coprime_div_gcd_div_gcd hg)
  · rw [div_pow,← map_pow,mem_level.mp h.2 _ (by rw [← pow_mul,← he,hz]),
      div_self (pow_ne_zero _ h0)]
  · rw [div_pow,← map_pow,mem_level.mp h.1 _ (by rw [← pow_mul,← hf,hz]),
      div_self (pow_ne_zero _ h0)]

lemma even_price_rises (hm : 0 < m) (he : 2 ∣ m) (hn : 0 < n) (h : m ∣ n)
    (hle : n.totient ≤ m.totient) : n = m := by
  obtain ⟨k,rfl⟩ := h
  by_cases hk : k = 1
  · rw [hk,mul_one]
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hk
  have hh := Nat.le_of_dvd (Nat.totient_pos.mpr hn)
    (Nat.totient_dvd_of_dvd (show p*m ∣ m*k by rw [mul_comm p]; exact mul_dvd_mul_left m hd))
  have hm' := Nat.totient_pos.mpr hm
  by_cases e : p ∣ m
  · rw [Nat.totient_mul_of_prime_of_dvd hp e] at hh
    nlinarith [hp.one_lt]
  · have h2 : 2 < p := lt_of_le_of_ne hp.two_le (fun h2 => e (h2 ▸ he))
    rw [Nat.totient_mul_of_prime_of_not_dvd hp e] at hh
    nlinarith [show 1 < p-1 by omega]

lemma no_extra (hm : 0 < m) (he : 2 ∣ m) (hx : Fixed m x) : finiteOrder x ∣ m := by
  by_cases h : IsOfFinOrder x
  · rw [finite_eq h]
    have hn := orderOf_pos_iff.mpr h
    have hl : level (m.lcm (orderOf x)) = level m := by
      rw [level_lcm hm,level_eq (IsPrimitiveRoot.orderOf x) hn,inf_eq_left.mpr hx]
    have hi := Nat.lcm_pos hm hn
    have hd := even_price_rises hm he hi (Nat.dvd_lcm_left _ _)
      (by rw [← level_index hi,hl,level_index hm])
    exact (Nat.dvd_lcm_right _ _).trans (dvd_of_eq hd)
  · exact finite_dvd.mpr (fun a => False.elim (h a))

lemma no_extra_period {S : Finset Ω} (hm : 0 < m) (he : 2 ∣ m)
    (h : ∀ x ∈ S, Fixed m x) : period S ∣ m :=
  period_dvd.mpr fun x hx y hy => no_extra hm he ((h x hx).div (h y hy))

end FrobDef
