import FrobDef.Pieces

/-!
Two pieces realize the dyadic price. Squaring the argument and taking its sum with its
inverse both save a factor of two in orbit size.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical

variable {M n : ℕ} {ζ : Ω}

lemma pair_right (hn : 2 < n) (hz : IsPrimitiveRoot ζ n) :
    2*degree (ζ+ζ⁻¹) ≤ n.totient := by
  have h : Fixed n (ζ+ζ⁻¹) := by
    intro σ hs
    rw [mem_fixes,map_add,map_inv₀,mem_level.mp hs _ hz.pow_eq_one]
  have hn' : 0 < n := by omega
  rw [← level_index hn']
  apply split_ineq h _ (by rw [level_index hn']; exact Nat.totient_pos.mpr hn')
  intro e
  obtain ⟨σ,hs⟩ := inverse_conj (by omega) hz
  have he : σ ∈ fixes (ζ+ζ⁻¹) := by
    rw [mem_fixes,map_add,map_inv₀,hs,inv_inv,add_comm]
  have he' := mem_level.mp (e he) _ hz.pow_eq_one
  have h₂ : ζ^2 = 1 := by
    rw [sq,show ζ*ζ = ζ⁻¹*ζ from congrArg (· * ζ) (he'.symm.trans hs),
      inv_mul_cancel₀ (hz.ne_zero hn'.ne')]
  exact hn.not_ge (Nat.le_of_dvd (by decide) (hz.dvd_of_pow_eq_one _ h₂))

lemma pair_left (k : ℕ) (hz : IsPrimitiveRoot ζ (2^(k+2))) :
    2*degree (1+ζ^2) ≤ (2^(k+2)).totient := by
  have h : Fixed (2^(k+1)) (1+ζ^2) := by
    intro σ hs
    rw [mem_fixes,map_add,map_one,mem_level.mp hs _
      (by rw [← pow_mul,← pow_succ',hz.pow_eq_one])]
  refine (Nat.mul_le_mul_left 2 (h.degree_bound (by positivity))).trans ?_
  rw [Nat.totient_prime_pow_succ Nat.prime_two,
    Nat.totient_prime_pow_succ Nat.prime_two,← mul_assoc,← pow_succ']

lemma pair_piece (k : ℕ) (hn : 4 < 2^(k+2)) (hd : 2^(k+2) ∣ M) :
    ∃ S, Piece M (2^(k+2)).totient (2^(k+2)) S := by
  obtain ⟨ζ,hz⟩ := primitive (by omega : 0 < 2^(k+2))
  let x := 1+ζ^2
  let y := ζ+ζ⁻¹
  have h0 := hz.ne_zero (by omega)
  have hx : x ≠ 0 := by
    intro h
    have hs : ζ^2 = -1 := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)
    have h4 : ζ^4 = 1 := by rw [show 4 = 2*2 from rfl,pow_mul,hs]; norm_num
    exact hn.not_ge (Nat.le_of_dvd (by decide) (hz.dvd_of_pow_eq_one _ h4))
  have he : x = ζ*y := by unfold x y; rw [mul_add,mul_inv_cancel₀ h0,sq,add_comm]
  have hy : y ≠ 0 := by intro h; rw [he,h,mul_zero] at hx; exact hx rfl
  have hf : Fixed M ζ := (fixed_root hz.pow_eq_one).raise hd
  have ha : Fixed M x := by
    intro σ hs
    rw [mem_fixes]; unfold x; rw [map_add,map_one,map_pow,mem_fixes.mp (hf hs)]
  have hb : Fixed M y := by
    intro σ hs
    rw [mem_fixes]; unfold y; rw [map_add,map_inv₀,mem_fixes.mp (hf hs)]
  refine ⟨block ⊤ x ∪ block ⊤ y,(stable_block _ _).union (stable_block _ _),
    (clean_block _ hx).union (clean_block _ hy),⟨x,mem_union_left _ (mem_self _ _)⟩,
    ?_,fun z h => (mem_union.mp h).elim ha.transport hb.transport,
    fun h => False.elim (h ((dvd_pow_self 2 (Nat.succ_ne_zero _)).trans hd)),?_⟩
  · refine (card_union_le _ _).trans ?_
    rw [block_size,block_size]
    have hi : 2*degree x ≤ (2^(k+2)).totient := pair_left k hz
    have hj : 2*degree y ≤ (2^(k+2)).totient := pair_right (by omega) hz
    omega
  · have hr := ratio_dvd (mem_union_left (block ⊤ y) (mem_self ⊤ x))
      (mem_union_right (block ⊤ x) (mem_self ⊤ y))
    have hxy : x/y = ζ := (div_eq_iff hy).mpr he
    rwa [hxy,finite_primitive (by omega) hz] at hr

end FrobDef
