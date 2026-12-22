import FrobDef.Defect

/-!
The cyclotomic character has all unit values. In the dyadic case the subgroup fixing the
fourth roots is cyclic and has index two at the levels in question.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {G : GroupQ} {n a : ℕ} {ζ : Ω}

lemma all_multipliers [NeZero n] (hz : IsPrimitiveRoot ζ n) (hg : Full G n) :
    G.map (hz.autToPow ℚ) = ⊤ := by
  rw [← Subgroup.card_eq_iff_eq_top,multiplier_card,hg.price (NeZero.pos n),
    Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]

lemma root_mod (hz : IsPrimitiveRoot ζ n) (a : ℕ) : ζ^(a%n) = ζ^a := by
  simpa only [← hz.eq_orderOf] using pow_mod_orderOf ζ a

lemma move_generator (hn : 0 < n) (hz : IsPrimitiveRoot ζ n) (hg : Full G n)
    (ha : a.Coprime n) : ∃ σ ∈ G, σ ζ = ζ^a := by
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨σ,hs,hc⟩ := Subgroup.mem_map.mp (show ZMod.unitOfCoprime a ha ∈
    G.map (hz.autToPow ℚ) by rw [all_multipliers hz hg]; trivial)
  refine ⟨σ,hs,?_⟩
  rw [← hz.autToPow_spec ℚ σ,hc,ZMod.coe_unitOfCoprime,ZMod.val_natCast]
  exact root_mod hz a

lemma unit_card (hn : 0 < n) : Nat.card (ZMod n)ˣ = n.totient := by
  haveI : NeZero n := ⟨hn.ne'⟩
  rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]

lemma dyadic_cyclic (k : ℕ) (hz : IsPrimitiveRoot ζ (2^(k+2))) :
    IsCyclic ((level 4).map (hz.autToPow ℚ)) ∧
      ((level 4).map (hz.autToPow ℚ)).index = 2 := by
  let n := 2^(k+2)
  have hn : 0 < n := by unfold n; positivity
  let H := (level 4).map (hz.autToPow ℚ)
  have ht : n.totient = 2^k * 2 := by
    dsimp [n]
    rw [Nat.totient_prime_pow_succ Nat.prime_two,pow_succ]
    norm_num
  have hi : (level 4).index = 2 := by
    rw [level_index (by decide)]
    decide
  have he : Nat.card H = 2^k := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    rw [← ht,← level_index hn,show Nat.card H = _ from multiplier_card hz (level 4),
      ← Subgroup.relIndex_mul_index (level_anti (show 4 ∣ n from pow_dvd_pow 2 (Nat.le_add_left 2 k))),hi]
  have ha : Nat.Coprime 5 n := Nat.Coprime.pow_right _ (by decide : Nat.Coprime 5 2)
  obtain ⟨σ,hs,hc⟩ := Subgroup.mem_map.mp (show ZMod.unitOfCoprime 5 ha ∈
      (⊤ : GroupQ).map (hz.autToPow ℚ) by rw [all_multipliers hz (full_top _)]; trivial)
  have h5 : σ ∈ level 4 := by
    refine mem_level.mpr fun z h => ?_
    obtain ⟨j,_,rfl⟩ := hz.eq_pow_of_pow_eq_one
      (pow_supplies (show 4 ∣ 2^(k+2) from pow_dvd_pow 2 (Nat.le_add_left 2 k)) h)
    rw [map_pow,← hz.autToPow_spec ℚ σ,hc,ZMod.coe_unitOfCoprime,ZMod.val_natCast,
      root_mod hz,← pow_mul,mul_comm,pow_mul]
    rw [show 5 = 4+1 by rfl,pow_succ,h,one_mul]
  constructor
  · let u : H := ⟨_,σ,h5,rfl⟩
    apply isCyclic_of_orderOf_eq_card u
    rw [← Subgroup.orderOf_coe u,he,show u.val = _ from hc,
      ← orderOf_units,ZMod.coe_unitOfCoprime]
    norm_num
    exact ZMod.orderOf_five k
  · apply Nat.eq_of_mul_eq_mul_left (show 0 < Nat.card H by rw [he]; positivity)
    rw [Subgroup.card_mul_index,unit_card hn,ht,he]

end FrobDef
