import FrobDef.AffinePlanes

/-!
A vanishing prime cyclotomic sum has constant rational coefficients. Distinct signed
planar sets therefore give distinct values.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
namespace Singer

variable {F : BaseField} {l q : ℕ} [NeZero l] {S T : Finset (ZMod l)}
    {ζ x : Ω}

lemma vanishing_sum (hp : l.Prime) (hz : IsPrimitiveRoot ζ l)
    {a : ZMod l → ℤ} (h : polyLift a ζ = 0) (j : ZMod l) :
    (l:ℤ) * a j = ∑ i, a i := by
  have h0 (k : ZMod l) (hk : k ≠ 0) : spectrumAt ζ a k = 0 := by
    have hn : ¬ l ∣ k.val := fun he => (ZMod.val_lt k).not_ge
      (Nat.le_of_dvd (Nat.pos_of_ne_zero ((ZMod.val_ne_zero k).mpr hk)) he)
    obtain ⟨σ,_,hσ⟩ := move_generator hp.pos hz (full_top _) (hp.coprime_iff_not_dvd.mpr hn).symm
    have he : Expansion ζ a 0 := h.symm
    rw [← frequency_image hz he hσ,map_zero]
  apply Int.cast_injective (α := Ω)
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_sum,← inversion hz (fun i => (a i:Ω)) j]
  rw [sum_eq_single (0 : ZMod l)]
  · simp [transform]
  · intro k _ hk
    rw [show transform ζ (fun i => (a i:Ω)) k = 0 from h0 k hk,zero_mul]
  simp

lemma sum_indicator (S : Finset (ZMod l)) : ∑ i, indicator S i = (S.card : ℤ) := by
  simp [indicator]

lemma signed_distinct (he : l = F.q^2+F.q+1) (hp : l.Prime)
    (hz : IsPrimitiveRoot ζ l) (hs : Planar F.q S) (ht : Planar F.q T) :
    value S ζ ≠ -value T ζ := by
  intro h
  have hv : polyLift (fun i => indicator S i + indicator T i) ζ = 0 := by
    simp only [polyLift,Int.cast_add,add_mul,sum_add_distrib]
    rw [value_eq,value_eq] at h
    exact eq_neg_iff_add_eq_zero.mp h
  have hm := vanishing_sum hp hz hv 0
  rw [sum_add_distrib,sum_indicator,sum_indicator,hs.1,ht.1] at hm
  have hn : (l:ℤ) ∣ ((F.q+1 : ℕ):ℤ) + ((F.q+1 : ℕ):ℤ) := ⟨_,hm.symm⟩
  have hi := Int.le_of_dvd (by omega) hn
  have hl : 2*(F.q+1) < l := by nlinarith [F.q_two]
  omega

lemma values_injective (hp : l.Prime) (hz : IsPrimitiveRoot ζ l)
    (hc : S.card = T.card) (h : value S ζ = value T ζ) : S = T := by
  have hv : polyLift (fun i => indicator S i - indicator T i) ζ = 0 := by
    simp only [polyLift,Int.cast_sub,sub_mul,sum_sub_distrib]
    rw [value_eq,value_eq] at h
    exact sub_eq_zero.mpr h
  ext j
  have hi := vanishing_sum hp hz hv j
  rw [sum_sub_distrib,sum_indicator,sum_indicator,hc,sub_self] at hi
  have hb := sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left
    (by exact_mod_cast hp.ne_zero : (l:ℤ) ≠ 0))
  by_cases hs : j ∈ S <;> by_cases ht : j ∈ T <;> simp [indicator,hs,ht] at hb ⊢

end Singer

end FrobDef
