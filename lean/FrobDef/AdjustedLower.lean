import FrobDef.SharedPrice

/-!
The support is squarefree. Where only one endpoint contains the prime roots of unity, an
unpaid cost forces a conjugate pair test.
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

lemma adjusted_row (ha : Sound F.q A) (hi : F.Consistent A) (hJ : F.Matches J A)
    (s : Primes S) (hl : l ∈ S) (h5 : 5 ≤ l) (hd : l ∣ dEnd A) :
    Row ⊤ (radical S) 2 (volume A) l (reps ⊤ A.toFinset) (F.demand J l) := by
  have hp := s _ hl
  rw [end_period] at hd
  obtain ⟨u,hu,v,hv,hf,he⟩ := locate hp (by decide : 0 < 1) (by simpa using hd)
  have hu' := Multiset.mem_toFinset.mp hu
  have hv' := Multiset.mem_toFinset.mp hv
  rw [pow_one] at he
  let t := orderOf (u/v) / l
  have hz : IsPrimitiveRoot ((u/v)^t) l :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_pow_orderOf_div (orderOf_pos_iff.mpr hf).ne' he)
  by_cases ea : enriched ⊤ l u
  · exact one_side ha hi hJ hu' hv' hp h5 (radical_dvd hl) ea hz
  by_cases eb : enriched ⊤ l v
  · apply one_side (t := t) ha hi hJ hv' hu' hp h5 (radical_dvd hl) eb
    rw [← inv_div,inv_pow]
    exact hz.inv
  have hw : Witness ⊤ (radical S) l 0 u v ((u/v)^t) t := by
    refine ⟨hp,radical_pos s,price_over (k := fun _ => 0) s (full_top _) hl,
      by simpa using hz,pow_ne_zero _ (ha.nz hu'),?_⟩
    rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ (ha.nz hv'))]
  have hc := covered_plain (J := .ordinary) hp h5 ha hu' (radical_pos s) (by
    simpa using hw.extra ea eb)
  refine reduce_demand hc ?_
  rw [amount,if_neg (fun h => h.2.1 rfl)]
  apply demand_le

lemma demand_even (F : BaseField) (J : Family) (h5 : 5 ≤ l) : 2 ∣ F.demand J l := by
  rw [demand]
  split
  · exact even_iff_two_dvd.mp (Nat.totient_even (by omega))
  exact dvd_mul_right _ _

theorem adjusted_lower (ha : Sound F.q A) (hi : F.Consistent A) (hJ : F.Matches J A)
    (h : F.PureTarget M) (hd : M ∣ dEnd A)
    {g : ℕ} (hg : A.card = 2*g) : F.adjustedCost J M ≤ g := by
  have he := spectrum_sum ha (primes_of M) (radical_pos (primes_of M))
    (fun l hl => adjusted_row ha hi hJ (primes_of M) hl (h.2 l hl).1
      ((Nat.mem_primeFactors.mp hl).2.1.trans hd))
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [adjustedCost,mul_sum,← hg,sum_congr rfl (fun l hl =>
    Nat.mul_div_cancel' (F.demand_even J (h.2 l hl).1))]
  exact he

end BaseField

end FrobDef
