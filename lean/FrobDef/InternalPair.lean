import FrobDef.CyclotomicTest

/-!
If a stabilizer on the other side moves the primary ratio, it exhibits an internal
torsion pair on the cyclotomic side.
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

lemma motion_of_power (hp : l.Prime) (h5 : 5 ≤ l) (hx : Fixed l x)
    (hy : y ∈ block ⊤ x) (hx0 : x ≠ 0)
    (hm : ((x/y)^t)^l = 1) (he : (x/y)^t ≠ 1) : Motion l x := by
  have hy0 := clean_block ⊤ hx0 y hy
  have hf : IsOfFinOrder (x/y) :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,hp.pos,hm⟩).of_pow
      (by rintro rfl; exact he (pow_zero _))
  have hd := no_extra (Nat.mul_pos (by decide : 0 < 2) hp.pos) (dvd_mul_right _ _)
    ((hx.div (hx.transport hy)).raise (dvd_mul_left _ _))
  have hv := finite_dvd.mp hd hf
  rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ hy0)] at hv
  refine ⟨y,hy,hv,fun hu => he ?_⟩
  apply pow_unique ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)) _ hm
  rw [← pow_mul,mul_comm,pow_mul,div_pow,hu,div_self (pow_ne_zero _ hy0),one_pow]

lemma external_or_internal (hp : l.Prime) (h5 : 5 ≤ l) (hx : Fixed l x)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hz : IsPrimitiveRoot ((x/y)^t) l) :
    Motion l x ∨ enriched ⊤ l y := by
  by_cases hm : Motion l x
  · exact Or.inl hm
  right
  rw [enriched,inf_eq_left.mpr le_top,level_eq hz hp.pos]
  intro σ hs
  rw [mem_fixes]
  by_contra h
  have he : (x / σ x)^t = (x/y)^t / σ ((x/y)^t) := by
    rw [map_pow,map_div₀,mem_fixes.mp hs,← div_pow]
    congr 1
    field_simp
  apply hm
  refine motion_of_power (t := t) hp h5 hx (mem_block.mpr ⟨σ,trivial,rfl⟩) hx0 ?_ ?_
  · rw [he,div_pow,← map_pow,hz.pow_eq_one,map_one,div_one]
  rw [he,ne_eq,div_eq_one_iff_eq ((map_ne_zero_iff σ σ.injective).mpr (hz.ne_zero hp.ne_zero))]
  exact Ne.symm h

lemma motion_eligible (ha : Sound F.q A) (hi : F.Consistent A)
    (hJ : F.Matches J A) (hx : x ∈ A) (h : fixes x = level l) (hc : A.count x = 1)
    (hm : Motion l x) : F.Eligible J l := by
  have ht := hi x hx
  rw [hc] at ht
  exact ⟨x,ha.weil _ hx,h,ht,conjugate_matches ha hJ hx,hm⟩

end BaseField

end FrobDef
