import FrobDef.AllSquarefree

/-!
Identify the finite test with the congruence rule in the large-prime and supersingular
ranges.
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

lemma eligible_discount (hp : l.Prime) (h5 : 5 ≤ l) (hn : F.p ≠ l)
    (hd : F.Discount J l) : F.Eligible J l := by
  obtain ⟨ζ,hz⟩ := primitive hp.pos
  have hw := F.scale_weil hd.1 hp.pos hz
  have he := F.scale_orbit hp.pos hz (mem_self _ _)
  refine ⟨_,hw,he,Geometry.minimal_index (k := 0) hp h5 hn hd (by simpa using hz),?_,?_⟩
  · cases J with
    | all => trivial
    | ordinary => exact False.elim (hd.2.1 rfl)
    | supersingular =>
      refine ⟨l,hp.pos,fun y hy => ?_⟩
      have hy' : y ∈ block ⊤ (F.scale*ζ) := hy
      obtain ⟨σ,_,rfl⟩ := mem_block.mp hy'
      rw [← map_pow,mul_pow,pow_mul,F.scale_sq hd.1,mul_comm 2 l,pow_mul ζ,
        hz.pow_eq_one,one_pow,mul_one,map_pow,map_natCast]
  obtain ⟨σ,_,hσ⟩ := move_generator hp.pos hz (full_top _)
    ((Nat.coprime_primes Nat.prime_two hp).mpr (show 2 ≠ l by omega))
  have hy : F.scale*ζ^2 ∈ block ⊤ (F.scale*ζ) :=
    mem_block.mpr ⟨σ,trivial,by rw [map_mul,F.scale_fixed,hσ]⟩
  have hr : F.scale*ζ/(F.scale*ζ^2) = ζ⁻¹ := by
    rw [← inv_div,Geometry.ratio_scaled (hz.ne_zero hp.ne_zero)]
  apply motion_of_power (t := 1) hp h5 he.ge hy hw.nz
  · rw [pow_one,hr,hz.inv.pow_eq_one]
  rw [pow_one,hr]; exact hz.inv.ne_one hp.one_lt

lemma test_iff (hp : l.Prime) (h5 : 5 ≤ l) (hn : F.p ≠ l)
    (hu : F.threshold < l ∨ J = .supersingular) :
    F.Eligible J l ↔ F.Discount J l := by
  refine ⟨?_,eligible_discount hp h5 hn⟩
  rintro ⟨x,hw,hx,hi,hJ,_⟩
  have hv : x ∈ (block ⊤ x).val := mem_self _ _
  have h : Marked F.q x := by
    rcases hu with h|rfl
    · exact rigid_mark hp hn hw hx.ge h
    obtain ⟨n,hn',he⟩ := hJ
    apply isOfFinOrder_iff_pow_eq_one.mpr
    exact ⟨n,hn',by
      rw [angle,div_pow,← pow_mul,he x hv,div_self (pow_ne_zero _ F.nonzero)]⟩
  refine ⟨fixed_marked_even (k := 1) F.hp hp hn (by simpa [Fixed] using hx.ge) h,
    F.no_ordinary hJ hv hw.nz h,?_⟩
  obtain ⟨ζ,hz⟩ := primitive hp.pos
  have he := F.forced_even hw.nz h hi
  rw [← local_degree F.place F.hp ((Nat.coprime_primes F.hp hp).mpr hn) hp.pos hz,
    width,← level_eq hz hp.pos,← hx]
  exact he

end BaseField

end FrobDef
