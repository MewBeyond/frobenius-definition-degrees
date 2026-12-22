import FrobDef.Cycling
import FrobDef.NoExtra

/-!
Use the integral basis theorem for prime-power cyclotomic fields in the ambient
algebraic closure.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open Polynomial

variable {p k m : ℕ} {ζ x : Ω}

lemma fixed_mem (hz : IsPrimitiveRoot ζ m) (hm : 0 < m) (hx : Fixed m x) :
    x ∈ IntermediateField.adjoin ℚ ({ζ} : Set Ω) := by
  let K := IntermediateField.adjoin ℚ ({ζ} : Set Ω)
  have he : x ∈ IntermediateField.fixedField K.fixingSubgroup := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    apply hx
    rw [level_eq hz hm,mem_fixes]
    exact (K.mem_fixingSubgroup_iff σ).mp hσ ζ (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  rwa [InfiniteGalois.fixedField_fixingSubgroup] at he

theorem integral_expansion (hp : p.Prime) (hz : IsPrimitiveRoot ζ (p^k))
    (hx : Fixed (p^k) x) (hi : IsIntegral ℤ x) :
    ∃ P : ℤ[X], aeval ζ P = x := by
  have hn := pow_pos hp.pos k
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero (p^k) := ⟨hn.ne'⟩
  let K := IntermediateField.adjoin ℚ ({ζ} : Set Ω)
  let z : K := ⟨ζ,IntermediateField.mem_adjoin_simple_self _ _⟩
  let y : K := ⟨x,fixed_mem hz hn hx⟩
  let f : K →ₐ[ℤ] Ω := K.val.restrictScalars ℤ
  have hk : IsPrimitiveRoot z (p^k) :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp (show IsPrimitiveRoot (z.val) (p^k) from hz)
  letI : IsCyclotomicExtension {p^k} ℚ K :=
    hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hy : IsIntegral ℤ y := (isIntegral_algHom_iff f f.injective).mp hi
  have he := IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton_of_prime_pow hk
  obtain ⟨a,ha⟩ := he.isIntegral_iff.mp hy
  have hb : y ∈ Algebra.adjoin ℤ ({z} : Set K) := ha ▸ a.property
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hb
  obtain ⟨P,hP⟩ := hb
  refine ⟨P,?_⟩
  change aeval (f z) P = f y
  rw [aeval_algHom_apply]; exact congrArg f hP

lemma as_sum (hp : p.Prime) (hz : IsPrimitiveRoot ζ p) (hx : Fixed p x)
    (hi : IsIntegral ℤ x) [NeZero p] :
    ∃ a : ZMod p → ℤ, x = ∑ j : ZMod p, (a j : Ω) * ζ^j.val := by
  obtain ⟨P,hP⟩ := integral_expansion (k := 1) hp (by simpa using hz)
    (by simpa using hx) hi
  let I := range (P.natDegree+1)
  let f : ℕ → ZMod p := fun i => i
  refine ⟨fun j => ∑ i ∈ I with f i = j, P.coeff i,?_⟩
  rw [← hP,aeval_eq_sum_range,← sum_fiberwise I f]
  apply sum_congr rfl
  intro j _
  rw [Int.cast_sum,sum_mul]
  refine sum_congr rfl fun i he => ?_
  have ei := (mem_filter.mp he).2
  rw [← ei,show (f i).val = i % p from ZMod.val_natCast p i,root_mod hz,zsmul_eq_mul]

end FrobDef
