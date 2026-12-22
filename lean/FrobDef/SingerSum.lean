import FrobDef.SingerDifference
import FrobDef.SpectralFlat

/-!
Lift a perfect binary autocorrelation to a Weil number in characteristic zero.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
namespace Singer

variable {F : BaseField} {l q : ℕ} {K : Type} [Field K] {z c u v : K}
    {ζ x : Ω}

variable [NeZero l]

def liftSum (l q : ℕ) [NeZero l] (u : K) (ζ : Ω) := ∑ j : ZMod l, (word l q u j : Ω)*ζ^j.val

def polyLift (v : ZMod l → ℤ) (ζ : Ω) := ∑ j, (v j : Ω)*ζ^j.val

lemma fixed (v : ZMod l → ℤ) (hz : IsPrimitiveRoot ζ l) : Fixed l (polyLift v ζ) := by
  intro σ h
  rw [mem_fixes,polyLift,map_sum]
  exact sum_congr rfl fun i _ => by
    rw [map_mul,map_intCast,map_pow,mem_level.mp h _ hz.pow_eq_one]

lemma integral (v : ZMod l → ℤ) (hz : IsPrimitiveRoot ζ l) :
    IsIntegral ℤ (polyLift v ζ) := by
  apply IsIntegral.sum
  intro i _
  have hi : IsIntegral ℤ (v i : Ω) := by
    simpa using (isIntegral_algebraMap (A := Ω) (R := ℤ) (x := v i))
  exact hi.mul ((hz.isIntegral (NeZero.pos l)).pow _)

def Perfect (q : ℕ) (v : ZMod l → ℤ) :=
  ∀ j, corr v j = 1 + if j = 0 then (q:ℤ) else 0

lemma character_norm (hp : l.Prime) (hz : IsPrimitiveRoot ζ l)
    {v : ZMod l → ℤ} (hc : Perfect q v) :
    spectrumAt ζ v 1 * spectrumAt ζ v (-1) = q := by
  letI : Fact l.Prime := ⟨hp⟩
  rw [← correlation_transform hz,transform]
  have h (j : ZMod l) : (corr v j : Ω) = 1 + if j = 0 then (q:Ω) else 0 := by
    rw [hc j]
    push_cast
    rfl
  have ho : ∑ j : ZMod l, wave ζ j = 0 := by
    simpa using orthogonality hz (1:ZMod l)
  simp only [h,add_mul,one_mul,ite_mul,zero_mul,sum_add_distrib,ho]
  simp

lemma from_perfect (hp : l.Prime) (hz : IsPrimitiveRoot ζ l) {v : ZMod l → ℤ}
    (hc : Perfect F.q v) : Weil F.q (polyLift v ζ) := by
  have e : polyLift v ζ = spectrumAt ζ v 1 := by
    simp [polyLift,spectrumAt,transform,wave]
  have hn := character_norm hp hz hc
  refine ⟨?_,integral v hz,fun ι => ?_⟩
  · rw [e]
    exact left_ne_zero_of_mul (hn ▸ F.nonzero)
  rw [e,← complex_frequency hz,← map_mul,hn,map_natCast]

variable [CharP K F.p]

lemma weil (he : l = F.q^2+F.q+1) (hp : l.Prime)
    (hu : IsPrimitiveRoot u l) (hz : IsPrimitiveRoot ζ l) :
    Weil F.q (liftSum l F.q u ζ) :=
  from_perfect hp hz (correlations he hp hu)

end Singer

end FrobDef
