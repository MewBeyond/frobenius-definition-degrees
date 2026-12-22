import FrobDef.AllQuotients

/-!
At q = 2, the prime 7 lies exactly at the quadratic cutoff. We use the negative orbit
sum of the quadratic residues.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {x y ζ : Ω} {q n : ℕ}

def gaussSeven (ζ : Ω) := -(ζ+ζ^2+ζ^4)

lemma seven_quadratic (hz : IsPrimitiveRoot ζ 7) :
    (gaussSeven ζ)^2 - gaussSeven ζ + 2 = 0 := by
  have hg := hz.geom_sum_eq_zero (by decide)
  norm_num [sum_range_succ] at hg
  unfold gaussSeven
  linear_combination 2*hg + ζ*hz.pow_eq_one

lemma seven_pair (hz : IsPrimitiveRoot ζ 7) (hs : x+y = 1) (hp : x*y = 2) :
    gaussSeven ζ = x ∨ gaussSeven ζ = y := by
  rw [← sub_eq_zero (a := gaussSeven ζ) (b := x),← sub_eq_zero (a := gaussSeven ζ) (b := y),
    ← mul_eq_zero]
  linear_combination seven_quadratic hz - (gaussSeven ζ)*hs + hp

lemma seven_fixed (hz : IsPrimitiveRoot ζ 7) :
    Fixed 7 (gaussSeven ζ*ζ) := by
  intro σ hh
  rw [mem_fixes,gaussSeven,map_mul,map_neg,map_add,map_add,map_pow,map_pow,
    mem_level.mp hh _ hz.pow_eq_one]

lemma seven_move (hz : IsPrimitiveRoot ζ 7) :
    ∃ σ : Γ, σ (gaussSeven ζ*ζ) = gaussSeven ζ * ζ^2 := by
  obtain ⟨σ,_,hs⟩ := move_generator (by decide : 0 < 7) hz (full_top _)
    (by decide : Nat.Coprime 2 7)
  refine ⟨σ,?_⟩
  have he : σ (gaussSeven ζ) = gaussSeven ζ := by
    rw [gaussSeven,map_neg,map_add,map_add,map_pow,map_pow,hs]
    linear_combination -ζ*hz.pow_eq_one
  rw [map_mul,he,hs]

lemma twist_weil (ha : Weil q x) (hz : IsPrimitiveRoot ζ n) (hn : 0 < n) :
    Weil q (x*ζ) := by
  have h0 := hz.ne_zero hn.ne'
  refine ⟨mul_ne_zero ha.nz h0,ha.integral.mul (hz.isIntegral hn),fun ι => ?_⟩
  have hi := (map_ne_zero_iff ι ι.injective).mpr h0
  rw [map_mul,map_mul,inv_arch hz hn,mul_mul_mul_comm,mul_inv_cancel₀ hi,mul_one,ha.absolute]

end FrobDef
