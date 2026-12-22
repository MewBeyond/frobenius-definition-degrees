import FrobDef.PlaneMultiplier
import FrobDef.SingerSum

/-!
The sum over a planar set is a Weil number. The action on its exponents gives the action
on its conjugates.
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

def indicator (S : Finset (ZMod l)) (j : ZMod l) : ℤ := if j ∈ S then 1 else 0

def value (S : Finset (ZMod l)) (ζ : Ω) := ∑ j ∈ S, ζ^j.val

lemma planar_perfect (h : Planar q S) : Perfect q (indicator S) := by
  intro j
  have he : corr (indicator S) j = (hits S S j : ℤ) := by
    rw [corr,hits_count,← sum_boole]
    refine sum_congr rfl fun i _ => ?_
    simp only [indicator]
    split_ifs <;> simp_all only [mul_one,mul_zero] <;> tauto
  rw [he]
  by_cases hv : j = 0
  · subst j; simp [hits,h.1,add_comm,filter_true_of_mem]
  rw [hits_count,h.2 _ hv,if_neg hv,add_zero,Nat.cast_one]

lemma value_eq (S : Finset (ZMod l)) (ζ : Ω) : value S ζ = polyLift (indicator S) ζ := by
  rw [value,← univ_inter S,← sum_ite_mem,polyLift]
  refine sum_congr rfl fun i _ => ?_
  rw [indicator]
  by_cases hi : i ∈ S <;> simp [hi]

lemma value_weil (hp : l.Prime) (hz : IsPrimitiveRoot ζ l) (h : Planar F.q S) :
    Weil F.q (value S ζ) := by
  rw [value_eq]
  exact from_perfect hp hz (planar_perfect h)

lemma value_fixed (hz : IsPrimitiveRoot ζ l) : Fixed l (value S ζ) := by
  rw [value_eq]
  exact fixed _ hz

lemma value_move [Fact l.Prime] (he : l = F.q^2+F.q+1)
    {t : ZMod l} (ht : dilate F.p S = S.image (fun i => i+t))
    (hz : IsPrimitiveRoot ζ l) {σ : Γ} (hσ : σ ζ = ζ^F.p) :
    σ (value S ζ) = value S ζ * wave ζ t := by
  have h₁ : σ (value S ζ) = value (dilate F.p S) ζ := by
    rw [value,value,dilate,sum_image (mul_right_injective₀ (independent he).1).injOn,map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_pow,hσ,pow_right_comm]
    rw [ZMod.val_mul,root_mod hz,pow_mul,ZMod.val_natCast,pow_right_comm,root_mod hz,pow_right_comm]
  rw [h₁,ht,value,value,sum_image (add_left_injective t).injOn,sum_mul]
  exact sum_congr rfl fun i _ => wave_add hz i t

end Singer

end FrobDef
