import FrobDef.PerfectSupport

/-!
Coefficient calculation for the planar case of Hall's multiplier theorem.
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

open AddMonoidAlgebra

variable (R : Type) [CommSemiring R]

def area (S : Finset (ZMod l)) : AddMonoidAlgebra R (ZMod l) :=
  ∑ i ∈ S, single i 1

def reverseArea (S : Finset (ZMod l)) : AddMonoidAlgebra R (ZMod l) :=
  ∑ i ∈ S, single (-i) 1

def hits (T S : Finset (ZMod l)) (h : ZMod l) := #{i ∈ S | i+h ∈ T}

lemma hits_count (S T : Finset (ZMod l)) (h : ZMod l) :
    hits T S h = #{i : ZMod l | i ∈ S ∧ i+h ∈ T} := by
  unfold hits
  congr 1
  ext i; simp

omit [NeZero l] in
lemma at_sum (S : Finset (ZMod l)) (f : ZMod l → AddMonoidAlgebra R (ZMod l)) (h : ZMod l) :
    (∑ i ∈ S, f i) h = ∑ i ∈ S, f i h := by
  exact Finsupp.finset_sum_apply S f h

omit [NeZero l] in
lemma at_area (S : Finset (ZMod l)) (h : ZMod l) :
    area R S h = if h ∈ S then 1 else 0 := by
  simp [area,at_sum,single_apply]

lemma at_all (h : ZMod l) : area R univ h = 1 := by simp [at_area]

omit [NeZero l] in
lemma at_product (T S : Finset (ZMod l)) (h : ZMod l) :
    (reverseArea R S * area R T) h = (hits T S h : R) := by
  rw [reverseArea,sum_mul,at_sum]
  simp_rw [single_mul_apply,one_mul,neg_neg,at_area,sum_boole]
  rfl

lemma area_mul_all (S : Finset (ZMod l)) : area R S * area R univ = S.card • area R univ := by
  have h (i : ZMod l) : single i 1 * area R univ = area R univ := by
    ext j
    rw [single_mul_apply,one_mul,at_all,at_all]
  unfold area at *
  rw [sum_mul]
  simp_rw [h]
  rw [sum_const]

lemma plane_identity (h : Planar q S) :
    reverseArea R S * area R S = area R univ + single 0 (q : R) := by
  apply AddMonoidAlgebra.ext
  intro j
  rw [at_product,hits_count]
  change _ = area R univ j + single 0 (q:R) j
  rw [single_apply,at_all]
  by_cases hj : j = 0
  · subst j; simp [h.1,add_comm]
  rw [if_neg (Ne.symm hj),h.2 j hj,Nat.cast_one,add_zero]

end Singer

end FrobDef
