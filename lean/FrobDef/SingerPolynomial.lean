import FrobDef.FieldData

/-!
Singer's planar difference sets in the polynomial description of Mészáros, Rónyai and
Szabó, Corollary 1.2. The exponent zero is allowed.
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

def Line (q : ℕ) (z : K) := z^(q+1)+z+1 = 0

lemma linear_condition (hz : Line q z) :
    Line q (z*c) ↔ (c^(q+1)-c)*z = 1-c^(q+1) := by
  rw [Line,mul_pow]
  unfold Line at hz
  constructor
  · intro ht
    linear_combination c^(q+1)*hz - ht
  intro ht
  linear_combination c^(q+1)*hz - ht

lemma nonzero_slope (hq : 0 < q) (he : l = q^2+q+1)
    (hc : IsPrimitiveRoot c l) : c^(q+1)-c ≠ 0 := by
  have h0 : 0 < l := by omega
  have hn := hc.ne_zero h0.ne'
  rw [pow_succ,← sub_one_mul]
  apply mul_ne_zero _ hn
  intro h
  have hp := hc.dvd_of_pow_eq_one q (sub_eq_zero.mp h)
  have := Nat.le_of_dvd hq hp
  omega

variable [CharP K F.p]

lemma on_circle (he : l = F.q^2+F.q+1) (hz : Line F.q z) : z^l = 1 := by
  letI : Fact F.p.Prime := ⟨F.hp⟩
  have h := congrArg (iterateFrobenius K F.p F.f) hz
  rw [map_add,map_add,map_one,map_zero,iterateFrobenius_def,iterateFrobenius_def] at h
  change (z^(F.q+1))^F.q + z^F.q + 1 = 0 at h
  rw [show l = (F.q+1)*F.q+1 by rw [he]; ring,pow_succ,pow_mul]
  unfold Line at hz
  rw [pow_succ] at hz
  linear_combination z*h - hz

lemma line_frobenius (z : K) : Line F.q (z^F.p) ↔ Line F.q z := by
  letI : Fact F.p.Prime := ⟨F.hp⟩
  have h : (z^F.p)^(F.q+1)+z^F.p+1 = (z^(F.q+1)+z+1)^F.p := by
    change _ = frobenius K F.p _
    rw [map_add,map_add,map_pow,map_one]
    rfl
  rw [Line,Line,h,pow_eq_zero_iff F.hp.ne_zero]

end Singer

end FrobDef
