import FrobDef.PlaneRing

/-!
Reduce the planar group-ring identity modulo the characteristic and apply Frobenius.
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
abbrev PGroup (p l : ℕ) := AddMonoidAlgebra (ZMod p) (ZMod l)

variable {p : ℕ}

omit [NeZero l] in
lemma ring_char (hp : p.Prime) : CharP (PGroup p l) p := by
  letI : Fact p.Prime := ⟨hp⟩
  apply (CharP.charP_iff_prime_eq_zero hp).mpr
  rw [← nsmul_one]
  change p • (1 : AddMonoidAlgebra (ZMod p) (ZMod l)) = 0
  rw [one_def]
  ext i
  change p • (single 0 (1 : ZMod p) i) = 0
  rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]

def dilate (r : ZMod l) (S : Finset (ZMod l)) := S.image (fun i => r*i)

omit [NeZero l] in
lemma next_area [Fact l.Prime] (hp : p.Prime) (hn : p < l) (S : Finset (ZMod l)) :
    area (ZMod p) (dilate p S) = (area (ZMod p) S)^p := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : CharP (PGroup p l) p := ring_char hp
  have hc : (p : ZMod l) ≠ 0 :=
    fun e => hn.not_ge (Nat.le_of_dvd hp.pos ((ZMod.natCast_eq_zero_iff _ _).mp e))
  rw [area,area,dilate,sum_image (mul_right_injective₀ hc).injOn]
  change _ = frobenius (PGroup p l) p _
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  change _ = (single i (1:ZMod p))^p
  rw [single_pow,one_pow,nsmul_eq_mul]

lemma absorbs (h : Planar F.q S) (k : ℕ) :
    area (ZMod F.p) S ^ k * area (ZMod F.p) univ = area (ZMod F.p) univ := by
  induction k with
  | zero => rw [pow_zero,one_mul]
  | succ k ih =>
    rw [pow_succ',mul_assoc,ih,area_mul_all,h.1,add_smul,one_smul]
    suffices F.q • area (ZMod F.p) (univ : Finset (ZMod l)) = 0 by rw [this,zero_add]
    ext i
    change F.q • (area (ZMod F.p) univ i) = 0
    rw [nsmul_eq_mul,BaseField.q,Nat.cast_pow,ZMod.natCast_self,zero_pow F.hf.ne',zero_mul]

lemma plane_mod [Fact l.Prime] (hn : F.p < l) (h : Planar F.q S) (i : ZMod l) :
    (hits (dilate F.p S) S i : ZMod F.p) = 1 := by
  have hd : reverseArea (ZMod F.p) S * area (ZMod F.p) S = area (ZMod F.p) univ := by
    rw [plane_identity _ h,BaseField.q,Nat.cast_pow,ZMod.natCast_self,zero_pow F.hf.ne']
    simp
  have he : reverseArea (ZMod F.p) S * area (ZMod F.p) (dilate F.p S) =
      area (ZMod F.p) univ := by
    rw [next_area F.hp hn]
    calc
      _ = reverseArea (ZMod F.p) S *
          (area (ZMod F.p) S ^ (F.p-1) * area (ZMod F.p) S) := by
            rw [← pow_succ,Nat.sub_add_cancel F.hp.pos]
      _ = _ := by rw [mul_left_comm,hd,absorbs h]
  rw [← at_product,he,at_all]

end Singer

end FrobDef
