import FrobDef.TwistLabels
import FrobDef.SeedChoice

/-!
The layer over the reference curve stays in the required family after adjoining roots of
unity.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical

namespace Geometry

variable {F : BaseField} {G : Geometry F} {A B : G.Obj} {J : Family}
    {l m n k M g : ℕ} {x y ζ : Ω}

lemma match_transfer (s : G.StructureData) (h : G.fits J A) (hm : 0 < m)
    (ha : ∀ z ∈ G.roots B, ∃ w ∈ G.roots A, z^m = w^m) : G.fits J B := by
  cases J with
  | all => trivial
  | ordinary =>
    change F.Ordinary (G.roots B)
    intro z hz
    obtain ⟨w,hw,he⟩ := ha z hz
    have h1 := congrArg F.val he
    rw [F.val_pow ((s.sound B).nz hz),F.val_pow ((s.sound A).nz hw)] at h1
    rw [mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm.ne') h1]
    exact (show F.Ordinary (G.roots A) from h) w hw
  | supersingular =>
    apply (scalar_iff (s.sound B)).mpr
    intro z hz
    obtain ⟨w,hw,he⟩ := ha z hz
    have h0 := (s.sound A).nz hw
    apply marked_transfer (((scalar_iff (s.sound A)).mp h) w hw) _ h0
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,by
      rw [div_pow,he,div_self (pow_ne_zero _ h0)]⟩

lemma full_price (s : G.StructureData) (D : G.RestrictionData) {E : G.Obj}
    (u : G.Seed J E) (hl : l.Prime) (ho : l ≠ 2) (k : ℕ) :
    ∃ A : G.Obj, G.fits J A ∧ G.dim A = (l^(k+1)).totient ∧
      l^(k+1) ∣ dNS F.q (G.roots A) ∧ G.OverSeed E A (l^(k+1)) := by
  have he := u.size
  obtain ⟨x,y,hxy⟩ := Multiset.card_eq_two.mp
    (show (G.roots E).card = 2 by rw [s.size,he,mul_one])
  have hp := s.determinant E
  rw [hxy,Multiset.prod_pair,he,pow_one] at hp
  have hm := pow_pos hl.pos (k+1)
  obtain ⟨Q,h⟩ := nested D s he hxy (pow_pos hl.pos k) hm
    (pow_dvd_pow _ (Nat.le_succ k))
  obtain ⟨ζ,hz⟩ := primitive hm
  have hc := ((Nat.coprime_primes Nat.prime_two hl).mpr ho.symm).pow_right (k+1)
  have ho' : G.OverSeed E Q (l^(k+1)) := by
    intro z hz
    rw [hxy]
    rcases h.present hz with he|he
    · exact ⟨x,by simp,he⟩
    exact ⟨y,by simp,he⟩
  refine ⟨Q,match_transfer s u.fits hm ho',?_,(h.delivers hz (pow_pos hl.pos k)
    (Nat.pow_lt_pow_right hl.one_lt (Nat.lt_succ_self _)) hc hp).1,ho'⟩
  have hs := h.size
  rw [pow_succ] at hs
  rw [Nat.totient_prime_pow_succ hl,Nat.mul_sub,mul_one]
  omega

end Geometry

end FrobDef
