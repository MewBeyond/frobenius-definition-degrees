import FrobDef.Scaled

/-!
At the discounted primes every local denominator is one. Explicit pairs of labels
exhibit the prescribed odd primary order.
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

lemma minimal_index (hl : l.Prime) (h5 : 5 ≤ l) (hne : F.p ≠ l)
    (hd : F.Discount J l) (hz : IsPrimitiveRoot ζ (l^(k+1))) :
    F.IndexOK (F.scale*ζ) 1 := by
  have hm := pow_pos hl.pos (k+1)
  have he := F.scale_mark hd.1 hm hz
  have hw := F.scale_weil hd.1 hm hz
  have hc := ((Nat.coprime_primes F.hp hl).mpr hne).pow_right (k+1)
  constructor
  · intro y hy h
    have e := F.scale_orbit hm hz hy
    have h1 : degree y = (l^(k+1)).totient := by rw [degree,e,level_index hm]
    have hn : y ≠ 0 := (clean_block _ hw.nz) _ hy
    have hh := real_degree ((mate_eq hn).mp h)
    rw [h1,Nat.totient_prime_pow_succ hl] at hh
    have := Nat.le_mul_of_pos_left (l-1) (pow_pos hl.pos k)
    omega
  intro y hy
  rw [F.local_half ((clean_block _ hw.nz) y hy) (he.move hy),one_mul,
    ← show width F.place.D ζ = width F.place.D y by
      rw [width,width,F.scale_orbit hm hz hy,level_eq hz hm],
    local_degree F.place F.hp hc hm hz,parity_lift F.place F.hp hl hne (by omega)]
  exact hd.2.2

lemma simple_one (hs : G.SimpleData) (hw : Weil F.q x) (hi : F.IndexOK x 1) :
    ∃ A : G.Obj, G.roots A = (block ⊤ x).val := by
  obtain ⟨A,e,he,h⟩ := hs _ hw
  have hn : e ≤ 1 := he.2 (show 1 ∈ {t | 0 < t ∧ F.IndexOK x t} from ⟨by decide,hi⟩)
  have h1 : e = 1 := by have : 0 < e := he.1.1; omega
  refine ⟨A,Multiset.ext.mpr (fun y => ?_)⟩
  rw [h,h1]
  split
  · rename_i hy
    exact (Multiset.count_eq_one_of_mem (block ⊤ x).nodup hy).symm
  rename_i hy
  exact (Multiset.count_eq_zero.mpr hy).symm

lemma product_scaled (hf : Even F.f) (ζ : Ω) :
    pairValue F.q (F.scale*ζ) (F.scale*ζ^2) = ζ^3 := by
  rw [pairValue,mul_mul_mul_comm,← sq,F.scale_sq hf,mul_div_cancel_left₀ _ F.nonzero,
    ← pow_succ']

lemma ratio_scaled (hn : ζ ≠ 0) :
    F.scale*ζ^2/(F.scale*ζ) = ζ := by
  rw [mul_div_mul_left _ _ F.scale_ne,sq,mul_div_cancel_right₀ _ hn]

end Geometry

end FrobDef
