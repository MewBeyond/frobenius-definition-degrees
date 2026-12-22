import FrobDef.Identification

/-!
A positive scalar times a primitive root yields the cyclotomic Weil orbit over a square
field.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace BaseField

variable (F : BaseField) {x ζ : Ω} {m : ℕ}

def scale : Ω := (F.p : Ω)^(F.f/2)

lemma scale_ne : F.scale ≠ 0 := pow_ne_zero _ (cast_ne F.hp.pos)

lemma scale_fixed (σ : Γ) : σ F.scale = F.scale := by rw [scale,map_pow,map_natCast]

lemma scale_sq (hf : Even F.f) : F.scale^2 = F.q := by
  rw [scale,← pow_mul,Nat.div_mul_cancel (even_iff_two_dvd.mp hf),q,Nat.cast_pow]

lemma scale_angle (hf : Even F.f) (x : Ω) : angle F.q (F.scale*x) = x^2 := by
  rw [angle,mul_pow,F.scale_sq hf,mul_div_cancel_left₀ _ F.nonzero]

lemma scale_weil (hf : Even F.f) (hm : 0 < m) (hz : IsPrimitiveRoot ζ m) :
    Weil F.q (F.scale*ζ) := by
  refine ⟨mul_ne_zero F.scale_ne (hz.ne_zero hm.ne'),
    ((nat_int F.p).pow _).mul (hz.isIntegral hm),fun ι => ?_⟩
  have h : conjugation (ι F.scale) = ι F.scale := by
    rw [scale,map_pow,map_natCast,map_pow,map_natCast]
  have hn := (map_ne_zero_iff ι ι.injective).mpr (hz.ne_zero hm.ne')
  rw [map_mul,map_mul,h,inv_arch hz hm,mul_mul_mul_comm,mul_inv_cancel₀ hn,mul_one,
    ← sq,← map_pow,F.scale_sq hf,map_natCast]

lemma scale_field (hm : 0 < m) (hz : IsPrimitiveRoot ζ m) :
    fixes (F.scale*ζ) = level m := by
  rw [level_eq hz hm]
  ext σ
  rw [mem_fixes,mem_fixes,map_mul,F.scale_fixed,mul_right_inj' F.scale_ne]

lemma scale_mark (hf : Even F.f) (hm : 0 < m) (hz : IsPrimitiveRoot ζ m) :
    Marked F.q (F.scale*ζ) := by
  unfold Marked
  rw [F.scale_angle hf]
  exact (show IsOfFinOrder ζ from isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_,hm,hz.pow_eq_one⟩).pow

lemma scale_orbit (hm : 0 < m) (hz : IsPrimitiveRoot ζ m)
    (h : x ∈ block ⊤ (F.scale*ζ)) :
    fixes x = level m := by
  have he := F.scale_field hm hz
  have hf : Fixed m (F.scale*ζ) := he.ge
  have ha : enriched ⊤ m (F.scale*ζ) := by simp [enriched,he]
  exact le_antisymm (by simpa [enriched] using enrich_move h ha) (hf.transport h)

lemma scale_price (hm : 0 < m) (hz : IsPrimitiveRoot ζ m) :
    degree (F.scale*ζ) = m.totient := by rw [degree,F.scale_field hm hz,level_index hm]

end BaseField

end FrobDef
