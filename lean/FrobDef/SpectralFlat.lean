import FrobDef.Correlation
import FrobDef.Weil

/-!
Every nonzero frequency comes from a Galois conjugate.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {p q : ℕ} {ζ x : Ω}

def Expansion [NeZero p] (ζ : Ω) (a : ZMod p → ℤ) (x : Ω) :=
  x = ∑ j : ZMod p, (a j : Ω) * ζ^j.val

section
variable [NeZero p]

lemma frequency_image (hz : IsPrimitiveRoot ζ p)
    {a : ZMod p → ℤ} (ha : Expansion ζ a x)
    {k : ZMod p} {σ : Γ} (hs : σ ζ = ζ^k.val) :
    σ x = spectrumAt ζ a k := by
  rw [ha,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul,map_intCast,map_pow,hs,wave_mul hz]

lemma complex_frequency (hz : IsPrimitiveRoot ζ p) (a : ZMod p → ℤ)
    (k : ZMod p) (ι : Arch) :
    ι (spectrumAt ζ a (-k)) = conjugation (ι (spectrumAt ζ a k)) := by
  unfold spectrumAt transform
  rw [map_sum,map_sum,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [neg_mul,wave_neg hz,map_mul,map_inv₀,map_mul,map_mul,map_intCast,map_intCast,
    wave,map_pow,map_pow,inv_arch hz (NeZero.pos p) ι,inv_pow]

lemma remove_common (hp : p.Prime) (hz : IsPrimitiveRoot ζ p)
    {a : ZMod p → ℤ} (ha : Expansion ζ a x) (b : ℤ) :
    Expansion ζ (fun i => a i-b) x := by
  letI : Fact p.Prime := ⟨hp⟩
  have hs : ∑ i : ZMod p, ζ^i.val = 0 := by
    simpa [wave] using orthogonality hz (1 : ZMod p)
  unfold Expansion at *
  simp only [Int.cast_sub,sub_mul,sum_sub_distrib,← mul_sum,hs,mul_zero,sub_zero]
  exact ha

end

lemma expansion_flat [Fact p.Prime] (hz : IsPrimitiveRoot ζ p) (hx : Weil q x)
    {a : ZMod p → ℤ} (ha : Expansion ζ a x) : Flat a q := by
  have hp : p.Prime := Fact.out
  apply flat_from_values hz
  intro k hk
  have hd : ¬p ∣ k.val := fun h => (ZMod.val_lt k).not_ge
    (Nat.le_of_dvd (Nat.pos_of_ne_zero ((ZMod.val_ne_zero k).mpr hk)) h)
  obtain ⟨σ,_,hs⟩ := move_generator hp.pos hz (full_top p) (hp.coprime_iff_not_dvd.mpr hd).symm
  have h : view (σ x) * conjugation (view (σ x)) = (q : ℂ) :=
    hx.absolute (view.comp σ.toAlgHom)
  rw [frequency_image hz ha hs,← complex_frequency hz,← map_mul,← map_natCast view] at h
  exact view.injective h

end FrobDef
