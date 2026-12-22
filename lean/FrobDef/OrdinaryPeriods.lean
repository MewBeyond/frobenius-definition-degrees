import FrobDef.Padding
import FrobDef.Boundary

/-!
The whole restriction of an ordinary elliptic curve realizes any prescribed period, with padding.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000
open scoped Classical

namespace Geometry

variable {F : BaseField} {G : Geometry F} {E A : G.Obj} {d g : ℕ} {x : Ω}

lemma Restricted.occurs (h : G.Restricted E A d) :
    x ∈ G.roots A ↔ ∃ y ∈ G.roots E, x^d = y^d := by
  rw [← Multiset.count_pos,h,Multiset.count_pos,Multiset.mem_map]
  exact exists_congr fun y => and_congr_right fun _ => eq_comm

lemma Restricted.lower (h : G.Restricted E A d) (s : G.StructureData)
    (he : G.dim E = 1) (hd : 0 < d) : d ∣ dEnd (G.roots A) := by
  obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp
    (show 0 < (G.roots E).card by rw [s.size,he]; decide)
  obtain ⟨z,hz⟩ := primitive hd
  have h1 : x ∈ G.roots A := h.occurs.mpr ⟨x,hx,rfl⟩
  have h2 : z*x ∈ G.roots A := h.occurs.mpr
    ⟨x,hx,by rw [mul_pow,hz.pow_eq_one,one_mul]⟩
  have hp := end_value h2 h1
  rwa [mul_div_cancel_right₀ z ((s.sound E).nz hx),finite_primitive hd hz] at hp

theorem ordinary_periods (s : G.StructureData) (b : G.ProductData)
    (r : G.RankData) (e : G.EllipticData) (D : G.RestrictionData)
    (hd : 0 < d) (hg : d ≤ g) :
    ∃ B, G.dim B = g ∧ G.fits .ordinary B ∧ G.nsDegree B = d ∧ G.endDegree B = d := by
  obtain ⟨E,u⟩ := choose_seed s e .ordinary
  obtain ⟨_,A,_,_,h,_,ha,_⟩ := D E 1 d (by decide) hd (one_dvd _)
  rw [u.size,mul_one] at ha
  have hv : G.OverSeed E A d := fun _ hx => h.occurs.mp hx
  have ho := match_transfer s u.fits hd hv
  obtain ⟨B,hB,hg',hdv,hv'⟩ := pad s u b r ho (ha.le.trans hg) hv
  rw [← ordinary_equal s r ho,← ordinary_equal s r hB,r.ends,r.ends] at hdv
  have ht := hv'.bound u.period
  rw [factor,if_neg (by simp),one_mul] at ht
  have hp := Nat.dvd_antisymm ht ((h.lower s u.size hd).trans hdv)
  have eq := (r.ends B).trans hp
  exact ⟨B,hg',hB,(ordinary_equal s r hB).symm.trans eq,eq⟩

end Geometry

end FrobDef
