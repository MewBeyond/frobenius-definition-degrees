import FrobDef.AdjustedLower
import FrobDef.Inverse

/-!
Each passing test produces a multiplicity-one orbit. Otherwise use the elliptic
restriction layer.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

lemma away_from_six {l q : ℕ} {A : Multiset Ω} (ha : Sound q A)
    (hp : l.Prime) (h5 : 5 ≤ l) (hd : l ∣ dEnd A) : l ∣ dNS q A := by
  have hq := quotient_list ha
  have hh : dEnd A / dNS q A ∣ 12 := by
    rcases hq with e|e|e|e|e <;> rw [e] <;> decide
  rw [← Nat.div_mul_cancel ha.divides] at hd
  refine (hp.dvd_mul.mp hd).resolve_left (fun h => ?_)
  have hn : l ∣ 3*4 := h.trans hh
  rcases hp.dvd_mul.mp hn with h₃|h₄
  · have := Nat.le_of_dvd (by decide : 0 < 3) h₃; omega
  have := Nat.le_of_dvd (by decide : 0 < 4) h₄; omega

open scoped Classical

namespace Geometry

variable {F : BaseField} {G : Geometry F} {A B : G.Obj} {J : Family}
    {l m n k M g : ℕ} {x y ζ : Ω}

lemma realize_test (s : G.StructureData) (hs : G.SimpleData)
    (hl : l.Prime) (h5 : 5 ≤ l) (h : F.Test J l x) :
    ∃ A : G.Obj, G.fits J A ∧ G.dim A = l.totient / 2 ∧ l ∣ dNS F.q (G.roots A) ∧
      G.roots A = (block ⊤ x).val := by
  obtain ⟨hw,he,hi,hJ,hm⟩ := h
  obtain ⟨A,ha⟩ := simple_one hs hw hi
  refine ⟨A,?_,?_,away_from_six (s.sound A) hl h5 ?_,ha⟩
  · rw [fits,ha]; exact hJ
  · have hc := s.size A
    rw [ha,← Finset.card_def,block_size,degree,he,level_index hl.pos] at hc
    omega
  rw [end_period,ha]
  simpa using hm.visible hl hw.nz

lemma single_choice (s : G.StructureData) (hs : G.SimpleData) (e : G.EllipticData)
    (D : G.RestrictionData) (J : Family) (hl : l.Prime) (h5 : 5 ≤ l) :
    ∃ A : G.Obj, G.fits J A ∧ G.dim A = F.demand J l / 2 ∧ l ∣ dNS F.q (G.roots A) := by
  rw [BaseField.demand]
  split
  · rename_i h
    obtain ⟨x,hx⟩ := h
    obtain ⟨A,ha,hb,hc,_⟩ := realize_test s hs hl h5 hx
    exact ⟨A,ha,hb,hc⟩
  obtain ⟨E,u⟩ := choose_seed s e J
  obtain ⟨A,hA,hb,hc,_⟩ := full_price s D u hl (by omega) 0
  exact ⟨A,hA,by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using hb,by simpa using hc⟩

end Geometry

end FrobDef
