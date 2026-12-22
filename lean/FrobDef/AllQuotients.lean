import FrobDef.SmallOrders

/-!
Four elliptic trace choices and the ordinary example realize all five quotients.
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

lemma ends_of_pair (s : G.StructureData) (hd : G.dim A = 1) (ha : G.roots A = {x,y})
    (hm : 0 < m) (h : IsPrimitiveRoot (angle F.q x) m) :
    dEnd (G.roots A) = m ∧ ∀ z ∈ G.roots A, Marked F.q z := by
  have hx := (s.sound A).nz (show x ∈ G.roots A by rw [ha]; simp)
  have hp := s.determinant A
  rw [ha,Multiset.prod_pair,hd,pow_one] at hp
  have he : y = mate F.q x := ((div_eq_iff hx).mpr (by rw [mul_comm y,hp])).symm
  have hr : ∀ z ∈ G.roots A, IsPrimitiveRoot (angle F.q z) m := by
    rw [ha]
    intro z hz
    change z ∈ x ::ₘ {y} at hz
    rw [Multiset.mem_cons,Multiset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact h
    rw [he,mate_angle F.hq hx]; exact h.inv
  have hn := ns_one F.hq (by rw [s.size,hd,mul_one] : (G.roots A).card = 2)
    (by rw [ha,Multiset.prod_pair,hp])
  refine ⟨Nat.dvd_antisymm ((s.sound A).diagonal.mpr ⟨by rw [hn]; exact one_dvd _,?_⟩)
    ?_,fun z hz => isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,(hr z hz).pow_eq_one⟩⟩
  · intro z hz; rw [finite_primitive hm (hr z hz)]
  exact (dvd_of_eq (finite_primitive hm h).symm).trans
    ((s.sound A).all_angles (by rw [ha]; simp))

lemma from_trace (s : G.StructureData) (b : G.ProductData) (r : G.RankData)
    (e : G.EllipticData) {a : ℕ} (ha : TraceAllowed F a) (ht : TestTrace F.q a n)
    (hg : 0 < g) : G.Example n g := by
  obtain ⟨A,x,y,hA,he,hs,hp⟩ := elliptic_trace s e ha
  have hn : 0 < n := by unfold TestTrace at ht; omega
  obtain ⟨h,m⟩ := ends_of_pair s hA he hn (trace_order ht F.hq hs hp)
  obtain ⟨B,hB,hb⟩ := ordinary_seed s e
  exact example_lift s b r hb hB hA h (fun z hz => Or.inl (m z hz)) hg

lemma choices (h : Exception n) :
    ∃ p f a : ℕ, Nat.Prime p ∧ 0 < f ∧
    ∀ F : BaseField, F.p = p → F.f = f → TraceAllowed F a ∧ TestTrace F.q a n := by
  rcases h with rfl|rfl|rfl|rfl
  · refine ⟨5,1,0,by decide,by decide,fun F hp hf => ?_⟩
    unfold TraceAllowed TestTrace BaseField.q; rw [hp,hf]; decide
  · refine ⟨2,2,2,by decide,by decide,fun F hp hf => ?_⟩
    unfold TraceAllowed TestTrace BaseField.q; rw [hp,hf]; decide
  · refine ⟨2,1,2,by decide,by decide,fun F hp hf => ?_⟩
    unfold TraceAllowed TestTrace BaseField.q; rw [hp,hf]; decide
  · refine ⟨3,1,3,by decide,by decide,fun F hp hf => ?_⟩
    unfold TraceAllowed TestTrace BaseField.q; rw [hp,hf]; decide

end Geometry

end FrobDef
