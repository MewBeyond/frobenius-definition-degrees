import FrobDef.Discount

/-!
Choose a trace-one elliptic curve and prove its ordinarity using the two normalized
valuations.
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

lemma elliptic_trace (s : G.StructureData) (e : G.EllipticData) {a : ℕ}
    (ha : TraceAllowed F a) :
    ∃ (A : G.Obj) (x y : Ω), G.dim A = 1 ∧ G.roots A = {x,y} ∧ x+y = a ∧ x*y = F.q := by
  obtain ⟨A,x,y,hd,he,ht⟩ := e a ha
  have hp := s.determinant A
  rw [he,Multiset.prod_pair,hd,pow_one] at hp
  exact ⟨A,x,y,hd,he,ht,hp⟩

lemma trace_one_ok (F : BaseField) : TraceAllowed F 1 := by
  refine ⟨by have := F.hq; rw [one_pow]; omega,Or.inl ?_⟩
  exact mt Nat.eq_one_of_dvd_one F.hp.ne_one

lemma ordinary_pair (s : G.StructureData) (h : G.roots A = {x,y})
    (ht : x+y = 1) (hp : x*y = F.q) : G.fits .ordinary A := by
  have hx := (s.sound A).weil x (by rw [h]; simp)
  have hy := (s.sound A).weil y (by rw [h]; simp)
  have h₁ := F.integral hx.nz hx.integral
  have h₂ := F.integral hy.nz hy.integral
  have h₃ := F.triangle hx.nz hy.nz (ht.symm ▸ one_ne_zero)
  rw [ht,F.val_one,min_le_iff] at h₃
  have h₄ := F.add hx.nz hy.nz
  rw [hp,F.val_q] at h₄
  change F.Ordinary (G.roots A)
  rw [h]
  intro z hz
  change z ∈ x ::ₘ {y} at hz
  simp only [Multiset.mem_cons,Multiset.mem_singleton] at hz
  rcases hz with rfl|rfl <;> rcases h₃ with h₃|h₃
  · left; linarith
  · right; linarith
  · right; linarith
  · left; linarith

lemma ordinary_seed (s : G.StructureData) (e : G.EllipticData) :
    ∃ A : G.Obj, G.dim A = 1 ∧ G.fits .ordinary A := by
  obtain ⟨A,_,_,hd,he,ht,hp⟩ := elliptic_trace s e (trace_one_ok _)
  rw [Nat.cast_one] at ht
  exact ⟨A,hd,ordinary_pair s he ht hp⟩

end Geometry

end FrobDef
