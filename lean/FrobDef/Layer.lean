import FrobDef.Traces

/-!
Subtract the smaller restriction from the larger one occurrence by occurrence. The
remaining dimension is the totient of the primary order.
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

def contribution (d m : ℕ) (z x : Ω) :=
  if z^m = x^m ∧ z^d ≠ x^d then 1 else 0

lemma power_match {d : ℕ} {z : Ω} (hd : d ∣ m) (h : z^d = x^d) : z^m = x^m := by
  obtain ⟨j,rfl⟩ := hd
  rw [pow_mul,pow_mul,h]

lemma contribution_count {d : ℕ} (hd : d ∣ m) (z x : Ω) :
    (if z^m = x^m then 1 else 0) =
    (if z^d = x^d then 1 else 0) + contribution d m z x := by
  by_cases h : z^d = x^d
  · simp [contribution,h,power_match hd h]
  simp [contribution,h]

structure Layer (G : Geometry F) (d m : ℕ) (x y : Ω) (A : G.Obj) : Prop where
  size : G.dim A + d = m
  counts : ∀ z, (G.roots A).count z = contribution d m z x + contribution d m z y

lemma nested (D : G.RestrictionData) (s : G.StructureData) (h : G.dim A = 1)
    (ha : G.roots A = {x,y}) (hd : 0 < n) (hm : 0 < m) (hdiv : n ∣ m) :
    ∃ Q : G.Obj, G.Layer n m x y Q := by
  obtain ⟨U,V,Q,hu,hv,h₁,h₂,h₃⟩ := D A n m hd hm hdiv
  rw [h,mul_one] at h₁ h₂
  refine ⟨Q,?_,fun z => ?_⟩
  · have he := s.size V
    rw [h₃,Multiset.card_add,s.size,s.size,h₁,h₂] at he
    omega
  have he := hv z
  rw [h₃,Multiset.count_add,hu,ha] at he
  change (Multiset.map _ (x ::ₘ {y})).count _ + _ =
    (Multiset.map _ (x ::ₘ {y})).count _ at he
  simp only [Multiset.map_cons,Multiset.map_singleton,Multiset.count_cons,
    Multiset.count_singleton] at he
  rw [contribution_count hdiv z x,contribution_count hdiv z y] at he
  omega

lemma Layer.present {z : Ω} (h : G.Layer n m x y A) (hz : z ∈ G.roots A) :
    z^m = x^m ∨ z^m = y^m := by
  by_contra! e
  have he := Multiset.count_pos.mpr hz
  simp [h.counts,contribution,e.1,e.2] at he

lemma Layer.left {z : Ω} (h : G.Layer n m x y A) (hv : z^m = x^m) (hu : z^n ≠ x^n) :
    z ∈ G.roots A := by
  rw [← Multiset.count_pos,h.counts]
  have he : contribution n m z x = 1 := if_pos ⟨hv,hu⟩
  omega

end Geometry

end FrobDef
