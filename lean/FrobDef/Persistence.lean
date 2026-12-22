import FrobDef.Padding
import FrobDef.JoinPeriods

/-!
Pad a single example with ordinary elliptic factors while keeping the same quotient in
every larger dimension.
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

lemma pad_example (s : G.StructureData) (b : G.ProductData)
    (hb : G.fits .ordinary B) (hB : G.dim B = 1)
    (hA : G.dim A = 1) (ha : dNS F.q (G.roots A) = 1)
    (h : ∀ x ∈ G.roots A, Marked F.q x ∨ x ∈ G.roots B) (n : ℕ) :
    ∃ C : G.Obj, G.dim C = n+1 ∧
      (∀ x ∈ G.roots C, Marked F.q x ∨ x ∈ G.roots B) ∧
      dNS F.q (G.roots C) = 1 ∧ dEnd (G.roots C) = dEnd (G.roots A) := by
  have u : ∀ y ∈ G.roots B, ¬Marked F.q y :=
    fun _ hy => none_marked (s.sound B) hb hy
  have hv := trivial_order (s.sound B) u (ns_one F.hq
    (by rw [s.size,hB,mul_one]) (by rw [s.determinant,hB,pow_one]))
  induction n with
  | zero => exact ⟨A,hA,h,ha,rfl⟩
  | succ n ih =>
    obtain ⟨C,hc,hh,he,hf⟩ := ih
    obtain ⟨D,hd⟩ := b.2 C B
    have hs := s.size D
    rw [hd,Multiset.card_add,s.size,s.size,hc,hB] at hs
    have h₀ := joint_ns (s.sound C) (s.sound B) hv hh u he
    refine ⟨D,by omega,?_,by rwa [hd],?_⟩
    · rw [hd]
      exact fun x hx => (Multiset.mem_add.mp hx).elim (hh x) Or.inr
    rw [hd]
    exact (joint_end (s.sound C) (hd ▸ s.sound D) u h₀).trans hf

def Example (G : Geometry F) (n g : ℕ) :=
  ∃ C : G.Obj, G.dim C = g ∧ G.nsDegree C = 1 ∧ G.endDegree C = n

lemma example_lift (s : G.StructureData) (b : G.ProductData) (r : G.RankData)
    (hb : G.fits .ordinary B) (hB : G.dim B = 1)
    (hA : G.dim A = 1) (hn : dEnd (G.roots A) = n)
    (h : ∀ x ∈ G.roots A, Marked F.q x ∨ x ∈ G.roots B) (hg : 0 < g) :
    G.Example n g := by
  have ha : dNS F.q (G.roots A) = 1 := (r.ns A).symm.trans (dimension_one s r hA)
  obtain ⟨C,hc,_,he,hf⟩ := pad_example s b hb hB hA ha h (g-1)
  exact ⟨C,by omega,(r.ns C).trans he,(r.ends C).trans (hf.trans hn)⟩

lemma example_one (s : G.StructureData) (b : G.ProductData) (r : G.RankData)
    (e : G.EllipticData) (hg : 0 < g) : G.Example 1 g := by
  obtain ⟨E,hE,h⟩ := ordinary_seed s e
  refine example_lift s b r h hE hE ?_ (fun _ he => Or.inr he) hg
  exact trivial_order (s.sound E) (fun _ hx => none_marked (s.sound E) h hx)
    ((r.ns E).symm.trans (dimension_one s r hE))

end Geometry

end FrobDef
