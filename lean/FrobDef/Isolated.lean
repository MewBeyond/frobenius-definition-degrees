import FrobDef.Diagonal

/-!
Factor the missing term through a third marked value, or isolate a single reciprocal
pair.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
variable {A B : Multiset Ω} {x y z : Ω} {q n : ℕ}

def Isolated (q : ℕ) (A : Multiset Ω) (x : Ω) : Prop :=
  x ∈ A ∧ Marked q x ∧ mate q x ≠ x ∧ A.count x = 1 ∧ A.count (mate q x) = 1 ∧
    ∀ y ∈ A, Marked q y → y = x ∨ y = mate q x

lemma via_third (h : Sound q A) (hx : x ∈ A) (mx : Marked q x)
    (hy : y ∈ A) (my : Marked q y) (he : y ≠ x) (he' : y ≠ mate q x) :
    finiteOrder (angle q x) ∣ dNS q A := by
  have hm : mate q y ≠ x := by
    intro e
    exact he' ((mate_mate h.positive y).symm.trans (congrArg (mate q) e))
  have hm' := my.move (mate_in (h.weil _ hy))
  have h₁ := finite_dvd.mp (ns_value (q := q) hx ((Multiset.mem_erase_of_ne he).mpr hy))
    (marked_pair mx my)
  have h₂ := finite_dvd.mp (ns_value hx ((Multiset.mem_erase_of_ne hm).mpr
    (h.reciprocal hy))) (marked_pair mx hm')
  rw [pair_mate (h.nz hy) h.positive] at h₂
  have hr : angle q x = pairValue q x y * (x/y) := by
    have hy' := h.nz hy
    have hq := cast_ne h.positive
    unfold pairValue angle
    field_simp
  rw [hr]
  exact finite_dvd.mpr (fun _ => by rw [mul_pow,h₁,h₂,one_mul])

lemma obstruction (h : Sound q A) (hx : x ∈ A) (hd : ¬ finiteOrder (angle q x) ∣ dNS q A) :
    Isolated q A x := by
  have mx : Marked q x := by
    by_contra hm
    exact hd (finite_dvd.mpr fun hf => False.elim (hm hf))
  have hn : mate q x ≠ x := by
    intro e
    have ha := (angle_one h.positive).mpr ((mate_eq (h.nz hx)).mp e)
    exact hd (by rw [ha,finite_one]; exact one_dvd _)
  have hc : A.count x = 1 := by
    have hpos := Multiset.count_pos.mpr hx
    by_contra he
    exact hd (by rw [← pair_self]; exact ns_value hx (repeated.mpr (by omega)))
  refine ⟨hx,mx,hn,hc,(h.count_mate hx).trans hc,?_⟩
  intro y hy my
  by_contra! e
  exact hd (via_third h hx mx hy my e.1 e.2)

lemma isolated_or_equal (h : Sound q A) :
    dEnd A = dNS q A ∨ ∃ x, Isolated q A x := by
  by_cases e : ∀ x ∈ A, finiteOrder (angle q x) ∣ dNS q A
  · exact Or.inl (Nat.dvd_antisymm (h.diagonal.mpr ⟨dvd_refl _,e⟩) h.divides)
  push Not at e
  obtain ⟨x,hx,he⟩ := e
  exact Or.inr ⟨x,obstruction h hx he⟩

end FrobDef
