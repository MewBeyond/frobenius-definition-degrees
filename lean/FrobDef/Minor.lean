import FrobDef.Major

/-!
Buy every full-price prime up to one cutoff and every half-price prime up to twice that
cutoff, omitting the fixed exceptional set.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
open Real Primes
namespace Extremal

variable {A : ℕ → ℕ → Prop} {b : ℕ → Prop} {L C g : ℕ} {x : ℝ}

def selection (L : ℕ) (b : ℕ → Prop) (x : ℝ) :=
  box (fullTag L b) x ∪ box (halfTag L b) (x*2)

def minor (L : ℕ) (b : ℕ → Prop) (x : ℝ) :=
  theta (fullTag L b) x + theta (halfTag L b) (x*2)

def budget (L : ℕ) (b : ℕ → Prop) (x : ℝ) :=
  face (fullTag L b) x + face (halfTag L b) (x*2) / 2

lemma selection_ok (L : ℕ) (b : ℕ → Prop) (x : ℝ) : Allowed L (selection L b x) := by
  constructor
  · intro p hp
    rcases mem_union.mp hp with h|h <;> exact (in_box.mp h).1
  intro p hp
  rcases mem_union.mp hp with h|h <;> exact (in_box.mp h).2.1.1

lemma no_overlap (L : ℕ) (b : ℕ → Prop) (x : ℝ) :
    Disjoint (box (fullTag L b) x) (box (halfTag L b) (x*2)) :=
  disjoint_left.mpr fun _ hf hh => (in_box.mp hf).2.1.2 (in_box.mp hh).2.1.2

lemma selection_pay (hL : 2 ≤ L) (b : ℕ → Prop) (x : ℝ) :
    (pay b (selection L b x):ℝ) ≤ budget L b x := by
  rw [pay,selection,sum_union (no_overlap _ _ _),Nat.cast_add,Nat.cast_sum,Nat.cast_sum,
    budget,face,face,sum_div]
  apply add_le_add
  · refine sum_le_sum fun p hp => ?_
    obtain ⟨h,⟨_,he⟩,_⟩ := in_box.mp hp
    rw [full_real h he]
    linarith
  refine sum_le_sum fun p hp => ?_
  obtain ⟨h,⟨hl,he⟩,_⟩ := in_box.mp hp
  rw [half_real h (hL.trans_lt hl) he]
  linarith

lemma selection_value (L : ℕ) (b : ℕ → Prop) (x : ℝ) :
    minor L b x = log (radical (selection L b x):ℝ) := by
  rw [radical,Nat.cast_prod,log_prod]
  · rw [selection,sum_union (no_overlap _ _ _)]
    rfl
  exact fun p hp => Nat.cast_ne_zero.mpr ((selection_ok _ _ _).1 p hp).ne_zero

lemma Constraints.minorizes (h : Constraints A L C b) (hg : 0 < g)
    (hc : budget L b x ≤ g) : minor L b x ≤ log (optimum A g:ℝ) := by
  have hs := selection_ok L b x
  obtain ⟨n,ha,hd⟩ := h.lower hg hs
    (Nat.cast_le.mp ((selection_pay h.cutoff b x).trans hc))
  rw [selection_value]
  exact log_le_log (by exact_mod_cast radical_pos hs.1)
    (Nat.cast_le.mpr ((Nat.le_of_dvd (h.positive hg ha) hd).trans ((h.maximal hg).2 ha)))

end Extremal

end FrobDef
