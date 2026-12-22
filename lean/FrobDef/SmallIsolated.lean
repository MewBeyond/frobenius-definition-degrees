import FrobDef.SeparatePeriods
import FrobDef.TraceTable

/-!
With at most two remaining labels, the unmarked part cannot absorb a nontrivial order.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000
open scoped Classical
variable {A : Multiset Ω} {x : Ω} {q g : ℕ}

lemma Isolated.low_dimension (h : Isolated q A x) (a : Sound q A)
    (hs : A.card = 2*g) (hd : A.prod = (q:Ω)^g) (hg : g ≤ 2) :
    dNS q A = 1 := by
  have hn := Multiset.card_pos.mpr (show A ≠ 0 by
    intro e
    have H := h.1
    rw [e] at H
    exact Multiset.notMem_zero _ H)
  have hp := a.positive
  rcases show g = 1 ∨ g = 2 by omega with hg'|hg'
  · exact ns_one hp (by omega) (by rw [hd,hg',pow_one])
  let U := A.filter (Marked q)
  let V := A.filter (fun v => ¬ Marked q v)
  have hw : U + V = A := Multiset.filter_add_not _ _
  have hσ : Separated q U V :=
    ⟨fun _ hu => (Multiset.mem_filter.mp hu).2,fun _ hv => (Multiset.mem_filter.mp hv).2⟩
  have hu : U = {x,mate q x} := h.labels a
  have h₁ : U.card = 2 := by rw [hu,Multiset.card_pair]
  have h₂ : U.prod = q := by rw [hu,Multiset.prod_pair,mate,mul_div_cancel₀ _ (a.nz h.1)]
  rw [← hw,Multiset.card_add,h₁] at hs
  rw [← hw,Multiset.prod_add,h₂,hg',sq] at hd
  have hv := mul_left_cancel₀ (cast_ne hp) hd
  have hc : Sound q (U+V) := by rw [hw]; exact a
  rw [← hw,hσ.classes hc,ns_one hp h₁ h₂,ns_one hp (by omega) hv,Nat.lcm_one_left]

lemma Isolated.ratio_dvd (h : Isolated q A x) (a : Sound q A) :
    dEnd A / dNS q A ∣ orderOf (angle q x) := by
  have hn : 0 < dNS q A := span_pos _
  apply Nat.dvd_of_mul_dvd_mul_left hn
  rw [Nat.mul_div_cancel' a.divides,h.formula a]
  exact Nat.lcm_dvd_mul _ _

end FrobDef
