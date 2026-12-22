import FrobDef.Isolated

/-!
In an isolated pair the normalized square has degree at most two. The totient bound
leaves just four nontrivial orders.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
variable {A B : Multiset Ω} {x y z : Ω} {q n : ℕ}

def Exception (r : ℕ) : Prop := r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 6

def QuotientValue (d : ℕ) : Prop := d = 1 ∨ Exception d

lemma half_price {p k : ℕ} (h : p.Prime) :
    p^(k+1) ≤ 2 * (p^(k+1)).totient := by
  rw [Nat.totient_prime_pow_succ h,pow_succ,mul_left_comm]
  exact Nat.mul_le_mul_left _ (by have := h.two_le; omega)

lemma part_cap {p : ℕ} (h : p ∈ n.primeFactors) :
    part n p ≤ 2 * (part n p).totient :=
  half_price (primes_of _ _ h)

lemma tiny_totient (hn : 0 < n) (ht : n.totient ≤ 2) : QuotientValue n := by
  have h : n ∣ 12 := by
    apply whole_dvd hn
    intro p hp
    have he := part_cap hp
    have hh := Nat.le_of_dvd (Nat.totient_pos.mpr hn) (Nat.totient_dvd_of_dvd (part_dvd hp))
    have h0 := Nat.pos_of_dvd_of_pos (part_dvd hp) hn
    have h1 : part n p ≤ 4 := by omega
    generalize part n p = a at h0 h1 ⊢
    interval_cases a <;> decide
  have hm := Nat.le_of_dvd (by decide : 0 < 12) h
  revert ht
  unfold QuotientValue Exception
  interval_cases n <;> decide

lemma Isolated.degree_bound (h : Isolated q A x) (a : Sound q A) : degree x ≤ 2 := by
  obtain ⟨hx,hm,_,_,_,he⟩ := h
  have hs : block ⊤ x ⊆ {x,mate q x} := by
    intro y hy
    rw [mem_insert,mem_singleton]
    exact he y (a.closed hx hy) (hm.move hy)
  rw [← block_size]
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (by rw [card_singleton]))

lemma angle_degree (q : ℕ) (x : Ω) : degree (angle q x) ∣ degree x := by
  refine Subgroup.index_dvd_of_le (show fixes x ≤ fixes (angle q x) from ?_)
  intro σ hs
  rw [mem_fixes,angle_map,mem_fixes.mp hs]

lemma Isolated.orders (h : Isolated q A x) (a : Sound q A) :
    Exception (orderOf (angle q x)) := by
  have hp := orderOf_pos_iff.mpr h.2.1
  have he := width_of_primitive (IsPrimitiveRoot.orderOf _) hp
  have hh := (Nat.le_of_dvd (degree_pos x) (angle_degree q x)).trans (h.degree_bound a)
  rw [he] at hh
  rcases tiny_totient hp hh with e|e
  · have h1 := (angle_one a.positive).mp (orderOf_eq_one_iff.mp e)
    exact False.elim (h.2.2.1 ((mate_eq (a.nz h.1)).mpr h1))
  exact e

end FrobDef
