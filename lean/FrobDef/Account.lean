import FrobDef.Products

/-!
Local choices are independent for different primes. The ledger is balanced first along
the prime rows and then on each receiving orbit.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {G : GroupQ} {R r p u v : ℕ} {F : Finset ℕ} {A : Finset Ω}
    {x y : Ω} {W : Ω → ℕ} {cost : ℕ → ℕ}

def Funds (G : GroupQ) (R r : ℕ) (W : Ω → ℕ) (p : ℕ) (x : Ω) (a : ℕ) :=
  a ≤ W x ∧ ∃ z, 2*r ≤ z ∧ a ≤ r*z ∧ Admissible G R p x z

def Row (G : GroupQ) (R r : ℕ) (W : Ω → ℕ) (p : ℕ) (A : Finset Ω) (c : ℕ) :=
  ∃ a : Ω → ℕ, c ≤ ∑ x ∈ A, a x ∧ ∀ x ∈ A, a x ≠ 0 → Funds G R r W p x (a x)

lemma alone (hx : x ∈ A) (h : Funds G R r W p x u) : Row G R r W p A u := by
  classical
  refine ⟨fun y => if y = x then u else 0,?_,?_⟩
  · rw [sum_ite_eq' _ x (fun _ => u),if_pos hx]
  intro y _ hy
  by_cases he : y = x
  · simpa [he] using h
  simp [he] at hy

lemma together (hx : x ∈ A) (hy : y ∈ A) (e : x ≠ y)
    (hu : Funds G R r W p x u) (hv : Funds G R r W p y v) :
    Row G R r W p A (u+v) := by
  classical
  refine ⟨fun z => (if z = x then u else 0) + (if z = y then v else 0),?_,?_⟩
  · rw [sum_add_distrib,sum_ite_eq' _ x (fun _ => u),sum_ite_eq' _ y (fun _ => v),
      if_pos hx,if_pos hy]
  intro z _ hz
  by_cases h : z = x
  · simpa [h,e] using hu
  by_cases h' : z = y
  · simpa [h',e.symm] using hv
  simp [h,h'] at hz

lemma balance (s : Primes F) (hr : 0 < R) (h : Full G R) (hr' : 1 ≤ r)
    (hw : width G x ≤ W x) {a : ℕ → ℕ}
    (ok : ∀ p ∈ F, Funds G R r W p x (a p)) :
    ∑ p ∈ F, a p ≤ W x := by
  classical
  rcases lt_or_ge F.card 2 with hf|hf
  · rcases F.eq_empty_or_nonempty with he|he
    · simp [he]
    obtain ⟨p,rfl⟩ := card_eq_one.mp (by have := card_pos.mpr he; omega : F.card = 1)
    rw [sum_singleton]; exact (ok p (mem_singleton_self _)).1
  choose! z hz ha he using fun p hp => (ok p hp).2
  refine (sum_le_sum ha).trans ?_
  rw [← mul_sum]
  exact (double_sum hr' hz hf).trans ((simultaneous s hr h he).trans hw)

lemma allocation (s : Primes F) (hr : 0 < R) (h : Full G R) (hr' : 1 ≤ r)
    (hw : ∀ x ∈ A, width G x ≤ W x)
    (ok : ∀ p ∈ F, Row G R r W p A (cost p)) :
    ∑ p ∈ F, cost p ≤ ∑ x ∈ A, W x := by
  classical
  unfold Row at ok
  choose! a ha he using ok
  refine (sum_le_sum ha).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun x hx => ?_
  rw [← sum_filter_of_ne (p := fun p => a p x ≠ 0) (fun _ _ e => e)]
  apply balance (s.sub (filter_subset _ _)) hr h hr' (hw x hx)
  intro p hp
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  exact he p h1 x hx h2

end FrobDef
