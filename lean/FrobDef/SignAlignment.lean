import FrobDef.SignTest

/-!
One sign per incoming orbit suffices against all the old roots.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
variable {l q m n : ℕ} {x y z : Ω} {A B C : Multiset Ω} {F : BaseField} {J : Family}

lemma old_power (ha : Sound F.q A) (hd : dEnd A ∣ m) (hy : y ∈ A)
    (hx : Fixed l x) (hx0 : x ≠ 0) (ht : IsOfFinOrder (x/y)) : Fixed l (y^m) := by
  intro σ hs
  have hv := move_order σ ht
  rw [mem_fixes.mp (hx hs)] at hv
  have ho := join_order (inv_order hv) ht hx0
  have hy' := ha.closed hy (mem_block.mpr ⟨σ,trivial,rfl⟩)
  rw [mem_fixes,map_pow]
  exact (power_eq_of_order (ha.nz hy)).mp (end_dvd.mp hd _ hy' y hy) ho

def Oriented (A : Multiset Ω) (n : ℕ) (x : Ω) :=
  ∀ y ∈ A, IsOfFinOrder (x/y) → x^n = y^n

lemma orient (ha : Sound F.q A) (hd : dEnd A ∣ m) (hx : Fixed l x)
    (hx0 : x ≠ 0) (ht : IsOfFinOrder (x/y)) (hy : y ∈ A) (hl : 0 < l) :
    x^(m*l) = y^(m*l) ∨ x^(m*l) = -y^(m*l) := by
  have hf := (hx.pow m).div (old_power ha hd hy hx hx0 ht)
  have he := no_extra (Nat.mul_pos (by decide : 0 < 2) hl) (dvd_mul_right _ _)
    (hf.raise (dvd_mul_left _ _))
  have h₀ := pow_ne_zero m (ha.nz hy)
  rw [power_eq_of_order h₀] at he
  have hu := he (by rw [← div_pow]; exact ht.pow)
  rwa [mul_comm 2 l,pow_mul (x^m),pow_mul (y^m),← pow_mul x,← pow_mul y,
    sq_eq_sq_iff_eq_or_eq_neg] at hu

lemma from_match (ha : Sound F.q A) (hd : dEnd A ∣ m) (hy : y ∈ A)
    (hm : 0 < m) (hl : 0 < l) (he : x^(m*l) = y^(m*l)) :
    Oriented A (m*l) x := by
  intro z hz h
  have ht : IsOfFinOrder (y/z) := by
    apply IsOfFinOrder.of_pow (n := m*l) _ (Nat.mul_pos hm hl).ne'
    rw [div_pow,← he,← div_pow]
    exact h.pow
  rw [he]
  exact (power_eq_of_order (ha.nz hz)).mp
    ((end_dvd.mp hd _ hy _ hz).trans (dvd_mul_right _ _)) ht

lemma orient_test (ha : Sound F.q A) (hd : dEnd A ∣ m)
    (ht : F.Test J l x) (ho : Odd (m*l)) :
    ∃ z, F.Test J l z ∧ Oriented A (m*l) z := by
  by_cases h : Oriented A (m*l) x
  · exact ⟨_,ht,h⟩
  have hpos : 0 < m*l := by obtain ⟨k,hk⟩ := ho; omega
  have hm : 0 < m := Nat.pos_of_dvd_of_pos (dvd_mul_right _ _) hpos
  have hl : 0 < l := Nat.pos_of_dvd_of_pos (dvd_mul_left _ _) hpos
  unfold Oriented at h
  push Not at h
  obtain ⟨y,hy,he,hn⟩ := h
  have hg := (orient ha hd ht.2.1.ge ht.1.nz he hy hl).resolve_left hn
  exact ⟨_,ht.neg,from_match ha hd hy hm hl (by rw [ho.neg_pow,hg,neg_neg])⟩

end FrobDef
