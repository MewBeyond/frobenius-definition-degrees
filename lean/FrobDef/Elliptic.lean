import FrobDef.Discrepancy

/-!
In dimension one the two distinct labels have normalized product one, even if their
values coincide.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
variable {A B : Multiset Ω} {x y z : Ω} {q n : ℕ}

lemma pair_allowed (x y : Ω) : y ∈ ({x,y} : Multiset Ω).erase x := by
  change y ∈ (x ::ₘ {y} : Multiset Ω).erase x
  rw [Multiset.erase_cons_head]; exact Multiset.mem_singleton_self _

lemma two_label_product (h : A.card = 2) (hx : x ∈ A) (hy : y ∈ A.erase x) :
    x*y = A.prod := by
  have he : A.erase x = {y} := by
    symm
    apply Multiset.eq_of_le_of_card_le (Multiset.singleton_le.mpr hy)
    rw [Multiset.card_erase_of_mem hx,h,Multiset.card_singleton]
    decide
  have ha := Multiset.cons_erase hx
  rw [he] at ha
  rw [← ha,Multiset.prod_cons,Multiset.prod_singleton]

lemma ns_one (hq : 0 < q) (h : A.card = 2) (hp : A.prod = (q : Ω)) :
    dNS q A = 1 := by
  apply Nat.eq_one_of_dvd_one
  apply ns_dvd.mpr
  intro x hx y hy
  rw [pairValue,two_label_product h hx hy,hp,div_self (cast_ne hq),finite_one]

lemma reciprocal_pair (h : Sound q A) (ha : A.card = 2) (hp : A.prod = (q : Ω))
    (hx : x ∈ A) : A = {x,mate q x} := by
  have hc : (A.erase x).card = 1 := by rw [Multiset.card_erase_of_mem hx,ha]; rfl
  obtain ⟨y,he⟩ := Multiset.card_eq_one.mp hc
  have hy : y ∈ A.erase x := he.symm ▸ Multiset.mem_singleton_self _
  have hm : mate q x = y := (div_eq_iff (h.nz hx)).mpr
    (by rw [mul_comm y,two_label_product ha hx hy,hp])
  have hh := Multiset.cons_erase hx
  rw [he] at hh; rw [hm]
  exact hh.symm

end FrobDef
