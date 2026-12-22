import FrobDef.Level

/-!
A finite lcm ignores entries of infinite order.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

def finiteOrder (x : Ω) := if orderOf x = 0 then 1 else orderOf x

def period (S : Finset Ω) := (S ×ˢ S).lcm (fun t => finiteOrder (t.1 / t.2))

variable {S A : Finset Ω} {x y : Ω} {k n p : ℕ}

lemma finite_pos (x : Ω) : 0 < finiteOrder x := by
  unfold finiteOrder
  split <;> omega

lemma finite_eq (h : IsOfFinOrder x) : finiteOrder x = orderOf x :=
  if_neg (orderOf_pos_iff.mpr h).ne'

lemma finite_dvd : finiteOrder x ∣ n ↔ (IsOfFinOrder x → x^n = 1) := by
  by_cases h : IsOfFinOrder x
  · rw [finite_eq h,orderOf_dvd_iff_pow_eq_one,imp_iff_right h]
  · simp [finiteOrder,orderOf_eq_zero_iff.mpr h,h]

lemma finite_primitive (hn : 0 < n) (hz : IsPrimitiveRoot x n) :
    finiteOrder x = n := by
  rw [finiteOrder,← hz.eq_orderOf,if_neg hn.ne']

lemma period_pos (S : Finset Ω) : 0 < period S :=
  Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun _ _ => (finite_pos _).ne')

lemma ratio_dvd (hx : x ∈ S) (hy : y ∈ S) : finiteOrder (x/y) ∣ period S :=
  Finset.dvd_lcm (b := (x,y)) (s := S ×ˢ S) (f := fun t => finiteOrder (t.1/t.2)) (mem_product.mpr ⟨hx,hy⟩)

lemma period_dvd : period S ∣ n ↔ ∀ x ∈ S, ∀ y ∈ S, finiteOrder (x/y) ∣ n := by
  constructor
  · exact fun h _ hx _ hy => (ratio_dvd hx hy).trans h
  · intro h
    apply Finset.lcm_dvd_iff.mpr
    intro t ht
    exact h _ (mem_product.mp ht).1 _ (mem_product.mp ht).2

lemma period_mono (h : S ⊆ A) : period S ∣ period A :=
  period_dvd.mpr fun _ hx _ hy => ratio_dvd (h hx) (h hy)

lemma prime_power_lcm {a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) :
    p^k ∣ a.lcm b ↔ p^k ∣ a ∨ p^k ∣ b := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_pos ha hb).ne',
    hp.pow_dvd_iff_le_factorization ha.ne',hp.pow_dvd_iff_le_factorization hb.ne',
    Nat.factorization_lcm ha.ne' hb.ne',Finsupp.sup_apply,le_sup_iff]

lemma prime_power_entry {D : Type} {F : Finset D} {f : D → ℕ}
    (hp : p.Prime) (hk : 0 < k) (hpos : ∀ i, 0 < f i) (hd : p^k ∣ F.lcm f) :
    ∃ i ∈ F, p^k ∣ f i := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [lcm_empty] at hd
    exact False.elim ((one_lt_pow₀ hp.one_lt hk.ne').ne (Nat.eq_one_of_dvd_one hd).symm)
  | @insert i F _ ih =>
    rw [lcm_insert] at hd
    have h0 := Nat.pos_of_ne_zero (lcm_ne_zero_iff (s := F) (f := f) |>.mpr
      fun i _ => (hpos i).ne')
    rcases (prime_power_lcm hp (hpos i) h0).mp hd with h|h
    · exact ⟨i,mem_insert_self _ _,h⟩
    obtain ⟨j,hj,h⟩ := ih h
    exact ⟨j,mem_insert_of_mem hj,h⟩

lemma locate (hp : p.Prime) (hk : 0 < k) (hd : p^k ∣ period S) :
    ∃ x ∈ S, ∃ y ∈ S, IsOfFinOrder (x/y) ∧ p^k ∣ orderOf (x/y) := by
  obtain ⟨⟨x,y⟩,hxy,h⟩ := prime_power_entry hp hk (fun _ => finite_pos _) hd
  refine ⟨x,(mem_product.mp hxy).1,y,(mem_product.mp hxy).2,?_⟩
  change p^k ∣ finiteOrder (x/y) at h
  by_cases hf : IsOfFinOrder (x/y)
  · exact ⟨hf,finite_eq hf ▸ h⟩
  rw [finiteOrder,if_pos (orderOf_eq_zero_iff.mpr hf)] at h
  exact False.elim ((one_lt_pow₀ hp.one_lt hk.ne').ne (Nat.eq_one_of_dvd_one h).symm)

end FrobDef
