import FrobDef.RamifiedSign

/-!
A torsion ratio inside one prime cyclotomic orbit has trivial prime-th power when the
prime is odd and different from the characteristic.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
variable {l q m n : ℕ} {x y z : Ω} {A B C : Multiset Ω} {F : BaseField} {J : Family}

lemma inv_order {x y : Ω} (h : IsOfFinOrder (x/y)) : IsOfFinOrder (y/x) := by
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by rw [← inv_div,inv_pow,he,inv_one]⟩

lemma move_order (σ : Γ) (h : IsOfFinOrder (x/y)) : IsOfFinOrder (σ x / σ y) := by
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by rw [← map_div₀,← map_pow,he,map_one]⟩

lemma join_order (h : IsOfFinOrder (x/y)) (g : IsOfFinOrder (y/z)) (hy : y ≠ 0) :
    IsOfFinOrder (x/z) := by
  simpa only [div_mul_div_cancel₀ hy] using h.mul g

lemma power_eq_of_order (hy : y ≠ 0) :
    finiteOrder (x/y) ∣ m ↔ (IsOfFinOrder (x/y) → x^m = y^m) := by
  rw [finite_dvd,div_pow,div_eq_one_iff_eq (pow_ne_zero _ hy)]

lemma conjugate_period (hp : l.Prime) (h5 : 5 ≤ l) (hn : ¬ l ∣ q)
    (hw : Weil q x) (hx : Fixed l x) (hy : y ∈ block ⊤ x) : finiteOrder (x/y) ∣ l := by
  have hy' := clean_block ⊤ hw.nz y hy
  have hh := no_extra (Nat.mul_pos (by decide : 0 < 2) hp.pos) (dvd_mul_right _ _)
    ((hx.div (hx.transport hy)).raise (dvd_mul_left _ _))
  rw [power_eq_of_order hy'] at hh ⊢
  intro h
  have he := hh h
  rw [mul_comm,pow_mul,pow_mul,sq_eq_sq_iff_eq_or_eq_neg] at he
  exact he.resolve_right (not_opposite hp h5 hn hw hx hy)

theorem internal_period (hp : l.Prime) (h5 : 5 ≤ l) (hn : ¬ l ∣ q)
    (hw : Weil q x) (hx : Fixed l x) : dEnd (block ⊤ x).val ∣ l := by
  refine end_dvd.mpr fun y hy z hz => ?_
  have hy' : y ∈ block ⊤ x := hy
  have hw' : Weil q y := by
    refine ⟨clean_block _ hw.nz _ hy',integral_conjugate hw.integral hy',?_⟩
    obtain ⟨σ,_,rfl⟩ := mem_block.mp hy'
    exact fun ι => hw.absolute (ι.comp σ.toAlgHom)
  exact conjugate_period hp h5 hn hw' (hx.transport hy') (by rw [block_eq hy']; exact hz)

end FrobDef
