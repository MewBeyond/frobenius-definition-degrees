import FrobDef.Parity

/-!
A marked root has torsion normalized square. Torsion partners of a marked root are
marked as well.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {x y : Ω} {q n : ℕ}

lemma finite_inv {x : Ω} (h : IsOfFinOrder x) : IsOfFinOrder x⁻¹ := by
  obtain ⟨m,hm,he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,by rw [inv_pow,he,inv_one]⟩

lemma finite_div (hx : IsOfFinOrder x) (hy : IsOfFinOrder y) : IsOfFinOrder (x/y) := by
  rw [div_eq_mul_inv]; exact hx.mul (finite_inv hy)

lemma Marked.move (h : Marked q x) {G : GroupQ} (hy : y ∈ block G x) : Marked q y := by
  obtain ⟨σ,_,rfl⟩ := mem_block.mp hy
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by rw [← angle_map,← map_pow,he,map_one]⟩

lemma mate_angle (hq : 0 < q) (hx : x ≠ 0) : angle q (mate q x) = (angle q x)⁻¹ := by
  have hn := cast_ne hq
  rw [angle,mate,angle]
  field_simp

def pairValue (q : ℕ) (x y : Ω) := x*y/(q : Ω)

lemma pair_mate (hx : x ≠ 0) (hq : 0 < q) (y : Ω) : pairValue q y (mate q x) = y/x := by
  have hn := cast_ne hq
  rw [pairValue,mate]
  field_simp

lemma pair_self (q : ℕ) (x : Ω) : pairValue q x x = angle q x := by rw [pairValue,angle,sq]

lemma angle_ratio (hq : 0 < q) (x y : Ω) :
    angle q x / angle q y = (x/y)^2 := by
  rw [angle,angle,div_div_div_cancel_right₀ (cast_ne hq),div_pow]

lemma marked_ratio (hq : 0 < q) (hx : Marked q x) (hy : Marked q y) :
    IsOfFinOrder (x/y) :=
  IsOfFinOrder.of_pow ((angle_ratio hq x y) ▸ finite_div hx hy : IsOfFinOrder ((x/y)^2))
    (by decide)

lemma marked_pair (hx : Marked q x) (hy : Marked q y) :
    IsOfFinOrder (pairValue q x y) := by
  have he : pairValue q x y ^ 2 = angle q x * angle q y := by
    simp only [pairValue,angle,div_pow,mul_pow,div_mul_div_comm]
    ring
  apply IsOfFinOrder.of_pow (n := 2) _ (by decide)
  rw [he]
  exact IsOfFinOrder.mul hx hy

lemma marked_transfer (hy : Marked q y) (h : IsOfFinOrder (x/y)) (hn : y ≠ 0) :
    Marked q x := by
  have e : angle q x = (x/y)^2 * angle q y := by
    rw [angle,angle,div_pow,← mul_div_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  unfold Marked
  rw [e]; exact h.pow.mul hy

end FrobDef
