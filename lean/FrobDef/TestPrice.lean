import FrobDef.Prices
import FrobDef.SharpFields

/-!
Detect the discounted price on a multiplicity-one cyclotomic orbit at a large prime.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical

variable {q l k : ℕ} {x : Ω} {A : Multiset Ω}

lemma rigid_mark {F : BaseField} (hl : l.Prime) (hne : F.p ≠ l)
    (hw : Weil F.q x) (he : Fixed l x) (h : F.threshold < l) : Marked F.q x := by
  obtain ⟨ζ,hz⟩ := primitive hl.pos
  have hm : ∃ b : ℤ, ∃ j : ℕ, x = (b:Ω)*ζ^j ∧ b^2 = (F.q:ℤ) := by
    by_cases ht : 6^(2*F.q) < l
    · exact rigid hl hz hw he ht
    exact (F.sharp_rigid hl hz hw he hne h).2
  obtain ⟨b,j,hx,hb⟩ := hm
  have hq := F.hq
  have hc : (b : Ω)^2 = F.q := by exact_mod_cast hb
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨l,hl.pos,?_⟩
  rw [angle,hx,mul_pow,hc,mul_div_cancel_left₀ _ (cast_ne hq),← pow_mul,
    ← pow_mul,mul_comm j,pow_mul]
  rw [mul_comm 2 l,pow_mul,hz.pow_eq_one,one_pow,one_pow]

namespace BaseField

def Consistent (F : BaseField) (A : Multiset Ω) : Prop :=
  ∀ x ∈ A, F.IndexOK x (A.count x)

variable (F : BaseField) {J : Family}

lemma discount_of_simple (hl : l.Prime) (h5 : 5 ≤ l) (hne : F.p ≠ l)
    (ha : Sound F.q A) (hJ : F.Matches J A) (hi : F.Consistent A)
    (hx : x ∈ A) (hm : Marked F.q x) (he : fixes x = level (l^(k+1)))
    (hc : A.count x = 1) : F.Discount J l := by
  refine ⟨fixed_marked_even F.hp hl hne he.ge hm,
    F.no_ordinary hJ hx (ha.nz hx) hm,?_⟩
  have ho := hi x hx
  rw [hc] at ho
  have hh := F.forced_even (ha.nz hx) hm ho
  have hn := pow_pos hl.pos (k+1)
  obtain ⟨ζ,hz⟩ := primitive hn
  have hco := ((Nat.coprime_primes F.hp hl).mpr hne).pow_right (k+1)
  have hw : width F.place.D x = residueOrder F.p (l^(k+1)) := by
    rw [← local_degree F.place F.hp hco hn hz,width,width,he,level_eq hz hn]
  rw [hw] at hh
  exact (parity_lift F.place F.hp hl hne (by omega) k).mp hh

lemma test_price (hl : l.Prime) (h5 : 5 ≤ l) (hne : F.p ≠ l)
    (ha : Sound F.q A) (hJ : F.Matches J A) (hi : F.Consistent A)
    (hx : x ∈ A) (he : enriched ⊤ (l^(k+1)) x)
    (hm : Fixed (l^(k+1)) x → Marked F.q x) :
    F.amount J l (l^(k+1)) ≤ volume A x := by
  rcases le_or_gt (2 * (l^(k+1)).totient) (volume A x) with h|h
  · exact (F.amount_le J _ _).trans h
  have hn := pow_pos hl.pos (k+1)
  obtain ⟨he',hc⟩ := tight_field hx he hn h
  have hd := F.discount_of_simple hl h5 hne ha hJ hi hx (hm he'.ge) he' hc
  rw [amount,if_pos hd,← level_index hn,← he']
  exact volume_le hx

end BaseField

end FrobDef
