import FrobDef.Reduction
import FrobDef.Marks

/-!
An elementary substitute for the unramified valuation test. A square cannot be a prime
times a root of unity in these fields.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {p l k f : ℕ} {z x y : Ω}

lemma no_prime_multiple (hp : p.Prime) (hy : IsIntegral ℤ y) (he : x = p*y)
    (ht : IsOfFinOrder x) : False := by
  have h0 := orderOf_pos_iff.mpr ht
  let b := orderOf x - 1
  have hx := (IsPrimitiveRoot.orderOf x).isIntegral h0
  have h : (p : Ω)*(y * x^b) = 1 := by
    rw [← mul_assoc,← he,← pow_succ',show b+1 = orderOf x by unfold b; omega,
      pow_orderOf_eq_one]
  have hd : (p : Integers) ∣ (1 : Integers) := by
    refine ⟨⟨y * x^b,hy.mul (hx.pow _)⟩,?_⟩
    apply Subtype.ext
    simpa using h.symm
  exact prime_nonunit hp (isUnit_of_dvd_one hd)

lemma no_ramification (hp : p.Prime) (hl : l.Prime) (h : p ≠ l) (hx : Fixed (l^k) x)
    (he : x^2 = p*z) (ht : IsOfFinOrder z) : False := by
  obtain ⟨ζ,hz⟩ := primitive (pow_pos hl.pos k)
  obtain ⟨σ,_,hs⟩ := move_generator (pow_pos hl.pos _) hz (full_top _)
    (((Nat.coprime_primes hp hl).mpr h).pow_right _)
  have hi := (IsPrimitiveRoot.orderOf z).isIntegral (orderOf_pos_iff.mpr ht)
  have hi' : IsIntegral ℤ x := IsIntegral.of_pow (by decide : 0 < 2) (by
    rw [he]; exact (nat_int p).mul hi)
  have h0 : ∃ y : Ω, IsIntegral ℤ y ∧ x^p = p*y := by
    refine ⟨z*x^(p-2),hi.mul (hi'.pow _),?_⟩
    rw [← mul_assoc,← he,← pow_add,Nat.add_sub_of_le hp.two_le]
  obtain ⟨y,hy,hy'⟩ := frobenius_multiple hp hl hz hx hi' hs h0
  have he' : σ z = p*y^2 := by
    have hc := congrArg σ he
    rw [map_pow,map_mul,map_natCast,hy',mul_pow] at hc
    apply mul_left_cancel₀ (cast_ne hp.pos)
    rw [← hc,sq (p : Ω),mul_assoc]
  refine no_prime_multiple hp (hy.pow _) he' ?_
  obtain ⟨n,hn,hn'⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by rw [← map_pow,hn',map_one]⟩

lemma fixed_marked_even (hp : p.Prime) (hl : l.Prime) (h : p ≠ l)
    (hx : Fixed (l^k) x) (hm : Marked (p^f) x) : Even f := by
  rcases Nat.even_or_odd f with h' | ⟨a,rfl⟩
  · exact h'
  have h0 := cast_ne hp.pos
  let w := x/(p : Ω)^a
  have hw : Fixed (l^k) w := by
    intro σ hσ
    rw [mem_fixes]; unfold w
    rw [map_div₀,map_pow,map_natCast,mem_fixes.mp (hx hσ)]
  apply False.elim
  refine no_ramification hp hl h hw ?_ hm
  unfold w angle
  rw [Nat.cast_pow,pow_succ (p : Ω),mul_comm 2 a,pow_mul (p : Ω),div_pow]
  field_simp

end FrobDef
