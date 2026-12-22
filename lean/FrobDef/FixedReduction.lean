import FrobDef.RamifiedSign

/-!
Iterating Frobenius on the cyclotomic order gives a direct descent for values in the
normalized extension of the prime valuation.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open Polynomial

variable {l p m : ℕ} {ζ x : Ω}

lemma eval_invariant {R : Type} [CommRing R] [ExpChar R p] (a : ℕ)
    (P : ℤ[X]) (x : R) (h : x^(p^a) = x) : aeval x P ^ (p^a) = aeval x P := by
  let f := (iterateFrobenius R p a).toIntAlgHom
  change f (aeval x P) = aeval x P
  rw [← aeval_algHom_apply,show f x = x from h]

lemma iterate_divisible {R : Type} [CommRing R] (hp : p.Prime)
    (hn : ¬ IsUnit (p : R)) (P : ℤ[X]) (z : R) (a : ℕ) (h : z^(p^a) = z) :
    (p : R) ∣ aeval z P - (aeval z P)^(p^a) := by
  let I : Ideal R := Ideal.span {(p : R)}
  have he : I ≠ ⊤ := fun e => hn (Ideal.span_singleton_eq_top.mp e)
  letI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial he
  letI : Fact p.Prime := ⟨hp⟩
  let f := (Ideal.Quotient.mk I).toIntAlgHom
  have eq (x : R) : f x = 0 ↔ (p : R) ∣ x :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  letI : CharP (R ⧸ I) p :=
    (CharP.charP_iff_prime_eq_zero hp).mpr (by rw [← map_natCast f p,eq])
  rw [← eq,map_sub,map_pow,← aeval_algHom_apply,
    eval_invariant a _ (f z) (by rw [← map_pow,h]),sub_self]

lemma integral_step (hp : p.Prime) (hl : l.Prime) (hn : p ≠ l)
    (hx : Fixed l x) (hi : IsIntegral ℤ x) :
    ∃ y : Ω, IsIntegral ℤ y ∧ Fixed l y ∧ x - x^(p^l.totient) = p*y := by
  obtain ⟨ζ,hz⟩ := primitive hl.pos
  obtain ⟨P,hP⟩ := integral_expansion (k := 1) hl (by simpa using hz) (by simpa using hx) hi
  have hm : p^l.totient % l = 1 % l := Nat.ModEq.pow_totient ((Nat.coprime_primes hp hl).mpr hn)
  have ht : ζ^(p^l.totient) = ζ := by rw [← root_mod hz,hm,root_mod hz,pow_one]
  let z : Integers := ⟨ζ,hz.isIntegral hl.pos⟩
  let f : Integers →ₐ[ℤ] Ω := (integralClosure ℤ Ω).val
  have inj : Function.Injective f := Subtype.val_injective
  have hh : f z = ζ := rfl
  obtain ⟨y,hy⟩ := iterate_divisible hp (prime_nonunit hp) P z l.totient
    (inj (by rw [map_pow,hh,ht]))
  have he := congrArg f hy
  rw [map_sub,map_pow,← aeval_algHom_apply,hh,hP,map_mul,map_natCast] at he
  refine ⟨f y,y.property,?_,he⟩
  intro σ hs
  rw [mem_fixes]
  apply mul_left_cancel₀ (cast_ne hp.pos)
  rw [← he,← map_natCast σ p,← map_mul,← he,map_sub,map_pow,mem_fixes.mp (hx hs)]

end FrobDef
