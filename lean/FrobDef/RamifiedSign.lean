import FrobDef.LocalChoice

/-!
The sign obstruction at the ramified prime. The quotient by the rational prime may have
nilpotents. Taking the prime powers first makes the two conjugates equal there.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open Polynomial
open scoped Classical

variable {l q : ℕ} {x y z : Ω}

lemma integral_conjugate (hx : IsIntegral ℤ x) (hy : y ∈ block ⊤ x) :
    IsIntegral ℤ y := by
  obtain ⟨σ,_,rfl⟩ := mem_block.mp hy
  exact hx.map (σ.restrictScalars ℤ)

lemma same_power_mod {R : Type} [CommRing R] [Nontrivial R] [CharP R l] [Fact l.Prime]
    (f : Integers →ₐ[ℤ] R) (hx : Fixed l x)
    (u v : Integers) (hu : u.val = x) (hv : v.val ∈ block ⊤ x) :
    f u ^ l = f v ^ l := by
  have hp : l.Prime := Fact.out
  obtain ⟨ζ,hz⟩ := primitive hp.pos
  have hi : IsIntegral ℤ x := hu ▸ (show IsIntegral ℤ u.val from u.property)
  obtain ⟨P,hP⟩ := integral_expansion (k := 1) hp (by simpa using hz) (by simpa using hx) hi
  let a : Integers := ⟨ζ,hz.isIntegral hp.pos⟩
  obtain ⟨σ,_,hσ⟩ := mem_block.mp hv
  let b : Integers := ⟨σ ζ,integral_conjugate (hz.isIntegral hp.pos)
    (mem_block.mpr ⟨σ,trivial,rfl⟩)⟩
  let j : Integers →ₐ[ℤ] Ω := (integralClosure ℤ Ω).val
  have inj : Function.Injective j := Subtype.val_injective
  have ea : j a = ζ := rfl
  have eb : j b = σ ζ := rfl
  have ha : a^l = 1 := inj (by rw [map_pow,ea,hz.pow_eq_one,map_one])
  have hb : b^l = 1 := inj (by rw [map_pow,eb,← map_pow,hz.pow_eq_one,map_one,map_one])
  have he : u = aeval a P := inj (by rw [← aeval_algHom_apply,ea,hP]; exact hu)
  have hg : v = aeval b P := by
    apply inj
    rw [← aeval_algHom_apply,eb]
    change v.val = aeval ((σ.restrictScalars ℤ).toAlgHom ζ) P
    rw [aeval_algHom_apply,hP]; exact hσ.symm
  rw [he,hg,← aeval_algHom_apply,← aeval_algHom_apply,
    ← eval_frobenius,← eval_frobenius,← map_pow,← map_pow,ha,hb]

lemma opposite_dvd {R : Type} [CommRing R] [CharP R l]
    (f : Integers →ₐ[ℤ] R) {u v b : Integers} (hu : u^l = -v^l) (hb : b*u = q)
    (h : f u ^ l = f v ^ l) : l ∣ 2*q^l := by
  have he : f u ^ l = -(f u ^ l) := by
    calc
      _ = -(f v ^ l) := by rw [← map_pow,hu,map_neg,map_pow]
      _ = _ := by rw [h]
  have ht : 2 * (f u ^ l) = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp he
  apply (CharP.cast_eq_zero_iff R l _).mp
  rw [Nat.cast_mul,Nat.cast_pow,← map_natCast f q,← hb,map_mul,mul_pow,
    mul_left_comm,Nat.cast_ofNat,ht,mul_zero]

lemma not_opposite (hp : l.Prime) (h5 : 5 ≤ l) (hn : ¬ l ∣ q)
    (hw : Weil q x) (hx : Fixed l x) (hy : y ∈ block ⊤ x) : x^l ≠ -y^l := by
  intro he
  have hv : IsIntegral ℤ (mate q x) := integral_conjugate hw.integral (mate_in hw)
  let u : Integers := ⟨x,hw.integral⟩
  let v : Integers := ⟨y,integral_conjugate hw.integral hy⟩
  let b : Integers := ⟨mate q x,hv⟩
  have e₁ : u^l = -v^l := by
    apply Subtype.ext
    simpa [u,v] using he
  have e₂ : b*u = q := by
    apply Subtype.ext
    simpa [u,b] using mate_mul q hw.nz
  let I : Ideal Integers := Ideal.span {(l : Integers)}
  have ht : I ≠ ⊤ := fun h => prime_nonunit hp (Ideal.span_singleton_eq_top.mp h)
  letI : Nontrivial (Integers ⧸ I) := Ideal.Quotient.nontrivial ht
  letI : Fact l.Prime := ⟨hp⟩
  let f := (Ideal.Quotient.mk I).toIntAlgHom
  letI : CharP (Integers ⧸ I) l := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast f l]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))
  have h := same_power_mod f hx u v rfl hy
  rcases hp.dvd_mul.mp (opposite_dvd f e₁ e₂ h) with d|d
  · have := Nat.le_of_dvd (by decide : 0 < 2) d; omega
  exact hn (hp.dvd_of_dvd_pow d)

end FrobDef
