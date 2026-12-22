import FrobDef.SingerQuotient

/-!
Identify roots with residues through a primitive root in characteristic p. Each nonzero
difference occurs exactly once.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
namespace Singer

variable {F : BaseField} {l q : ℕ} {K : Type} [Field K] {z c u v : K}
    {ζ x : Ω}

lemma reduce_primitive (hp : l.Prime) (hn : F.p ≠ l) (hz : IsPrimitiveRoot ζ l) :
    IsPrimitiveRoot (F.place.red ζ) l := by
  have hnp : ¬ F.p ∣ l := F.hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes F.hp hp).mpr hn)
  have h : (F.place.red ζ)^l = 1 := by
    rw [← F.place.red_pow (hz.isIntegral hp.pos),hz.pow_eq_one,F.place.red_one]
  refine IsPrimitiveRoot.mk_of_lt _ hp.pos h ?_
  intro k hk hl he
  have hg := F.place.away hp.pos hnp (x := ζ^k)
    (by rw [pow_right_comm,hz.pow_eq_one,one_pow]) (by rw [F.place.red_pow (hz.isIntegral hp.pos),he])
  exact hl.not_ge (Nat.le_of_dvd hk (hz.dvd_of_pow_eq_one _ hg))

def letter (u : K) (i : ZMod l) : K := u^i.val

lemma mod_exp (h : IsPrimitiveRoot u l) (a : ℕ) : u^(a%l) = u^a := by
  calc
    _ = u^(a%l+l*(a/l)) := by rw [pow_add,pow_mul,h.pow_eq_one,one_pow,mul_one]
    _ = _ := by rw [Nat.mod_add_div]

variable [NeZero l]

lemma plus (h : IsPrimitiveRoot u l) (i j : ZMod l) :
    letter u (i+j) = letter u i * letter u j := by
  rw [letter,ZMod.val_add,mod_exp h,pow_add]
  rfl

lemma inject (h : IsPrimitiveRoot u l) : Function.Injective (letter (l := l) u) :=
  fun i j he => ZMod.val_injective l (h.pow_inj (ZMod.val_lt i) (ZMod.val_lt j) he)

lemma prim (hp : l.Prime) (h : IsPrimitiveRoot u l) {i : ZMod l} (hi : i ≠ 0) :
    IsPrimitiveRoot (letter u i) l := by
  apply h.pow_of_coprime
  exact (hp.coprime_iff_not_dvd.mpr fun hd => (ZMod.val_lt i).not_ge
    (Nat.le_of_dvd (Nat.pos_of_ne_zero ((ZMod.val_ne_zero i).mpr hi)) hd)).symm

variable [CharP K F.p]

lemma unique_pair (he : l = F.q^2+F.q+1) (hp : l.Prime) (h : IsPrimitiveRoot u l)
    {i : ZMod l} (hi : i ≠ 0) :
    ∃! j : ZMod l, Line F.q (letter u j) ∧ Line F.q (letter u (j+i)) := by
  obtain ⟨z,⟨hz,hv⟩,hu⟩ := ratio he (prim hp h hi)
  obtain ⟨b,hb,hb'⟩ := h.eq_pow_of_pow_eq_one (on_circle he hz)
  have hh : letter u (b : ZMod l) = z := by rw [letter,ZMod.val_natCast_of_lt hb,hb']
  refine ⟨↑b,by dsimp only; rw [plus h,hh]; exact ⟨hz,hv⟩,?_⟩
  intro j hj
  rw [plus h] at hj
  exact inject h ((hu _ hj).trans hh.symm)

end Singer

end FrobDef
