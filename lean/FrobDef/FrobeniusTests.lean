import FrobDef.GaloisTowers
import FrobDef.LocalOrder

/-!
The congruence and radical tests for complete splitting.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Place

variable {p l t r : ℕ} (P : Place l)

lemma level_test (hl : l.Prime) (ho : 2 < l) (r : ℕ) :
    P.frob ∈ level (twoPower r) ↔ twoPower r ∣ l - 1 := by
  obtain ⟨z,hz⟩ := primitive (two_pos r)
  have hv : ¬l ∣ twoPower r :=
    fun h => ho.not_ge (Nat.le_of_dvd (by decide) (hl.dvd_of_dvd_pow h))
  rw [level_eq hz (two_pos _),mem_fixes,P.frob_root (two_pos _) hv hz.pow_eq_one,
    ← Nat.modEq_iff_dvd' hl.pos,← ZMod.natCast_eq_natCast_iff,
    ← root_congruence hz (two_pos r),pow_one,eq_comm]

lemma radical_test (hl : l.Prime) (ho : 2 < l) (hp : p.Prime) (he : p < l)
    (h : twoPower t ∣ l - 1) :
    P.frob ∈ fixes (radicalRoot p t) ↔ residueOrder p l ∣ (l-1) / twoPower t := by
  let n := twoPower t
  let x := radicalRoot p t
  let k := (l-1) / n
  have hn : n * k + 1 = l := (congrArg (· + 1) (Nat.mul_div_cancel' h)).trans
    (Nat.sub_add_cancel hl.pos)
  have hv : ¬l ∣ n := fun e => ho.not_ge (Nat.le_of_dvd (by decide) (hl.dvd_of_dvd_pow e))
  have hi : IsIntegral ℤ x := IsIntegral.of_pow (two_pos t) (by
    rw [radical_spec]
    simpa using (isIntegral_algebraMap (R := ℤ) (A := Ω) (x := p)))
  have hr : (P.red x)^n = p := by
    rw [← P.red_pow hi,show x^n = p from radical_spec _ _,P.red_nat]
  have h0 : P.red x ≠ 0 := by
    intro e
    rw [e,zero_pow (two_pos _).ne'] at hr
    exact he.not_ge (Nat.le_of_dvd hp.pos ((CharP.cast_eq_zero_iff _ l p).mp hr.symm))
  have hu : P.frob x = x ↔ P.red (P.frob x) = P.red x := by
    refine ⟨congrArg P.red, P.unique_lift (two_pos t) hv hi h0 ?_⟩
    rw [← map_pow,radical_spec,map_natCast]
  have heq : (P.red x)^l = P.red x ↔ (p : P.residue)^k = 1 := by
    rw [← congrArg ((P.red x)^·) hn,pow_succ,pow_mul,hr,mul_eq_right₀ h0]
  rw [mem_fixes,hu,P.lifting x hi,heq,residueOrder,orderOf_dvd_iff_pow_eq_one,
    ← (ZMod.castHom_injective P.residue (n := l)).eq_iff,map_pow,map_natCast,map_one]

end Place

end FrobDef
