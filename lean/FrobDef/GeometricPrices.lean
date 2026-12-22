import FrobDef.PolynomialLimit
import FrobDef.Padding

/-!
Check the discrete costs for all large first powers and the linear envelope for
arbitrary periods.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical

namespace Geometry

variable {F : BaseField} {G : Geometry F} {A B : G.Obj} {J : Family}
    {l m n k M g : ℕ} {x y ζ : Ω}

open Real Extremal Primes
variable {d : G.Obj → ℕ}

def cutoff (F : BaseField) := max F.p (max 5 F.threshold)

lemma safe_cutoff (F : BaseField) : 5 ≤ cutoff F :=
  le_trans (le_max_left _ _) (le_max_right _ _)

lemma price_eq (F : BaseField) (J : Family) (hl : l.Prime) :
    F.amount J l l / 2 = price (F.Discount J) l := by
  rw [BaseField.amount,price,Nat.totient_prime hl]
  split
  · rfl
  exact Nat.mul_div_cancel_left _ (by decide)

lemma above_cost (s : G.StructureData) (r : G.RankData) (ha : G.fits J A)
    (hn : n ∣ G.endDegree A) :
    Extremal.pay (F.Discount J) (eligible (cutoff F) n) ≤ G.dim A := by
  let S := eligible (cutoff F) n
  have hs : Allowed (cutoff F) S := eligible_ok _ _
  have hd (p) (hp : p ∈ S) : p ∣ dEnd (G.roots A) := by
    rw [← r.ends A]
    exact (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).2.1.trans hn
  have hb := BaseField.large_bound (s.sound A) (s.invariants A) ha hs.1 hs.2 hd
  have he : 2 * Extremal.pay (F.Discount J) S = ∑ p ∈ S, F.amount J p p := by
    rw [Extremal.pay,mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [← price_eq F J (hs.1 p hp)]
    exact Nat.mul_div_cancel' (F.amount_even J _ (lt_trans (by decide : 2 < 5)
      ((safe_cutoff F).trans_lt (hs.2 _ hp))))
  rw [← he,s.size] at hb
  exact Nat.le_of_mul_le_mul_left hb (by decide)

lemma broad_cost (s : G.StructureData) (r : G.RankData) (hn : n ∣ G.endDegree A) :
    cost n ≤ 2 * G.dim A := by
  have hh := s.sound A
  rw [r.ends,end_period] at hn
  rw [← s.size A]
  exact (cost_bound (full_top _) hh.stable hh.clean hn).trans (Multiset.toFinset_card_le _)

lemma above_powers (s : G.StructureData) (hs : G.SimpleData) (e : G.EllipticData)
    (D : G.RestrictionData) (b : G.ProductData) (r : G.RankData)
    {S : Finset ℕ} (h : Allowed (cutoff F) S) (he : Extremal.pay (F.Discount J) S ≤ g) :
    ∃ B : G.Obj, G.fits J B ∧ G.dim B = g ∧ radical S ∣ G.nsDegree B := by
  obtain ⟨E,u⟩ := choose_seed s e J
  have hu (p : ℕ) (hp : p ∈ S) : ∃ A : G.Obj, G.fits J A ∧
      G.dim A = price (F.Discount J) p ∧ p ∣ dNS F.q (G.roots A) ∧
      G.OverSeed E A (radical S) := by
    have hl := h.2 p hp
    have h5 := (safe_cutoff F).trans hl.le
    have hn := (lt_of_le_of_lt (le_max_left _ _) hl).ne
    obtain ⟨A,hA,hg,hm,hv⟩ := one_power s hs D u (h.1 p hp) h5 hn 0
    simp only [zero_add,pow_one,price_eq F J (h.1 p hp)] at hg hm hv
    exact ⟨A,hA,hg,hm,hv.raise (radical_dvd hp)⟩
  obtain ⟨A,ha,hg,hm,hv⟩ := assemble (a := price (F.Discount J)) (m := fun p => p) s b hu
  obtain ⟨B,hB,hg',hd,_⟩ := pad s u b r ha (hg.le.trans he) hv
  refine ⟨B,hB,hg',dvd_trans ?_ hd⟩
  rw [r.ns]
  exact prod_columns h.1 (fun p _ => by simpa only [pow_one] using col_pow p 1) hm

end Geometry

end FrobDef
