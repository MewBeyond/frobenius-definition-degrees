import FrobDef.InternalPair

/-!
With no internal discount, a missing payment on one endpoint forces a payment on the
other.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
namespace BaseField

variable {F : BaseField} {S : Finset ℕ} {l m R t M : ℕ} {J : Family}
    {A : Multiset Ω} {x y ζ : Ω}

lemma reduce_demand {a b : ℕ}
    (ha : Row ⊤ R 2 (volume A) l (reps ⊤ A.toFinset) a) (h : b ≤ a) :
    Row ⊤ R 2 (volume A) l (reps ⊤ A.toFinset) b :=
  let ⟨v,hv,he⟩ := ha
  ⟨v,h.trans hv,he⟩

lemma degree_min (hp : l.Prime) (e : enriched ⊤ l x) : l.totient ≤ degree x := by
  have h : fixes x ≤ level l := by simpa [enriched] using e
  rw [← level_index hp.pos]
  exact Nat.le_of_dvd (degree_pos _) (Subgroup.index_dvd_of_le h)

lemma admissible_rich (e : enriched ⊤ l x) (d : l ∣ R) : Admissible ⊤ R l x l.totient :=
  ⟨l,1,col_self _,col_one _,d,e,one_dvd _,by rw [mul_one]⟩

lemma shared_funds (ha : Sound F.q A) (hx : x ∈ A)
    (hp : l.Prime) (h5 : 5 ≤ l) (hd : l ∣ R) (e : enriched ⊤ l x) :
    Funds ⊤ R 2 (volume A) l (point (block ⊤ x)) l.totient := by
  have hb := point_in ⊤ x
  refine ⟨?_,l.totient,?_,by omega,(admissible_rich e hd).move hb⟩
  · rw [matched_move ha hx hb]
    exact (degree_min hp e).trans (volume_le hx)
  rw [Nat.totient_prime hp]; omega

lemma split_demand (ha : Sound F.q A) (hx : x ∈ A) (hy : y ∈ A)
    (hp : l.Prime) (h5 : 5 ≤ l) (hd : l ∣ R) (ex : enriched ⊤ l x)
    (ey : enriched ⊤ l y) (hne : y ∉ block ⊤ x) :
    Row ⊤ R 2 (volume A) l (reps ⊤ A.toFinset) (F.demand J l) := by
  have h : point (block ⊤ x) ≠ point (block ⊤ y) := by
    intro e
    have hv := point_in ⊤ x
    rw [e] at hv
    have hb := (block_eq (point_in ⊤ y)).symm.trans (block_eq hv)
    exact hne (by rw [← hb]; exact mem_self _ _)
  refine reduce_demand (together (rep_mem (Multiset.mem_toFinset.mpr hx) ⊤)
    (rep_mem (Multiset.mem_toFinset.mpr hy) ⊤) h
    (shared_funds ha hx hp h5 hd ex) (shared_funds ha hy hp h5 hd ey)) ?_
  rw [← two_mul]; apply demand_le

lemma one_side (ha : Sound F.q A) (hi : F.Consistent A) (hJ : F.Matches J A)
    (hx : x ∈ A) (hy : y ∈ A) (hp : l.Prime) (h5 : 5 ≤ l)
    (hd : l ∣ R) (ex : enriched ⊤ l x) (hz : IsPrimitiveRoot ((x/y)^t) l) :
    Row ⊤ R 2 (volume A) l (reps ⊤ A.toFinset) (F.demand J l) := by
  have h4 : 4 ≤ l.totient := by rw [Nat.totient_prime hp]; omega
  have hs := covered ha hx (admissible_rich ex hd) h4 (F.demand_le J l)
  rcases le_or_gt (2*l.totient) (volume A x) with h|h
  · exact hs ((F.demand_le J l).trans h)
  obtain ⟨he,hc⟩ := tight_field hx ex hp.pos h
  have hm : Motion l x → Row ⊤ R 2 (volume A) l (reps ⊤ A.toFinset) (F.demand J l) := by
    intro hm
    refine hs ?_
    rw [demand,if_pos (motion_eligible ha hi hJ hx he hc hm)]
    exact (degree_min hp ex).trans (volume_le hx)
  rcases external_or_internal hp h5 he.ge (ha.nz hx) (ha.nz hy) hz with e|e
  · exact hm e
  by_cases ht : y ∈ block ⊤ x
  · exact hm (motion_of_power hp h5 he.ge ht (ha.nz hx) hz.pow_eq_one (hz.ne_one hp.one_lt))
  exact split_demand ha hx hy hp h5 hd ex e ht

end BaseField

end FrobDef
