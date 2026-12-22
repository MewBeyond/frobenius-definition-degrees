import FrobDef.Commutator

/-!
Elementary comparability and the two possible valuations of a multiplier defect that we
need.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {p n a b c d : ℕ}

lemma comparable_pp (hp : p.Prime) (ha : a ∣ p ^ n) (hb : b ∣ p ^ n) :
    a ∣ b ∨ b ∣ a := by
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hb
  exact (le_total i j).imp (pow_dvd_pow _ ·) (pow_dvd_pow _ ·)

lemma pp_le_dvd (hp : p.Prime) (ha : a ∣ p ^ n) (hb : b ∣ p ^ n) (h : a ≤ b) :
    a ∣ b := by
  rcases comparable_pp hp ha hb with hd|hd
  · exact hd
  exact dvd_of_eq (le_antisymm h (Nat.le_of_dvd
    (Nat.pos_of_dvd_of_pos ha (pow_pos hp.pos _)) hd))

lemma pp_dvd (hp : p.Prime) (ha : a ∣ p^n) (hb : b ∣ p^n) (h : a ≤ b * c)
    (hc : c ∣ p^n) : a ∣ b * c :=
  pp_le_dvd hp (ha.trans (pow_dvd_pow p (Nat.le_add_right n n)))
    (by rw [pow_add]; exact mul_dvd_mul hb hc) h

lemma pp_strip (hp : p.Prime) (ha : a ∣ p^n) (h : ¬p ∣ b) (hd : a ∣ b*c) : a ∣ c :=
  (Nat.Coprime.of_dvd_left ha (((hp.coprime_iff_not_dvd).mpr h).pow_left n)
    ).dvd_of_dvd_mul_left hd

lemma two_strip (ha : a ∣ 2^n) (h : ¬4 ∣ b) (hd : a ∣ b*c) : a ∣ 2*c := by
  by_cases he : 2 ∣ b
  · obtain ⟨j,rfl⟩ := he
    apply pp_strip Nat.prime_two ha (b := j)
    · intro e
      exact h (mul_dvd_mul (dvd_refl 2) e)
    rwa [← mul_assoc,mul_comm j]
  exact (pp_strip Nat.prime_two ha he hd).trans (dvd_mul_left _ _)

lemma cyclic_nested {D : Type} [Group D] [Finite D] [IsCyclic D]
    {U V : Subgroup D} (h : Nat.card U ∣ Nat.card V) : U ≤ V := by
  classical
  letI := Fintype.ofFinite D
  let K := univ.filter fun x : D => x ^ Nat.card V = 1
  have sub (W : Subgroup D) (hw : Nat.card W ∣ Nat.card V) :
      (W : Set D).toFinset ⊆ K := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have he := pow_card_eq_one' (x := (⟨x,by simpa using hx⟩ : W))
    obtain ⟨c,hc⟩ := hw
    rw [hc,pow_mul,show x ^ Nat.card W = 1 from congrArg Subtype.val he,one_pow]
  have heq := eq_of_subset_of_card_le (sub V (dvd_refl _))
    (show K.card ≤ (V : Set D).toFinset.card by
      simpa [K,Nat.card_eq_fintype_card] using
        (IsCyclic.card_pow_eq_one_le (α := D) (show 0 < Nat.card V from Nat.card_pos)))
  intro x hx
  have e : x ∈ (U : Set D).toFinset := by simpa using hx
  have := sub U h e
  simpa [← heq] using this

lemma within_cyclic {D : Type} [Group D] [Finite D] {U V K : Subgroup D}
    [IsCyclic K] (hu : U ≤ K) (hv : V ≤ K)
    (hp : p.Prime) (ha : Nat.card U ∣ p^n) (hb : Nat.card V ∣ p^n) :
    U ≤ V ∨ V ≤ U := by
  have aux (A B : Subgroup D) (a : A ≤ K) (b : B ≤ K)
      (e : Nat.card A ∣ Nat.card B) : A ≤ B := by
    have h' : Nat.card (A.subgroupOf K) ∣ Nat.card (B.subgroupOf K) := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe a).toEquiv,
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe b).toEquiv]
      exact e
    intro x hx
    exact (cyclic_nested h' (show (⟨x,a hx⟩ : K) ∈ A.subgroupOf K from hx))
  exact (comparable_pp hp ha hb).imp (aux U V hu hv) (aux V U hv hu)

end FrobDef
