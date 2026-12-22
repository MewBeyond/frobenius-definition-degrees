import FrobDef.Pairs

/-!
Assemble the primary pieces. The first dyadic layer can be folded into an odd part by
replacing a primitive root with its difference from one.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical

variable {M n p : ℕ} {S : Finset Ω}

def request (M p : ℕ) := if 2 ∣ M ∧ p ≠ 2 then 2 * part M p else part M p

lemma demand (hp : p ∈ priced M) :
    ∃ S, Piece M (part M p).totient (request M p) S := by
  have h := priced_gt hp
  have hd := part_dvd (priced_sub M hp)
  have h₀ := priced_primes M p hp
  rw [request]
  by_cases he : p = 2
  · subst p
    rw [if_neg (by simp)]
    have h₂ := (p_part M 2).trans hd
    unfold part at h hd ⊢
    generalize depth M 2 = a at h hd ⊢
    cases a with
    | zero => simp_all
    | succ k =>
      by_cases ha : k = 0
      · subst k
        exact sign_piece (by decide : 2 < 4) h₂ hd (by decide : 0 < 4)
          (fun _ => primitive_four)
      exact pair_piece k (lt_of_le_of_lt (by decide : 4 ≤ 2^2)
        (Nat.pow_lt_pow_right (by decide) (by omega))) hd
  have hc : Nat.Coprime 2 (part M p) :=
    ((Nat.coprime_primes Nat.prime_two h₀).mpr (Ne.symm he)).pow_right _
  split
  · rename_i hm
    exact sign_piece h hm.1 hd (by omega) (fun _ hz => primitive_minus hz hc)
  exact odd_piece h hc hd

lemma requests_cover (h : 2 < M) (hd : ∀ p ∈ priced M, request M p ∣ n) : M ∣ n := by
  apply whole_dvd (by omega)
  intro p hp
  by_cases e : p ∈ priced M
  · refine dvd_trans ?_ (hd p e)
    rw [request]
    split
    · exact dvd_mul_left _ _
    exact dvd_refl _
  obtain ⟨he,rfl⟩ := missed hp e
  rw [he]
  obtain ⟨q,hq⟩ := has_price h
  have heq : q ≠ 2 := fun h => e (h ▸ hq)
  have h₂ := (Nat.mem_primeFactors.mp hp).2.1
  exact dvd_trans (show 2 ∣ request M q by rw [request,if_pos ⟨h₂,heq⟩]; exact dvd_mul_right _ _)
    (hd _ hq)

lemma piece_limit (hm : 0 < M) (ha : ∀ x ∈ S, Fixed M x)
    (ho : ¬2 ∣ M → ∀ x ∈ S, x^M = 1) : period S ∣ M := by
  by_cases h : 2 ∣ M
  · exact no_extra_period hm h ha
  apply period_dvd.mpr
  intro x hx y hy
  apply finite_dvd.mpr
  intro _
  rw [div_pow,ho h x hx,ho h y hy,div_one]

lemma exact_large (h : 2 < M) :
    ∃ S, Stable ⊤ S ∧ Clean S ∧ S.Nonempty ∧ period S = M ∧ S.card = cost M := by
  choose! A ha using fun p hp => demand (M := M) (p := p) hp
  let S := (priced M).biUnion A
  have h₁ (p) (hp : p ∈ priced M) : A p ⊆ S := subset_biUnion_of_mem A hp
  have hs : Stable ⊤ S := by
    intro x hx
    obtain ⟨p,hp,he⟩ := mem_biUnion.mp hx
    exact ((ha p hp).stable x he).trans (h₁ p hp)
  have hc : Clean S := by
    intro x hx
    obtain ⟨p,hp,he⟩ := mem_biUnion.mp hx
    exact (ha p hp).clean x he
  have hd := requests_cover (n := period S) h (fun p hp =>
    (ha p hp).order.trans (period_mono (h₁ p hp)))
  obtain ⟨p,hp⟩ := has_price h
  refine ⟨S,hs,hc,(ha p hp).live.mono (h₁ p hp),Nat.dvd_antisymm
    (piece_limit (by omega) ?_ ?_) hd,le_antisymm
      (card_biUnion_le.trans (sum_le_sum fun q hq => (ha q hq).size))
      (cost_bound (full_top _) hs hc hd)⟩
  · intro x hx
    obtain ⟨q,hq,he⟩ := mem_biUnion.mp hx
    exact (ha q hq).inside x he
  · intro hm x hx
    obtain ⟨q,hq,he⟩ := mem_biUnion.mp hx
    exact (ha q hq).odd hm x he

theorem exact_set (h : 0 < M) :
    ∃ S, Stable ⊤ S ∧ Clean S ∧ S.Nonempty ∧ period S = M ∧ S.card = minimumDegree M := by
  rw [minimumDegree]
  split
  · rename_i he
    interval_cases M
    · refine ⟨{1},?_,?_,singleton_nonempty _,period_single _ one_ne_zero,card_singleton _⟩
      · intro x hx y hy
        obtain ⟨σ,_,rfl⟩ := mem_block.mp hy
        simp [mem_singleton.mp hx]
      · simp [Clean]
    · let A : Finset Ω := {1,-1}
      have hn : (1 : Ω) ≠ -1 := by norm_num
      have ha : (1 : Ω) ∈ A := mem_insert_self _ _
      have hb : (-1 : Ω) ∈ A := mem_insert_of_mem (mem_singleton_self _)
      refine ⟨A,?_,?_,⟨1,ha⟩,?_,?_⟩
      · intro x hx y hy
        obtain ⟨σ,_,rfl⟩ := mem_block.mp hy
        simp only [A,mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl
        · rwa [map_one]
        · rwa [map_neg,map_one]
      · simp [A,Clean]
      · apply Nat.dvd_antisymm
        · exact no_extra_period (by decide) (dvd_refl _) (by
            intro x hx
            apply fixed_root
            simp only [A,mem_insert,mem_singleton] at hx
            rcases hx with rfl|rfl <;> norm_num)
        have ht := ratio_dvd hb ha
        rwa [div_one,finite_primitive (by decide) (IsPrimitiveRoot.neg_one 0 (by decide))] at ht
      · simp [A,hn]
  exact exact_large (by omega)

end FrobDef
