import FrobDef.TestPrice

/-!
For a torsion ratio in the supersingular family the full odd primary part occurs on at
least one normalized square.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
variable {A B : Multiset Ω} {x y z : Ω} {q n : ℕ}

lemma odd_side {l k : ℕ} (hl : l.Prime) (hne : l ≠ 2) (hq : 0 < q)
    (hx : Marked q x) (hy : Marked q y) (hd : l^k ∣ orderOf (x/y)) :
    l^k ∣ orderOf (angle q x) ∨ l^k ∣ orderOf (angle q y) := by
  let m := (orderOf (angle q x)).lcm (orderOf (angle q y))
  have h0 := orderOf_pos_iff.mpr hx
  have h1 := orderOf_pos_iff.mpr hy
  have he : (x/y)^(2*m) = 1 := by
    rw [pow_mul,← angle_ratio hq,div_pow,
      orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _),
      orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _),div_one]
  exact (prime_power_lcm hl h0 h1).mp
    ((((Nat.coprime_primes hl Nat.prime_two).mpr hne).pow_left _
      ).dvd_of_dvd_mul_left (hd.trans (orderOf_dvd_of_pow_eq_one he)))

lemma angle_contains (q : ℕ) (h : Marked q x) (hd : n ∣ orderOf (angle q x)) :
    enriched ⊤ n x := by
  have hn := orderOf_pos_iff.mpr h
  apply le_trans _ (level_anti hd)
  rw [level_eq (IsPrimitiveRoot.orderOf _) hn]
  intro σ hs
  rw [mem_fixes,angle_map,mem_fixes.mp hs.1]

lemma pure_contains {l k : ℕ} (hl : l.Prime) (hne : l ≠ 2) (ha : Sound q A)
    (hs : ScalarAfter q A) (hd : l^(k+1) ∣ dEnd A) :
    ∃ x ∈ A, enriched ⊤ (l^(k+1)) x := by
  rw [end_period] at hd
  obtain ⟨x,hx,y,hy,_,hxy⟩ := locate hl (Nat.succ_pos _) hd
  rw [Multiset.mem_toFinset] at hx hy
  have hm := (scalar_iff ha).mp hs
  rcases odd_side hl hne ha.positive (hm _ hx) (hm _ hy) hxy with h|h
  · exact ⟨x,hx,angle_contains q (hm _ hx) h⟩
  exact ⟨y,hy,angle_contains q (hm _ hy) h⟩

end FrobDef
