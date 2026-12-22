import FrobDef.PureSide

/-!
The nonreal parity factor and the local index turn orbit degrees into the available
number of labels.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical

namespace BaseField

variable {F : BaseField} {J : Family} {R l k : ℕ} {A : Multiset Ω} {x : Ω}

lemma matched_move (ha : Sound F.q A) (hx : x ∈ A) {y : Ω} (hy : y ∈ block ⊤ x) :
    volume A y = volume A x := by
  have he : degree y = degree x := by simpa using equal_width hy
  rw [volume,volume,he,ha.mult _ hx y hy]

lemma covered {a c : ℕ} (ha : Sound F.q A) (hx : x ∈ A)
    (h : Admissible ⊤ R l x a) (hn : 4 ≤ a) (hc : c ≤ 2*a) (he : c ≤ volume A x) :
    Row ⊤ R 2 (volume A) l (reps ⊤ A.toFinset) c := by
  have hb := point_in ⊤ x
  refine alone (rep_mem (Multiset.mem_toFinset.mpr hx) ⊤)
    ⟨?_,a,hn,hc,h.move hb⟩
  rw [matched_move ha hx hb]; exact he

lemma covered_rich (hl : l.Prime) (h5 : 5 ≤ l) (hne : F.p ≠ l)
    (ha : Sound F.q A) (hJ : F.Matches J A) (hi : F.Consistent A)
    (hx : x ∈ A) (he : enriched ⊤ (l^(k+1)) x) (hd : l^(k+1) ∣ R)
    (hm : Fixed (l^(k+1)) x → Marked F.q x) :
    Row ⊤ R 2 (volume A) l (reps ⊤ A.toFinset) (F.amount J l (l^(k+1))) := by
  have ht : 4 ≤ (l^(k+1)).totient := by
    rw [Nat.totient_prime_pow_succ hl]
    exact (show 4 ≤ l-1 by omega).trans (Nat.le_mul_of_pos_left _ (pow_pos hl.pos _))
  refine covered ha hx ?_ ht (F.amount_le J _ _)
    (F.test_price hl h5 hne ha hJ hi hx he hm)
  exact ⟨_,1,col_pow l _,col_one _,hd,he,one_dvd _,by rw [mul_one]⟩

lemma covered_plain (hl : l.Prime) (h5 : 5 ≤ l)
    (ha : Sound F.q A) (hx : x ∈ A) (hr : 0 < R)
    (he : l ∣ width (slice ⊤ R) x) :
    Row ⊤ R 2 (volume A) l (reps ⊤ A.toFinset) (F.amount J l l) := by
  have hd : l ∣ degree x := by
    have e := joint_price (full_top R) hr (one_dvd _) (enriched_one ⊤ x)
    rw [Nat.totient_one,mul_one,width_top] at e
    exact he.trans e
  have hb := Nat.le_of_dvd (degree_pos _) hd
  have hv := large_even (ha.weil _ hx) (by omega)
  have hc := ((Nat.coprime_primes Nat.prime_two hl).mpr
    (show 2 ≠ l by omega)).mul_dvd_of_dvd_of_dvd hv hd
  have hle : F.amount J l l ≤ 2*l :=
    (F.amount_le _ _ _).trans (Nat.mul_le_mul_left _ (Nat.totient_le _))
  exact covered ha hx (admissible_flat (col_self _) he) (by omega) hle
    (hle.trans ((Nat.le_of_dvd (degree_pos _) hc).trans (volume_le hx)))

end BaseField

end FrobDef
