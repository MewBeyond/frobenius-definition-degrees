import FrobDef.Dyadic

/-!
From a multiplier bound to an integral payment.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {G : GroupQ} {p k R t c : ℕ} {ζ u v : Ω}

lemma pay (hp : p.Prime) {b i r d : ℕ}
    (hb : b ∣ p^k) (he : b * r = i * p^k) (hd : d ∣ i)
    (hn : d ∣ p^(k+1)) (hc : c ∣ p^(k+1)) (h : b ≤ c*d) : p^k ∣ c*r := by
  have h1 := pp_dvd hp (hb.trans (pow_dvd_pow p (Nat.le_succ k))) hc h hn
  obtain ⟨m,hm⟩ := h1.trans (mul_dvd_mul_left _ hd)
  have h0 := Nat.pos_of_dvd_of_pos hb (pow_pos hp.pos _)
  use m
  apply Nat.eq_of_mul_eq_mul_left h0
  rw [mul_left_comm b c,he,← mul_assoc,hm]
  ac_rfl

lemma pay_more (hp : p.Prime) {b i r : ℕ}
    (hb : b ∣ p^k) (he : b * r = i * p^k) (hd : p^(k+1) ∣ i) :
    p^(k+1) ∣ r := by
  obtain ⟨m,hm⟩ := hb
  have h0 : 0 < b := Nat.pos_of_dvd_of_pos ⟨m,hm⟩ (pow_pos hp.pos _)
  rw [hm,mul_left_comm i] at he
  rw [Nat.eq_of_mul_eq_mul_left h0 he]
  exact dvd_mul_of_dvd_left hd _

def earn (G : GroupQ) (R p k : ℕ) (x : Ω) : Prop :=
  (enriched G p x ∧ p^k ∣ width (slice G R) x) ∨ p^(k+1) ∣ width (slice G R) x

namespace Witness

variable (w : Witness G R p k u v ζ t)

include w

lemma paid (hc : c ∣ p^(k+1)) :
    (bill G R (p^(k+1)) u ≤ c * budget G R (p^(k+1)) (u^t) → p^k ∣ c * width (slice G R) u) ∧
    (bill G R (p^(k+1)) v ≤ c * budget G R (p^(k+1)) (u^t) → p^k ∣ c * width (slice G R) v) := by
  have h := budget_bound (pow_pos w.hp.pos _) w.hz w.link G R
  have ee (x : Ω) := split_bill (G := G) (R := R) (n := p^(k+1)) x
  simp only [w.price] at ee
  exact ⟨pay w.hp (w.dividend u) (ee u) h.1 (Nat.gcd_dvd_left _ _) hc,
    pay w.hp (w.dividend v) (ee v) h.2 (Nat.gcd_dvd_left _ _) hc⟩

lemma single :
    (bill G R (p^(k+1)) u ≤ budget G R (p^(k+1)) (u^t) → p^k ∣ width (slice G R) u) ∧
    (bill G R (p^(k+1)) v ≤ budget G R (p^(k+1)) (u^t) → p^k ∣ width (slice G R) v) := by
  simpa only [one_mul] using w.paid (one_dvd _)

lemma extra (hu : ¬ enriched G p u) (hv : ¬ enriched G p v) :
    p^(k+1) ∣ width (slice G R) u := by
  have h := budget_bound (pow_pos w.hp.pos _) w.hz w.link G R
  have he := split_bill (G := G) (R := R) (n := p^(k+1)) u
  rw [w.price] at he
  exact pay_more w.hp (w.dividend u) he ((w.neither hu hv).trans h.1)

end Witness

end FrobDef
