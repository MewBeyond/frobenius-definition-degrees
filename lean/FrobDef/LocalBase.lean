import FrobDef.Half

/-!
The principal-unit price above the *same* radical field at every prime.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

def enriched (G : GroupQ) (p : ℕ) (u : Ω) := fixes u ⊓ G ≤ level p

variable {G : GroupQ} {p k b n R t : ℕ} {ζ u v : Ω}

lemma enriched_two (G : GroupQ) (u : Ω) : enriched G 2 u := by
  have he : level 2 = ⊤ := Subgroup.index_eq_one.mp
    ((level_index (by decide : 0 < 2)).trans (by decide))
  unfold enriched
  rw [he]; exact le_top

lemma relative_price (hp : p.Prime) (hb : 0 < b) (hc : p.Coprime b)
    (h : Full G (p^(k+1)*b)) :
    (level (p^(k+1))).relIndex (slice G (p*b)) = p^k := by
  have hp' := pow_pos hp.pos (k+1)
  have hd : p ∣ p^(k+1) := dvd_pow_self _ (Nat.succ_ne_zero _)
  have hr := Nat.mul_pos hp.pos hb
  have hf := h.of_dvd (mul_dvd_mul hd (dvd_refl b))
  have hl : level (p^(k+1)) ⊓ level (p*b) = level (p^(k+1)*b) := by
    rw [level_mul hc,level_mul (hc.pow_left _),← inf_assoc,inf_eq_left.mpr (level_anti hd)]
  apply Nat.eq_of_mul_eq_mul_right (Nat.totient_pos.mpr hr)
  rw [slice,← hf.price hr,Subgroup.relIndex_inf_mul_relIndex,hl,
    h.price (Nat.mul_pos hp' hb),hf.price hr,Nat.totient_mul hc,Nat.totient_mul (hc.pow_left _),
    Nat.totient_prime_pow_succ hp,Nat.totient_prime hp,mul_assoc]

structure Witness (G : GroupQ) (R p k : ℕ) (u v ζ : Ω) (t : ℕ) : Prop where
  hp : p.Prime
  hr : 0 < R
  price : (level (p^(k+1))).relIndex (slice G R) = p^k
  hz : IsPrimitiveRoot ζ (p^(k+1))
  hu : u^t ≠ 0
  link : u^t = ζ * v^t

def bill (G : GroupQ) (R n : ℕ) (x : Ω) :=
  (level n).relIndex (fixes x ⊓ slice G R)

lemma bill_dvd (x : Ω) :
    bill G R n x ∣ (level n).relIndex (slice G R) := by
  rw [bill,← Subgroup.relIndex_sup_right,← Subgroup.relIndex_sup_right (slice G R)]
  exact ⟨_,Subgroup.relIndex_mul_relIndex (level n) _ _
    le_sup_right (sup_le_sup_right inf_le_right _) |>.symm⟩

lemma split_bill (x : Ω) :
    bill G R n x * width (slice G R) x =
      width (slice (slice G R) n) x * (level n).relIndex (slice G R) := by
  rw [bill,slice,slice,width,width,Subgroup.relIndex_inf_mul_relIndex,
      Subgroup.relIndex_inf_mul_relIndex,inf_comm]

namespace Witness

variable (w : Witness G R p k u v ζ t)
include w

lemma dividend (x : Ω) : bill G R (p^(k+1)) x ∣ p^k :=
  (bill_dvd x).trans (dvd_of_eq w.price)

lemma crossing {σ τ : Γ} (hs : σ ∈ fixes u ⊓ G) (ht : τ ∈ fixes v ⊓ G) :
    correction ζ σ τ ^ budget G R (p^(k+1)) (u^t) = 1 :=
  unrestricted (pow_pos w.hp.pos _) w.hr w.hz w.hu w.link
    ⟨fixes_pow u t hs.1,hs.2⟩ ⟨fixes_pow v t ht.1,ht.2⟩

end Witness

end FrobDef
