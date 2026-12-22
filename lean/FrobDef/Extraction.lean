import FrobDef.Period
import FrobDef.Account

/-!
One restriction of the base field works for every prime in a set.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

def radical (F : Finset ℕ) := ∏ p ∈ F, p

def frame (F : Finset ℕ) (k : ℕ → ℕ) := ∏ p ∈ F, p^(k p + 1)

def Clean (S : Finset Ω) := ∀ x ∈ S, x ≠ 0

variable {p : ℕ} {k : ℕ → ℕ} {F : Finset ℕ} {G : GroupQ} {S : Finset Ω}

lemma radical_pos (h : Primes F) : 0 < radical F :=
  prod_pos fun p hp => (h p hp).pos

lemma frame_pos (h : Primes F) (k : ℕ → ℕ) : 0 < frame F k :=
  prod_pos fun p hp => pow_pos (h p hp).pos _

lemma radical_frame (F : Finset ℕ) (k : ℕ → ℕ) : radical F ∣ frame F k :=
  prod_dvd_prod_of_dvd _ _ (fun _ _ => dvd_pow_self _ (Nat.succ_ne_zero _))

lemma column_frame (hp : p ∈ F) (k : ℕ → ℕ) : p^(k p + 1) ∣ frame F k :=
  dvd_prod_of_mem _ hp

lemma radical_dvd (hp : p ∈ F) : p ∣ radical F := dvd_prod_of_mem _ hp

lemma price_over (s : Primes F) (h : Full G (frame F k)) (hp : p ∈ F) :
    (level (p^(k p + 1))).relIndex (slice G (radical F)) = p^(k p) := by
  have hc := coprime_complement (b := id) s (fun i _ => col_self i) hp
  have e : radical F = p * radical (F.erase p) := (mul_prod_erase F id hp).symm
  rw [e]
  apply relative_price (s p hp) (radical_pos (s.sub (erase_subset _ _))) hc
  apply h.of_dvd
  rw [frame,← mul_prod_erase F _ hp]
  exact mul_dvd_mul_left _ (radical_frame _ _)

lemma extract (s : Primes F) (h : Full G (frame F k))
    (hc : Clean S) (hp : p ∈ F) (hd : p^(k p+1) ∣ period S) :
    ∃ u ∈ S, ∃ v ∈ S, ∃ ζ t, Witness G (radical F) p (k p) u v ζ t := by
  obtain ⟨u,hu,v,hv,hf,ha⟩ := locate (s _ hp) (Nat.succ_pos _) hd
  let t := orderOf (u/v) / p^(k p + 1)
  refine ⟨u,hu,v,hv,(u/v)^t,t,s p hp,radical_pos s,price_over s h hp,
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_pow_orderOf_div (orderOf_pos_iff.mpr hf).ne' ha),
    pow_ne_zero _ (hc u hu),?_⟩
  rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ (hc v hv))]

end FrobDef
