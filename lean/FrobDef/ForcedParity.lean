import FrobDef.Diagonal
import FrobDef.Unramified
import FrobDef.FieldData

/-!
With at least one marked eigenvalue, an extension that fixes all endomorphisms must have
square field size.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {F : BaseField} {A : Multiset Ω} {x y : Ω} {m : ℕ}

lemma marked_fixed_power (h : Sound F.q A) (hx : x ∈ A) (mx : Marked F.q x)
    (hd : dEnd A ∣ m) (t : ℕ) : Fixed t (x^m) := by
  intro σ _
  have he : σ x ∈ block ⊤ x := mem_block.mpr ⟨σ,trivial,rfl⟩
  have ht := marked_ratio h.positive (mx.move he) mx
  have hu := finite_dvd.mp (end_dvd.mp hd (σ x) (h.closed hx he) x hx) ht
  rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ (h.nz hx))] at hu
  rw [mem_fixes,map_pow,hu]

theorem marked_parity (h : Sound F.q A) (hx : x ∈ A) (mx : Marked F.q x)
    (hd : dEnd A ∣ m) : Even (F.f * m) := by
  obtain ⟨l,hl,hp⟩ := Nat.exists_infinite_primes (F.p+1)
  refine fixed_marked_even F.hp hp (by omega) (marked_fixed_power h hx mx hd (l^0)) ?_
  have he : angle (F.p^(F.f*m)) (x^m) = (angle F.q x)^m := by
    rw [angle,angle,div_pow,pow_right_comm x m 2,pow_mul F.p,Nat.cast_pow]
    rfl
  rw [Marked,he]
  exact (show IsOfFinOrder _ from mx).pow

theorem marked_even (h : Sound F.q A) (hx : x ∈ A) (mx : Marked F.q x) (hf : Odd F.f) :
    2 ∣ dEnd A := by
  rw [← even_iff_two_dvd]
  by_contra hn
  exact (Nat.not_even_iff_odd.mpr (hf.mul (Nat.not_even_iff_odd.mp hn)))
    (marked_parity h hx mx (dvd_refl _))

end FrobDef
