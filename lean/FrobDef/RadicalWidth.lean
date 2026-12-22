import FrobDef.SquareTwo
import FrobDef.Unramified

/-!
Relative degrees of radicals. Only the group fixing the relevant roots of unity is used
for the lower bound.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {G : GroupQ} {x : Ω} {m k t : ℕ}

lemma width_upper (hx : x ≠ 0) (hm : 0 < m) (h : G ≤ fixes (x^m)) : width G x ≤ m := by
  haveI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨ζ,hz⟩ := primitive hm
  have ht (y : block G x) : (y.val / x)^m = 1 := by
    obtain ⟨σ,hs,he⟩ := mem_block.mp y.property
    rw [← he]; exact step_pow hx (h hs)
  choose r hr he using fun y => hz.eq_pow_of_pow_eq_one (ht y)
  rw [← card_block,← Fintype.card_coe (block G x),← Nat.card_eq_fintype_card,← Nat.card_fin m]
  apply Nat.card_le_card_of_injective (fun y => (⟨r y,hr y⟩ : Fin m))
  intro y z e
  apply Subtype.ext
  apply (div_left_inj' hx).mp
  rw [← he y,← he z,show r y = r z from congrArg Fin.val e]

lemma fixed_gcd (hx : x ≠ 0) (h : G ≤ fixes (x^m)) (hg : G ≤ level m) :
    G ≤ fixes (x^(Nat.gcd m (width G x))) := by
  intro σ hs
  have he := step_pow hx (h hs)
  have hi := shift_exponent hx hg hs he
  have g := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one he)
    (orderOf_dvd_of_pow_eq_one hi))
  rwa [step,div_pow,← map_pow,div_eq_one_iff_eq (pow_ne_zero _ hx)] at g

lemma width_lower (hx : x ≠ 0) (h : G ≤ fixes (x^(2^t))) (hg : G ≤ level (2^t))
    (he : ¬ G ≤ fixes (x^(2^k))) : 2^(k+1) ≤ width G x := by
  let d := Nat.gcd (2^t) (width G x)
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show d ∣ 2^t from Nat.gcd_dvd_left _ _)
  have hk' : k < i := by
    by_contra! h'
    have hd : d ∣ 2^k := hi.symm ▸ pow_dvd_pow 2 h'
    obtain ⟨j,hj⟩ := hd
    apply he
    rw [hj,pow_mul]
    exact (fixed_gcd hx h hg).trans (fixes_pow _ _)
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hk').trans
    (Nat.le_of_dvd (width_pos _ _) (hi ▸ (Nat.gcd_dvd_right (2^t) (width G x))))

lemma no_square {p : ℕ} (hp : p.Prime) (he : p ≠ 2) (hy : x^2 = p) :
    ¬ Fixed (2^t) x := by
  intro h
  exact no_ramification hp Nat.prime_two he h
    (show x^2 = p * (1 : Ω) by rw [hy,mul_one])
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨1,by decide,one_pow _⟩)

end FrobDef
