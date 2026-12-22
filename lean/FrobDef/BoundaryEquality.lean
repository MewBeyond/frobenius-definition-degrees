import FrobDef.SingerOrder

/-!
Equality in the coefficient bound forces the two-level autocorrelation and coefficients
of a single sign.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
namespace Singer

variable {F : BaseField} {l q : ℕ} {K : Type} [Field K] {z c u v : K}
    {ζ x : Ω}

variable [NeZero l] {a : ZMod l → ℤ}

lemma edge_energy (he : l = F.q^2+F.q+1) (hp : l.Prime) (h : Flat a F.q)
    (hb : squares a < 2*(F.q:ℤ)) :
    squares a = (F.q:ℤ)+1 ∧ (∑ i, a i)^2 = ((F.q:ℤ)+1)^2 := by
  have hq := F.q_two
  have hc := gap_nonnegative h (by omega : F.q < l)
  have hg := gap_id h
  have hn : squares a ≠ (F.q:ℤ) := by
    intro hv
    rw [hv,sub_self,mul_zero,sub_eq_zero] at hg
    exact Nat.not_even_iff_odd.mpr (odd_exp he hp) (F.square_forces_even hp (away he).ne hg)
  let k := squares a - F.q
  have hk : 1 ≤ k := by unfold k; omega
  have hk' : k < (F.q:ℤ) := by unfold k; omega
  have ht := pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_squares a) 2
  rw [sq_abs,show squares a = (F.q:ℤ)+k by unfold k; ring] at ht
  have hd : (l:ℤ) = (F.q:ℤ)^2+F.q+1 := by exact_mod_cast he
  change _ = (l:ℤ)*k at hg
  rw [hd] at hg
  have h1 : k = 1 := by
    by_contra h0
    have hm : 0 < (k-1) * ((F.q:ℤ)*(F.q-1)-k) :=
      mul_pos (by omega) (by nlinarith [show (2:ℤ) ≤ F.q by omega])
    nlinarith only [hm,ht,hg]
  rw [h1,mul_one] at hg
  exact ⟨by unfold k at h1; omega,by linarith⟩

lemma bit_test (hv : ∑ i, a i = squares a) (i : ZMod l) : a i = 0 ∨ a i = 1 := by
  have ht (j) (_ : j ∈ (univ : Finset (ZMod l))) : a j ≤ (a j)^2 := by
    by_cases hn : a j ≤ 0
    · exact hn.trans (sq_nonneg _)
    nlinarith [show 1 ≤ a j by omega]
  have hh := (sum_eq_sum_iff_of_le ht).mp hv i (mem_univ i)
  have h : a i * (a i - 1) = 0 := by nlinarith
  simpa [sub_eq_zero] using mul_eq_zero.mp h

lemma edge_corr (he : l = F.q^2+F.q+1) (hp : l.Prime) (h : Flat a F.q)
    (hb : squares a < 2*(F.q:ℤ)) {j : ZMod l} (hj : j ≠ 0) : corr a j = 1 := by
  have hi := h j
  rw [if_neg hj,add_zero,(edge_energy he hp h hb).2] at hi
  have hd : (l:ℤ) = (F.q:ℤ)^2+F.q+1 := by exact_mod_cast he
  apply mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (l:ℤ) ≠ 0)
  linarith

end Singer

end FrobDef
