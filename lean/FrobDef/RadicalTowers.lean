import FrobDef.RadicalWidth

/-!
Layers numbered from zero. The radical exponent is 2^(t+1) and the cyclotomic exponent
is 2^(r+1).
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

def twoPower (t : ℕ) := 2^(t+1)

lemma two_pos (t : ℕ) : 0 < twoPower t := pow_pos (by decide) _

def radicalRoot (p t : ℕ) : Ω :=
  (IsAlgClosed.exists_pow_nat_eq (p : Ω) (two_pos t)).choose

lemma radical_spec (p t : ℕ) : radicalRoot p t ^ twoPower t = p :=
  (IsAlgClosed.exists_pow_nat_eq (p : Ω) (two_pos t)).choose_spec

def radicalDegree (p t r : ℕ) :=
  if p = 2 ∧ 2 ≤ r then 2^t else twoPower t

def towerGroup (p t r : ℕ) : GroupQ := fixes (radicalRoot p t) ⊓ level (twoPower r)

def towerDegree (p t r : ℕ) := radicalDegree p t r * 2^r

variable {p t r : ℕ}

lemma radical_ne (hp : p.Prime) (t : ℕ) : radicalRoot p t ≠ 0 := by
  intro h
  have he := radical_spec p t
  rw [h,zero_pow (two_pos _).ne'] at he
  exact cast_ne hp.pos he.symm

lemma square_at (p t : ℕ) : (radicalRoot p t ^ (2^t))^2 = p := by
  rw [← pow_mul,← pow_succ]; exact radical_spec _ _

lemma tower_width (hp : p.Prime) (hr : t ≤ r) :
    width (level (twoPower r)) (radicalRoot p t) = radicalDegree p t r := by
  have h0 := radical_ne hp t
  have h : level (twoPower r) ≤ fixes (radicalRoot p t ^ twoPower t) := by
    rw [radical_spec]; exact fun σ _ => map_natCast σ p
  have hg : level (twoPower r) ≤ level (twoPower t) :=
    level_anti (pow_dvd_pow 2 (Nat.succ_le_succ hr))
  rw [radicalDegree]
  split
  · rename_i e
    obtain ⟨rfl,h3⟩ := e
    have hh : (radicalRoot 2 t ^ (2^t))^2 = 2 := by simpa using square_at 2 t
    have hs := (contains_sqrt_two hh).raise
      (show 8 ∣ twoPower r from pow_dvd_pow 2 (Nat.succ_le_succ h3))
    apply le_antisymm (width_upper h0 (by positivity) hs)
    cases t with
    | zero => exact width_pos _ _
    | succ t =>
      apply width_lower h0 h hg
      apply no_quartic (two_pos r)
      rw [show 4 = 2*2 from rfl,← pow_mul,← mul_assoc (2^t),← pow_succ,
        ← pow_succ]
      simpa using radical_spec 2 (t+1)
  rename_i e
  apply le_antisymm (width_upper h0 (two_pos _) h)
  apply width_lower h0 h hg
  by_cases he : p = 2
  · subst p
    have hh : (radicalRoot 2 t ^ (2^t))^2 = 2 := by simpa using square_at 2 t
    intro ht
    exact four_excludes hh (le_trans (level_anti
      (show twoPower r ∣ 4 from pow_dvd_pow 2 (by omega : r+1 ≤ 2))) ht)
  exact no_square hp he (square_at _ _)

end FrobDef
