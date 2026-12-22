import FrobDef.OrbitFunds

/-!
Sum prime charges over the labelled spectrum, and distinguish the squarefree and purely
supersingular ranges.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical

namespace BaseField

variable {F : BaseField} {J : Family} {S : Finset ℕ} {M l : ℕ} {A : Multiset Ω}

def Large (F : BaseField) (l : ℕ) := max F.p (max 5 F.threshold) < l

def LargeTarget (F : BaseField) (M : ℕ) :=
  1 < M ∧ Squarefree M ∧ ∀ l ∈ M.primeFactors, F.Large l

def PureTarget (F : BaseField) (M : ℕ) :=
  1 < M ∧ ∀ l ∈ M.primeFactors, 5 ≤ l ∧ F.p ≠ l

def Target (F : BaseField) (J : Family) (M : ℕ) :=
  F.LargeTarget M ∨ J = .supersingular ∧ F.PureTarget M

lemma Large.parts (h : F.Large l) : 5 ≤ l ∧ F.p ≠ l ∧ F.threshold < l := by
  unfold Large at h
  rw [max_lt_iff,max_lt_iff] at h
  exact ⟨h.2.1.le,h.1.ne,h.2.2⟩

lemma initial_large (h : max F.p (max 5 (6^(2*F.q))) < l) : F.Large l :=
  lt_of_le_of_lt (max_le_max le_rfl (max_le_max le_rfl F.threshold_le)) h

lemma Target.support (h : F.Target J M) : F.PureTarget M := by
  rcases h with h|h
  · exact ⟨h.1,fun l hl => ⟨(h.2.2 l hl).parts.1,(h.2.2 l hl).parts.2.1⟩⟩
  exact h.2

lemma large_row (ha : Sound F.q A) (hi : F.Consistent A) (hJ : F.Matches J A)
    (s : Primes S) (hl : l ∈ S) (hh : F.Large l) (hd : l ∣ dEnd A) :
    Row ⊤ (radical S) 2 (volume A) l (reps ⊤ A.toFinset) (F.amount J l l) := by
  obtain ⟨h5,hne,hL⟩ := hh.parts
  have hp := s l hl
  have hb (x : Ω) (hx : x ∈ A.toFinset) (e : earn ⊤ (radical S) l 0 x) :
      Row ⊤ (radical S) 2 (volume A) l (reps ⊤ A.toFinset) (F.amount J l l) := by
    have hx' := Multiset.mem_toFinset.mp hx
    rcases e with ⟨he,_⟩|he
    · have hs := covered_rich (k := 0) hp h5 hne ha hJ hi hx'
        (by simpa using he) (by simpa using radical_dvd hl)
        (fun e => rigid_mark hp hne (ha.weil _ hx') (by simpa using e) hL)
      simpa using hs
    exact covered_plain hp h5 ha hx' (radical_pos s) (by simpa using he)
  rw [end_period] at hd
  obtain ⟨u,hu,v,hv,ζ,t,w⟩ :=
    extract (k := fun _ => 0) s (full_top _) ha.clean hl (by simpa using hd)
  rcases w.place with h|h|h
  · exact hb _ hu h
  · exact hb _ hv h
  exact False.elim (by have := h.1; omega)

lemma spectrum_sum (ha : Sound F.q A)
    {R : ℕ} {b : ℕ → ℕ} (s : Primes S) (hr : 0 < R)
    (h : ∀ l ∈ S, Row ⊤ R 2 (volume A) l (reps ⊤ A.toFinset) (b l)) :
    ∑ l ∈ S, b l ≤ A.card := by
  rw [← ha.sum]
  apply allocation s hr (full_top _) (by decide : 1 ≤ 2) _ h
  intro x hx
  rw [width_top]
  exact volume_le (Multiset.mem_toFinset.mp (rep_sub ha.stable hx))

theorem large_bound (ha : Sound F.q A) (hi : F.Consistent A) (hJ : F.Matches J A)
    (s : Primes S) (hl : ∀ l ∈ S, F.Large l) (hd : ∀ l ∈ S, l ∣ dEnd A) :
    ∑ l ∈ S, F.amount J l l ≤ A.card :=
  spectrum_sum ha s (radical_pos s) (fun l h => large_row ha hi hJ s h (hl l h) (hd l h))

end BaseField

end FrobDef
