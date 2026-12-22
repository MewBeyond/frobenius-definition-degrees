import FrobDef.Marks

/-!
Multiplicity is kept in a multiset. Erasing one occurrence removes one label, even at a
repeated eigenvalue.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical

structure Sound (q : ℕ) (A : Multiset Ω) : Prop where
  positive : 0 < q
  weil : ∀ x ∈ A, Weil q x
  mult : ∀ x ∈ A, ∀ y ∈ block ⊤ x, A.count y = A.count x

def volume (A : Multiset Ω) (x : Ω) := degree x * A.count x

variable {A B : Multiset Ω} {x y z : Ω} {q n : ℕ}

lemma Sound.nz (a : Sound q A) (hx : x ∈ A) : x ≠ 0 := (a.weil _ hx).nz

lemma Sound.closed (a : Sound q A) (hx : x ∈ A) (hy : y ∈ block ⊤ x) : y ∈ A :=
  Multiset.count_pos.mp ((a.mult x hx y hy).symm ▸ Multiset.count_pos.mpr hx)

lemma Sound.stable (a : Sound q A) : Stable ⊤ A.toFinset := by
  intro x hx y hy
  exact Multiset.mem_toFinset.mpr (a.closed (Multiset.mem_toFinset.mp hx) hy)

lemma Sound.clean (a : Sound q A) : Clean A.toFinset :=
  fun _ h => a.nz (Multiset.mem_toFinset.mp h)

lemma Sound.reciprocal (a : Sound q A) (hx : x ∈ A) : mate q x ∈ A :=
  a.closed hx (mate_in (a.weil x hx))

lemma Sound.count_mate (a : Sound q A) (hx : x ∈ A) : A.count (mate q x) = A.count x :=
  a.mult x hx _ (mate_in (a.weil x hx))

lemma repeated : x ∈ A.erase x ↔ 2 ≤ A.count x := by
  rw [← Multiset.count_pos,Multiset.count_erase_self]
  omega

lemma volume_le (hx : x ∈ A) : degree x ≤ volume A x :=
  Nat.le_mul_of_pos_right _ (Multiset.count_pos.mpr hx)

lemma Sound.sum (a : Sound q A) : ∑ x ∈ reps ⊤ A.toFinset, volume A x = A.card := by
  have hm := split_sum a.stable (m := fun x => A.count x)
    (fun x h => a.mult x (Multiset.mem_toFinset.mp h))
  simpa only [width_top,volume,Multiset.toFinset_sum_count_eq] using hm

def endLabels (A : Multiset Ω) := A.bind fun x => A.map (fun y => x/y)

def nsLabels (q : ℕ) (A : Multiset Ω) :=
  A.bind fun x => (A.erase x).map (pairValue q x)

def spanOrder (A : Multiset Ω) := A.toFinset.lcm finiteOrder

def dEnd (A : Multiset Ω) := spanOrder (endLabels A)

def dNS (q : ℕ) (A : Multiset Ω) := spanOrder (nsLabels q A)

lemma in_end : z ∈ endLabels A ↔ ∃ x ∈ A, ∃ y ∈ A, x/y = z := by
  simp only [endLabels,Multiset.mem_bind,Multiset.mem_map]

lemma in_ns : z ∈ nsLabels q A ↔ ∃ x ∈ A, ∃ y ∈ A.erase x, pairValue q x y = z := by
  simp only [nsLabels,Multiset.mem_bind,Multiset.mem_map]

lemma span_pos (A : Multiset Ω) : 0 < spanOrder A :=
  Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun _ _ => (finite_pos _).ne')

lemma span_dvd : spanOrder A ∣ n ↔ ∀ z ∈ A, finiteOrder z ∣ n := by
  simp only [spanOrder,Finset.lcm_dvd_iff,Multiset.mem_toFinset]

lemma span_entry (hx : x ∈ A) : finiteOrder x ∣ spanOrder A :=
  span_dvd.mp (dvd_refl _) x hx

end FrobDef
