import FrobDef.OddMass

/-!
Sum the dyadic strata and let the cutoff tend to infinity. This also gives the relative
natural density among primes.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
open Real
namespace Primes

variable {p t r : ℕ} {A : Places}

lemma Landau.tower (P : Landau A) (hp : p.Prime) (h : t ≤ r) :
    Density (A.splits (towerGroup p t r)) (towerDegree p t r : ℝ)⁻¹ := by
  have he := index_tower hp h
  rw [← he]
  exact P.split _ (presented_tower hp h) (by rw [he]; exact tower_pos _ _ _)

lemma Landau.stratum (P : Landau A) (hp : p.Prime) (t : ℕ) :
    Density (fun l => oddTail p t l ∧ ¬oddTail p (t+1) l) (rest p t - rest p (t+1)) := by
  rw [← rest_step]
  apply change_primes ((P.tower hp (le_refl t)).diff (P.tower hp (Nat.le_succ t))
    (fun _ _ h => nestedTower p t h))
  filter_upwards [eventually_gt_atTop 2,eventually_gt_atTop p] with l ho he hl
  simp only [Places.splits,A.lift_eq hl]
  exact (layer_test _ hp hl he ho t).symm

lemma Landau.truncation (P : Landau A) (hp : p.Prime) (t : ℕ) :
    Tendsto (fun x => rate (oddTail p 0) x - rate (oddTail p t) x)
      atTop (𝓝 (rest p 0 - rest p t)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hd := P.stratum hp t
    unfold Density at hd
    have ht := ih.add hd
    rw [sub_add_sub_cancel] at ht
    refine ht.congr' (Eventually.of_forall fun x => ?_)
    simp only [rate_sub (fun l _ => tail_subset p t l),sub_add_sub_cancel]

lemma Landau.odd_tail (P : Landau A) (hp : p.Prime) : Density (oddTail p 0) (rest p 0) := by
  let u (t : ℕ) (x : ℝ) := rate (oddTail p 0) x - rate (oddTail p t) x
  let b (t l : ℕ) := twoPower t ∣ l - 1
  have hu : Tendsto (fun n => rest p 0 - rest p n) atTop (𝓝 (rest p 0)) := by
    simpa using (tendsto_const_nhds (x := rest p 0)).sub (rest_zero p)
  have he := tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop_atTop_of_one_lt (r := (2:ℝ)) (by norm_num))
  have hv (t : ℕ) : Tendsto (rate (b t)) atTop (𝓝 ((2:ℝ)^t)⁻¹) := P.congruence t
  refine bracket (u := u) (P.truncation hp) (fun t => (P.truncation hp t).add (hv t))
    ?_ ?_ hu (by simpa only [Function.comp_def,add_zero] using hu.add he)
  · intro t
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    exact sub_le_self _ (rate_nn _ hx)
  intro t
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have ht : rate (oddTail p t) x ≤ rate (b t) x :=
    rate_le (fun _ _ h => h.2) hx
  linarith

lemma Landau.even_order (P : Landau A) (hp : p.Prime) :
    Density (fun l => 2 ∣ residueOrder p l) (evenConstant p) := by
  rw [← complement_zero]
  apply change_primes (P.pnt.diff (P.odd_tail hp) (fun _ _ _ => trivial))
  filter_upwards [eventually_gt_atTop 2] with l h hl
  have ho := Nat.odd_iff.mp (hl.odd_of_ne_two h.ne')
  have hd : twoPower 0 ∣ l - 1 := by
    change 2 ∣ l-1
    omega
  simp [oddTail,allP,hd,← Nat.not_even_iff_odd,even_iff_two_dvd]
  omega

lemma Landau.natural (P : Landau A) {b : ℕ → Prop} {δ : ℝ} (hb : Density b δ) :
    Tendsto (fun x => count b x / count allP x) atTop (𝓝 δ) := by
  have ha := P.pnt
  unfold Density at *
  have ht := hb.div ha one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hl : 0 < log x / x := div_pos (log_pos hx) (by linarith)
  exact mul_div_mul_right _ _ hl.ne'

lemma Landau.even_natural (P : Landau A) (hp : p.Prime) :
    Tendsto (fun x => count (fun l => 2 ∣ residueOrder p l) x / count allP x)
      atTop (𝓝 (if p = 2 then 17/24 else 2/3)) := P.natural (P.even_order hp)

end Primes

end FrobDef
