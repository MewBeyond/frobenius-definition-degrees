import FrobDef.Descent

/-!
The subgroup determined by a coefficient field has finite index. Enlarging the
polynomial degree by repeated factors preserves control of its period.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open Polynomial
open scoped Classical
universe u

variable {K : Type u} [Field K] [NumberField K]

def embedding (K : Type u) [Field K] [NumberField K] : K →+* Ω :=
  (IsAlgClosed.lift (R := ℚ) (S := K) (M := Ω)).toRingHom

lemma field_group (ι : K →+* Ω) :
    ∃ G : GroupQ, G.index ≠ 0 ∧ ∀ σ ∈ G, ∀ a, σ (ι a) = ι a := by
  obtain ⟨x,hx⟩ := Field.exists_primitive_element ℚ K
  refine ⟨fixes (ι x),(degree_pos _).ne',fun σ hσ a => ?_⟩
  have ha : a ∈ IntermediateField.adjoin ℚ ({x} : Set K) := by rw [hx]; trivial
  refine IntermediateField.adjoin_induction ℚ (p := fun z _ => σ (ι z) = ι z)
    ?_ ?_ ?_ ?_ ?_ ha
  · rintro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact hσ
  · intro t
    have h := RingHom.ext_rat (ι.comp (algebraMap ℚ K)) iq
    change σ ((ι.comp (algebraMap ℚ K)) t) = (ι.comp (algebraMap ℚ K)) t
    rw [h]; exact σ.commutes t
  · intro y z _ _ hy hz
    rw [map_add,map_add,hy,hz]
  · intro y _ hy
    rw [map_inv₀,map_inv₀,hy]
  · intro y z _ _ hy hz
    rw [map_mul,map_mul,hy,hz]

omit [NumberField K] in
lemma enlarge (ι : K →+* Ω) [CharZero K] {M d : ℕ} (hm : 0 < M) (hd : minimumDegree M ≤ d) :
    ∃ f : K[X], ValidPoly f ∧ f.natDegree = d ∧ M ∣ torsion ι f := by
  obtain ⟨g,hg,ht,he⟩ := rational_attainment hm
  let a := g.map (algebraMap ℚ K)
  let b := (X-C (1 : K))^(d-g.natDegree)
  have ha : a.eval 0 ≠ 0 := by
    have hh := eval₂_at_apply (p := g) (algebraMap ℚ K) 0
    rw [map_zero] at hh
    rw [show a = g.map _ from rfl,eval_map,hh]
    exact (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr hg.constant
  have hb : b.eval 0 ≠ 0 := by simp [b,eval_pow]
  have hi : (a*b).natDegree = d := by
    rw [natDegree_mul (ne_of_eval ha) (ne_of_eval hb)]
    simp only [a,b,natDegree_map,natDegree_pow,natDegree_X_sub_C,mul_one,he]
    exact Nat.add_sub_of_le hd
  refine ⟨a*b,⟨?_,by rw [eval_mul]; exact mul_ne_zero ha hb⟩,hi,?_⟩
  · rw [hi]; exact hg.positive.trans_le (he.le.trans hd)
  rw [torsion,zeros_mul _ (ne_of_eval ha) (ne_of_eval hb)]
  refine (dvd_of_eq ht.symm).trans (period_mono ?_)
  intro z hz
  apply mem_union_left
  rw [mem_zeros (ne_of_eval ha)]
  rw [show a = g.map _ from rfl,eval₂_map,RingHom.ext_rat (ι.comp (algebraMap ℚ K)) iq]
  exact (mem_zeros (ne_of_eval hg.constant)).mp hz

end FrobDef
