import FrobDef.Persistence

/-!
Determine the order of the normalized square from the elliptic trace.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {x y z : Ω} {q a n : ℕ}

lemma angle_relation (hq : 0 < q) (h : x+y = a) (he : x*y = q) :
    (q : Ω) * (angle q x + 1)^2 = (a : Ω)^2 * angle q x := by
  have hq' := cast_ne hq
  unfold angle
  field_simp
  rw [← he,← h]
  ring

lemma third_root (h : z^2+z+1 = 0) : IsPrimitiveRoot z 3 := by
  have he : z^3 = 1 := by linear_combination (z-1) * h
  have hn : z ≠ 1 := by intro e; rw [e] at h; norm_num at h
  apply IsPrimitiveRoot.mk_of_lt _ (by decide) he
  intro n h1 h2 e
  interval_cases n
  · exact hn ((pow_one z).symm.trans e)
  rw [show 3 = 2+1 from rfl,pow_succ,e,one_mul] at he
  exact hn he

lemma fourth_root (h : z^2+1 = 0) : IsPrimitiveRoot z 4 := by
  have he : z^2 = -1 := eq_neg_of_add_eq_zero_left h
  have hf : z^4 = 1 := by rw [show 4 = 2*2 from rfl,pow_mul,he]; norm_num
  have hn : z ≠ 1 := by intro e; rw [e] at h; norm_num at h
  apply IsPrimitiveRoot.mk_of_lt _ (by decide) hf
  intro n h1 h2 e
  interval_cases n
  · exact hn ((pow_one z).symm.trans e)
  · rw [he] at e; norm_num at e
  rw [show 4 = 3+1 from rfl,pow_succ,e,one_mul] at hf
  exact hn hf

lemma sixth_root (h : z^2-z+1 = 0) : IsPrimitiveRoot z 6 := by
  have ht : IsPrimitiveRoot (-z) 3 := third_root (by linear_combination h)
  simpa only [neg_neg] using primitive_minus ht (by decide)

def TestTrace (q a n : ℕ) : Prop :=
  (q = 5 ∧ a = 0 ∧ n = 2) ∨ (q = 4 ∧ a = 2 ∧ n = 3) ∨
  (q = 2 ∧ a = 2 ∧ n = 4) ∨ (q = 3 ∧ a = 3 ∧ n = 6)

lemma trace_order (ht : TestTrace q a n) (hp : 0 < q) (h : x+y = a) (he : x*y = q) :
    IsPrimitiveRoot (angle q x) n := by
  have hr := angle_relation hp h he
  rcases ht with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have hh : (angle 5 x + 1)^2 = 0 := by linear_combination hr / 5
    rw [eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hh)]
    exact IsPrimitiveRoot.neg_one 0 (by decide)
  · exact third_root (by linear_combination hr / 4)
  · exact fourth_root (by linear_combination hr / 2)
  · exact sixth_root (by linear_combination hr / 3)

end FrobDef
