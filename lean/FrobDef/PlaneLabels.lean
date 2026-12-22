import FrobDef.PlaneSeparation
import FrobDef.Minimizers

/-!
Read signed sets from the occurrence labels and relate Galois conjugation to
multiplication of exponents.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
namespace Singer

variable {F : BaseField} {l q : ℕ} [NeZero l] {S T : Finset (ZMod l)}
    {ζ x : Ω}

def signed (b : Bool) (S : Finset (ZMod l)) (ζ : Ω) :=
  if b then -value S ζ else value S ζ

lemma labels_unique (he : l = F.q^2+F.q+1) (hp : l.Prime)
    (hz : IsPrimitiveRoot ζ l) (hs : Planar F.q S) (ht : Planar F.q T)
    {b c : Bool} (hv : signed b S ζ = signed c T ζ) : b = c ∧ S = T := by
  have hm := values_injective hp hz (hs.1.trans ht.1.symm)
  cases b <;> cases c <;> simp only [signed,Bool.false_eq_true,if_false,if_true,neg_inj] at hv
  · exact ⟨rfl,hm hv⟩
  · exact False.elim (signed_distinct he hp hz hs ht hv)
  · exact False.elim (signed_distinct he hp hz ht hs hv.symm)
  exact ⟨rfl,hm hv⟩

variable [Fact l.Prime] {a : ZMod l} {σ : Γ}

omit [NeZero l] in
lemma signed_move (hz : IsPrimitiveRoot ζ l) (b : Bool) (S : Finset (ZMod l))
    (ha : a ≠ 0) (hσ : σ ζ = ζ^a.val) :
    σ (signed b S ζ) = signed b (dilate a S) ζ := by
  have hv : σ (value S ζ) = value (dilate a S) ζ := by
    rw [value,value,dilate,sum_image (mul_right_injective₀ ha).injOn,map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_pow,hσ,ZMod.val_mul,root_mod hz,pow_mul]
  cases b <;> simp [signed,hv]

lemma signed_block (hz : IsPrimitiveRoot ζ l) (b : Bool) (S : Finset (ZMod l)) (ha : a ≠ 0) :
    signed b (dilate a S) ζ ∈ block ⊤ (signed b S ζ) := by
  have hp : l.Prime := Fact.out
  have hn : ¬ l ∣ a.val := fun h => (ZMod.val_lt a).not_ge
    (Nat.le_of_dvd (Nat.pos_of_ne_zero ((ZMod.val_ne_zero a).mpr ha)) h)
  obtain ⟨σ,_,hσ⟩ := move_generator hp.pos hz (full_top _) (hp.coprime_iff_not_dvd.mpr hn).symm
  exact mem_block.mpr ⟨σ,trivial,signed_move hz b S ha hσ⟩

lemma unit_action (hz : IsPrimitiveRoot ζ l) (σ : Γ) :
    ∃ a : ZMod l, a ≠ 0 ∧ σ ζ = ζ^a.val := by
  have hp : l.Prime := Fact.out
  have ht : IsPrimitiveRoot (σ ζ) l := hz.map_of_injective σ.injective
  obtain ⟨k,hk,he⟩ := hz.eq_pow_of_pow_eq_one ht.pow_eq_one
  have hv : (k:ZMod l).val = k := ZMod.val_natCast_of_lt hk
  refine ⟨k,?_,by rw [hv,he]⟩
  intro h
  rw [h,ZMod.val_zero] at hv
  apply ht.ne_one hp.one_lt
  rw [← he,← hv,pow_zero]

end Singer

end FrobDef
