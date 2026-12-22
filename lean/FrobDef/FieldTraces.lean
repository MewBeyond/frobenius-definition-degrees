import FrobDef.TraceTable
import FrobDef.AllQuotients

/-!
Select a Waterhouse trace for each allowed order and check the normalized square directly.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace Geometry

variable {F : BaseField} {G : Geometry F} {n a : ℕ} {x y : Ω}

lemma trace_witness (h : F.TracePeriod n) :
    ∃ a : ℕ, TraceAllowed F a ∧ ∀ x y : Ω, x + y = a → x*y = F.q →
      IsPrimitiveRoot (angle F.q x) n := by
  have hq := F.nonzero
  rcases h with ⟨rfl,h₂⟩ | ⟨rfl,hf,h₃⟩ | ⟨rfl,ho,h₄⟩ | ⟨rfl,ho,h₆⟩
  · refine ⟨0,⟨by simp,.inr (.inr (.inr (.inr ⟨h₂,rfl⟩)))⟩,?_⟩
    intro x y he hp
    have h := angle_relation F.hq he hp
    rw [Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at h
    have h0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hq)
    rw [eq_neg_of_add_eq_zero_left h0]
    exact IsPrimitiveRoot.neg_one 0 (by decide)
  · obtain ⟨a,_,ha⟩ := F.square_base hf
    refine ⟨a,⟨by omega,.inr (.inr (.inl ⟨hf,h₃,ha⟩))⟩,?_⟩
    intro x y he hp
    have h := angle_relation F.hq he hp
    rw [← Nat.cast_pow,ha] at h
    apply third_root
    apply mul_left_cancel₀ hq
    linear_combination h
  · obtain ⟨a,ha⟩ := F.trace_square_exists ho
    refine ⟨a,⟨?_,.inr (.inr (.inr (.inl ⟨ho,.inl h₄,ha⟩)))⟩,?_⟩
    · rw [ha,h₄]; omega
    intro x y he hp
    have h := angle_relation F.hq he hp
    rw [← Nat.cast_pow,ha,h₄,Nat.cast_mul,Nat.cast_ofNat] at h
    apply fourth_root
    apply mul_left_cancel₀ hq
    linear_combination h
  obtain ⟨a,ha⟩ := F.trace_square_exists ho
  refine ⟨a,⟨?_,.inr (.inr (.inr (.inl ⟨ho,.inr h₆,ha⟩)))⟩,?_⟩
  · rw [ha,h₆]; omega
  intro x y he hp
  have h := angle_relation F.hq he hp
  rw [← Nat.cast_pow,ha,h₆,Nat.cast_mul,Nat.cast_ofNat] at h
  apply sixth_root
  apply mul_left_cancel₀ hq
  linear_combination h

lemma elliptic_marked (s : G.StructureData) (e : G.EllipticData) (h : F.TracePeriod n) :
    ∃ A, G.dim A = 1 ∧ dEnd (G.roots A) = n ∧ ∀ z ∈ G.roots A, Marked F.q z := by
  obtain ⟨a,ha,hw⟩ := trace_witness h
  obtain ⟨A,x,y,hA,he,hs,hp⟩ := elliptic_trace s e ha
  exact ⟨A,hA,ends_of_pair s hA he (F.trace_period_pos h) (hw x y hs hp)⟩

end Geometry

end FrobDef
