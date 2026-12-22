import FrobDef.Energy

/-!
A simultaneous box for all occupied coordinates. There is no rounding slack in the
strict diameter bound.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {p : ℕ} [NeZero p] {F : Finset (ZMod p)}

def bucket (x : ZMod p) : Fin 6 :=
  ⟨6*x.val / p,(Nat.div_lt_iff_lt_mul (NeZero.pos p)).mpr (by
    have := ZMod.val_lt x; omega)⟩

lemma bucket_gap {x y : ZMod p} (h : bucket x = bucket y) :
    6*(x.val : ℤ) < 6*(y.val : ℤ) + p := by
  have he : 6*x.val/p = 6*y.val/p := congrArg Fin.val h
  have hi := Nat.lt_div_mul_add (a := 6*x.val) (NeZero.pos p)
  rw [he] at hi
  have := Nat.div_mul_le_self (6*y.val) p
  omega

structure Narrow (F : Finset (ZMod p)) (c : ZMod p) (v : ZMod p → ℤ) : Prop where
  unit : c ≠ 0
  reduce : ∀ i, (v i : ZMod p) = c*i
  width : ∀ i ∈ F, -(p : ℤ) < 6*v i ∧ 6*v i < (p : ℤ)

lemma compress (h : 6^F.card < p) : ∃ c v, Narrow F c v := by
  let g (x : ZMod p) (i : F) := bucket (x*i.val)
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g
    (by rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,ZMod.card]; exact h)
  let v (i : ZMod p) := ((x*i).val : ℤ) - (y*i).val
  refine ⟨x-y,v,sub_ne_zero.mpr hne,?_,?_⟩
  · intro i; simp [v,sub_mul]
  intro i hi
  have hh : bucket (x*i) = bucket (y*i) := congrFun he ⟨i,hi⟩
  have ha := bucket_gap hh
  have hb := bucket_gap hh.symm
  unfold v; omega

omit [NeZero p]

lemma short_inj {u v : ℤ} (hu : -(p : ℤ) < 2*u ∧ 2*u ≤ (p : ℤ))
    (hv : -(p : ℤ) < 2*v ∧ 2*v ≤ (p : ℤ)) (h : (u : ZMod p) = (v : ZMod p)) : u = v := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub u v p).mp h
  have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

variable {c i j k t : ZMod p} {v : ZMod p → ℤ}

lemma Narrow.bound (h : Narrow F c v) (hi : i ∈ F) (hj : j ∈ F) :
    -(p : ℤ) < 3*(v i - v j) ∧ 3*(v i - v j) < (p : ℤ) := by
  have := h.width _ hi
  have := h.width _ hj
  omega

lemma Narrow.same (h : Narrow F c v) (hi : i ∈ F) (hj : j ∈ F)
    (hk : k ∈ F) (ht : t ∈ F) (he : i-j = k-t) : v i - v j = v k - v t := by
  have h1 := h.bound hi hj
  have h2 := h.bound hk ht
  apply short_inj (p := p) (by omega) (by omega)
  rw [Int.cast_sub,Int.cast_sub,h.reduce,h.reduce,h.reduce,h.reduce,← mul_sub,← mul_sub,he]

end FrobDef
