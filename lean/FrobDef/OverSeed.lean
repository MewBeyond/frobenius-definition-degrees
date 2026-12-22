import FrobDef.Identification
import FrobDef.Layer

/-!
A common reference spectrum controls every cross ratio in a product, including ratios
from different prime powers.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical

namespace Geometry

variable {F : BaseField} {G : Geometry F} {A B : G.Obj} {J : Family}
    {l m n k M g : ℕ} {x y ζ : Ω}

def OverSeed (G : Geometry F) (E A : G.Obj) (m : ℕ) :=
  ∀ x ∈ G.roots A, ∃ y ∈ G.roots E, x^m = y^m

variable {E : G.Obj}

lemma OverSeed.raise (h : G.OverSeed E A m) (hd : m ∣ n) : G.OverSeed E A n := by
  intro x hx
  obtain ⟨y,hy,he⟩ := h x hx
  exact ⟨y,hy,power_match hd he⟩

lemma OverSeed.bound (h : G.OverSeed E A m)
    (hd : dEnd (G.roots E) ∣ n) : dEnd (G.roots A) ∣ n*m := by
  apply end_dvd.mpr
  intro x hx y hy
  obtain ⟨u,hu,he⟩ := h x hx
  obtain ⟨v,hv,hf⟩ := h y hy
  have eq : (x/y)^m = (u/v)^m := by rw [div_pow,div_pow,he,hf]
  apply finite_dvd.mpr
  intro ht
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · simp
  have hv' : IsOfFinOrder ((u/v)^m) := eq ▸ ht.pow
  obtain ⟨k,hk,hk'⟩ := isOfFinOrder_iff_pow_eq_one.mp hv'
  have hv'' : IsOfFinOrder (u/v) := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨m*k,mul_pos hm hk,by rw [pow_mul,hk']⟩
  have h1 := finite_dvd.mp (end_dvd.mp hd u hu v hv) hv''
  rw [mul_comm n,pow_mul,eq,pow_right_comm,h1,one_pow]

lemma OverSeed.join (hA : G.OverSeed E A m) (hB : G.OverSeed E B m) {C : G.Obj}
    (he : G.roots C = G.roots A + G.roots B) : G.OverSeed E C m := by
  intro x hx
  rw [he] at hx
  exact (Multiset.mem_add.mp hx).elim (hA x) (hB x)

end Geometry

end FrobDef
