import FrobDef.Layer

/-!
Two primitive twists of elliptic labels survive in the layer and give the required
normalized product.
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

lemma twist_contribution (hz : IsPrimitiveRoot ζ m) (hn : 0 < n) (hm : n < m)
    (hx : x ≠ 0) : contribution n m (x*ζ) x = 1 := by
  apply if_pos
  rw [mul_pow,hz.pow_eq_one,mul_one,mul_pow]
  exact ⟨rfl,fun e => hm.not_ge (Nat.le_of_dvd hn (hz.dvd_of_pow_eq_one n
    ((mul_eq_left₀ (pow_ne_zero _ hx)).mp e)))⟩

lemma Layer.twists (h : G.Layer n m x y A) (hz : IsPrimitiveRoot ζ m)
    (hn : 0 < n) (hm : n < m) (hx : x ≠ 0) (hy : y ≠ 0) :
    x*ζ ∈ G.roots A ∧ y*ζ ∈ (G.roots A).erase (x*ζ) := by
  have hc := twist_contribution hz hn hm hx
  have hd := twist_contribution hz hn hm hy
  refine ⟨?_,?_⟩
  · rw [← Multiset.count_pos,h.counts,hc]; omega
  by_cases e : y*ζ = x*ζ
  · rw [e] at hd
    rw [e,repeated,h.counts,hc,hd]
  rw [Multiset.mem_erase_of_ne e,← Multiset.count_pos,h.counts,hd]; omega

lemma Layer.delivers (h : G.Layer n m x y A) (hz : IsPrimitiveRoot ζ m)
    (hn : 0 < n) (hm : n < m) (hc : Nat.Coprime 2 m) (hp : x*y = F.q) :
    m ∣ dNS F.q (G.roots A) ∧ m ∣ dEnd (G.roots A) := by
  have hm' := hn.trans hm
  have hne := (show x*y ≠ 0 by rw [hp]; exact F.nonzero)
  have hx := left_ne_zero_of_mul hne
  have hy := right_ne_zero_of_mul hne
  obtain ⟨ha,hb⟩ := h.twists hz hn hm hx hy
  have hz' := hz.pow_of_coprime 2 hc
  have hl := (h.twists hz' hn hm hx hy).1
  constructor
  · have hh := ns_value (q := F.q) ha hb
    rwa [pairValue,mul_mul_mul_comm,hp,← sq,mul_div_cancel_left₀ _ F.nonzero,
      finite_primitive hm' hz'] at hh
  have hh := end_value hl ha
  rwa [mul_div_mul_left _ _ hx,sq,mul_div_cancel_right₀ _ (hz.ne_zero hm'.ne'),
    finite_primitive hm' hz] at hh

end Geometry

end FrobDef
