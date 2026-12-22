import FrobDef.UniformSeed

/-!
Choose an elliptic reference with the required parity and family, uniformly across all
prime divisors.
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

lemma imaginary_seed (s : G.StructureData) (e : G.EllipticData)
    (hf : Odd F.f) : ∃ A, G.Seed .supersingular A := by
  have ht : TraceAllowed F 0 :=
    ⟨by simp,Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl hf,rfl⟩)))⟩
  obtain ⟨A,x,y,hd,ha,hb,hc⟩ := elliptic_trace s e ht
  rw [Nat.cast_zero] at hb
  have he : ∀ z ∈ G.roots A, (angle F.q z)^2 = 1 := by
    rw [ha]; intro z hz
    change z ∈ x ::ₘ {y} at hz
    rw [Multiset.mem_cons,Multiset.mem_singleton] at hz
    have hv : z^2 = -(F.q:Ω) := by
      rcases hz with rfl|rfl
      · linear_combination z*hb - hc
      · linear_combination z*hb - hc
    rw [angle,hv,neg_div,div_self F.nonzero]; norm_num
  refine ⟨A,hd,marked_fit s (by decide) ?_,?_,fun h => False.elim (Nat.not_even_iff_odd.mpr hf h)⟩
  · exact fun z hz => isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,he _ hz⟩
  rw [factor,if_pos ⟨rfl,hf⟩]
  exact seed_diagonal s hd he

lemma simple_seed (s : G.StructureData) (e : G.EllipticData)
    (hj : J ≠ .supersingular) (hc : ¬ (Even F.f ∧ J ≠ .ordinary)) :
    ∃ A, G.Seed J A := by
  obtain ⟨A,hd,ho⟩ := ordinary_seed s e
  have hn := ns_one F.hq (by rw [s.size,hd,mul_one] : (G.roots A).card = 2)
    (by rw [s.determinant,hd,pow_one])
  have he := trivial_order (s.sound A) (fun _ hx => none_marked (s.sound A) ho hx) hn
  refine ⟨A,hd,?_,by rw [he]; exact one_dvd _,fun hf hj' => False.elim (hc ⟨hf,hj'⟩)⟩
  cases J with
  | all => trivial
  | ordinary => exact ho
  | supersingular => exact False.elim (hj rfl)

lemma choose_seed (s : G.StructureData) (e : G.EllipticData) (J : Family) :
    ∃ A, G.Seed J A := by
  by_cases hc : Even F.f ∧ J ≠ .ordinary
  · exact scalar_seed s e hc.1 hc.2
  by_cases hj : J = .supersingular
  · subst J
    exact imaginary_seed s e (Nat.not_even_iff_odd.mp fun hf => hc ⟨hf,by decide⟩)
  exact simple_seed s e hj hc

end Geometry

end FrobDef
