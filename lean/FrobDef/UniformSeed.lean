import FrobDef.JoinPeriods
import FrobDef.OverSeed

/-!
All primary factors use one elliptic seed. Over a square field the positive scalar seed
accommodates the discounted orbits.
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

def factor (F : BaseField) (J : Family) : ℕ :=
  if J = .supersingular ∧ Odd F.f then 2 else 1

structure Seed (G : Geometry F) (J : Family) (E : G.Obj) : Prop where
  size : G.dim E = 1
  fits : G.fits J E
  period : dEnd (G.roots E) ∣ factor F J
  contains : Even F.f → J ≠ .ordinary → F.scale ∈ G.roots E

lemma seed_diagonal (s : G.StructureData) (hA : G.dim A = 1)
    (he : ∀ z ∈ G.roots A, (angle F.q z)^n = 1) :
    dEnd (G.roots A) ∣ n := by
  have hv := ns_one F.hq (by rw [s.size,hA,mul_one] : (G.roots A).card = 2)
    (by rw [s.determinant,hA,pow_one])
  exact (s.sound A).diagonal.mpr ⟨hv ▸ one_dvd _,fun z hz =>
    finite_dvd.mpr fun _ => he _ hz⟩

lemma scalar_seed (s : G.StructureData) (e : G.EllipticData)
    (hf : Even F.f) (hj : J ≠ .ordinary) : ∃ A, G.Seed J A := by
  let t := 2 * F.p^(F.f/2)
  have ht : t^2 = 4*F.q := by
    rw [show t = _ from rfl,mul_pow,← pow_mul,Nat.div_mul_cancel (even_iff_two_dvd.mp hf),
      BaseField.q]
    rfl
  obtain ⟨A,x,y,hd,ha,hb,hc⟩ := elliptic_trace s e
    (show TraceAllowed F t from ⟨ht.le,Or.inr (Or.inl ⟨hf,ht⟩)⟩)
  have hb' : x + y = 2 * F.scale := by rw [hb,show t = _ from rfl,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_pow,BaseField.scale]
  have hx : x = F.scale := by
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linear_combination x*hb' - hc + F.scale_sq hf
  have hy : y = F.scale := by linear_combination hb' - hx
  have he : ∀ z ∈ G.roots A, angle F.q z = 1 := by
    rw [ha,hx,hy]
    intro z hz
    have he' : z = F.scale := by simpa using hz
    rw [he',angle,F.scale_sq hf,div_self F.nonzero]
  refine ⟨A,hd,marked_fit s hj ?_,dvd_trans ?_ (one_dvd _),fun _ _ => ?_⟩
  · intro z hz
    rw [Marked,he _ hz]; exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1,by decide,one_pow _⟩
  · exact seed_diagonal s hd (fun z hz => by rw [he _ hz,one_pow])
  rw [ha,hx]; simp

end Geometry

end FrobDef
