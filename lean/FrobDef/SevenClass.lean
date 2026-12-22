import FrobDef.OrdinaryTwist

/-!
A trace-one quadratic seed and a seventh root produce the ordinary class of dimension
three.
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

lemma seven_covers (hx : gaussSeven ζ ≠ 0) (hz : IsPrimitiveRoot ζ 7)
    (he : G.roots A = (block ⊤ (gaussSeven ζ*ζ)).val) :
    7 ∣ dEnd (G.roots A) := by
  obtain ⟨σ,hs⟩ := seven_move hz
  have h1 : gaussSeven ζ*ζ ∈ G.roots A := by rw [he]; exact mem_self _ _
  have h2 : gaussSeven ζ*ζ^2 ∈ G.roots A := by
    rw [he]
    exact mem_block.mpr ⟨σ,trivial,hs⟩
  have hu := end_value h2 h1
  rw [mul_div_mul_left _ _ hx,pow_two,mul_div_cancel_right₀ _ (hz.ne_zero (by decide)),
    finite_primitive (by decide : 0 < 7) hz] at hu
  exact hu

lemma seven_degree (s : G.StructureData) (hz : IsPrimitiveRoot ζ 7)
    (he : G.roots A = (block ⊤ (gaussSeven ζ*ζ)).val) :
    G.dim A ≤ 3 := by
  have hp : Nat.Prime 7 := by decide
  have hd := Subgroup.index_dvd_of_le (seven_fixed hz)
  rw [level_index hp.pos,Nat.totient_prime hp] at hd
  have hh : degree (gaussSeven ζ*ζ) ≤ 6 := Nat.le_of_dvd (by decide) hd
  have hu := s.size A
  rw [he,← Finset.card_def,block_size] at hu
  omega

lemma seven_seed (s : G.StructureData) (e : G.EllipticData)
    (hq : F.q = 2) (hz : IsPrimitiveRoot ζ 7) :
    ∃ E, G.Seed .ordinary E ∧ gaussSeven ζ ∈ G.roots E := by
  obtain ⟨E,x,y,hd,he,ht,hp⟩ := elliptic_trace s e (trace_one_ok F)
  rw [Nat.cast_one] at ht
  have ho := ordinary_pair s he ht hp
  have hn := ns_one F.hq (by rw [s.size,hd,mul_one] : (G.roots E).card = 2)
    (by rw [s.determinant,hd,pow_one])
  have hv := trivial_order (s.sound E) (fun _ hx => none_marked (s.sound E) ho hx) hn
  refine ⟨E,⟨hd,ho,by rw [hv]; exact one_dvd _,fun _ hj => False.elim (hj rfl)⟩,?_⟩
  rw [hq,Nat.cast_ofNat] at hp
  rw [he]
  simpa using seven_pair hz ht hp

lemma make_seven (s : G.StructureData) (hs : G.SimpleData)
    (e : G.EllipticData) (hq : F.q = 2) :
    ∃ E A : G.Obj, G.Seed .ordinary E ∧ G.fits .ordinary A ∧ G.OverSeed E A 7 ∧
      G.dim A ≤ 3 ∧ 7 ∣ dEnd (G.roots A) := by
  obtain ⟨ζ,hz⟩ := primitive (by decide : 0 < 7)
  obtain ⟨E,u,hx⟩ := seven_seed s e hq hz
  have hw := (s.sound E).weil _ hx
  obtain ⟨A,he⟩ := simple_one hs (twist_weil hw hz (by decide))
    (ordinary_index s u.fits hx hz (by decide))
  have hv : G.OverSeed E A 7 := by
    intro y hy
    rw [he] at hy
    obtain ⟨z,hz',hh,_⟩ := ordinary_conjugate s hx hz (by decide) hy
    exact ⟨z,hz',hh⟩
  exact ⟨E,A,u,match_transfer s u.fits (by decide : 0 < 7) hv,hv,seven_degree s hz he,
    seven_covers hw.nz hz he⟩

end Geometry

end FrobDef
