import FrobDef.OffCenter

/-!
A smallest spectrum consists of a single signed off-center planar orbit, and every such
orbit occurs.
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

variable {G : Geometry F} {A : G.Obj}

lemma characterization (s : G.StructureData) (r : G.RankData)
    (he : l = F.q^2+F.q+1) (hp : l.Prime) (hz : IsPrimitiveRoot ζ l)
    (hg : G.dim A ≤ (l-1)/2) (hd : l ∣ G.endDegree A) :
    G.dim A = (l-1)/2 ∧ G.endDegree A = l ∧ G.nsDegree A = l ∧
    ∀ x ∈ G.roots A, G.roots A = (block ⊤ x).val ∧ OffCenter F.q ζ l x := by
  have h5 : 5 ≤ l := by nlinarith [F.q_two]
  obtain ⟨y,hy,hb,_⟩ := boundary_inverse s r he hp hz hg hd
  have hw : Weil F.q y := (s.sound A).weil y (by rw [hb]; exact mem_self _ _)
  have hv : G.endDegree A ∣ l := by
    rw [r.ends,hb]
    have hne : ¬l ∣ F.q := by
      intro H
      exact (away he).not_ge (Nat.le_of_dvd F.hp.pos (hp.dvd_of_dvd_pow (show l ∣ F.p ^ F.f from H)))
    exact internal_period hp h5 hne hw hy.ge
  have hd' := (Geometry.all_definitions s r A).1
  have hu : l ∣ G.nsDegree A := by
    rw [r.ns A]
    rw [r.ends] at hd
    exact away_from_six (s.sound A) hp h5 hd
  refine ⟨?_,Nat.dvd_antisymm hv hd,Nat.dvd_antisymm (hd'.trans hv) hu,?_⟩
  · have ha := s.size A
    rw [hb,← Finset.card_def,block_size,degree,hy,level_index hp.pos,Nat.totient_prime hp] at ha
    omega
  intro x hx
  have hmem : x ∈ block ⊤ y := by rw [hb] at hx; exact hx
  exact ⟨by rw [block_eq hmem,hb],necessary he hp hz (full_conjugate hp.pos hy hmem)
    ((s.sound A).weil _ hx)⟩

theorem minimizers (s : G.StructureData) (hs : G.SimpleData) (r : G.RankData)
    (he : l = F.q^2+F.q+1) (hp : l.Prime) (hz : IsPrimitiveRoot ζ l) :
    (∃ A, G.dim A = (l-1)/2 ∧ x ∈ G.roots A ∧
      G.endDegree A = l ∧ G.nsDegree A = l) ↔ OffCenter F.q ζ l x := by
  constructor
  · rintro ⟨A,hg,hx,hd,_⟩
    exact ((characterization s r he hp hz hg.le (dvd_of_eq hd.symm)).2.2.2 x hx).2
  intro h
  have ht := (parameter_test he hp hz).mpr h
  have h5 : 5 ≤ l := by nlinarith [F.q_two]
  obtain ⟨A,_,hg,hd,ha⟩ := Geometry.realize_test s hs hp h5 ht
  rw [Nat.totient_prime hp] at hg
  rw [← r.ns] at hd
  obtain ⟨_,h₁,h₂,_⟩ := characterization s r he hp hz hg.le
    (hd.trans (Geometry.all_definitions s r A).1)
  exact ⟨A,hg,by rw [ha]; exact mem_self _ _,h₁,h₂⟩

end Singer

end FrobDef
