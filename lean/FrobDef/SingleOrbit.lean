import FrobDef.PerfectSupport
import FrobDef.SingerEquality

/-!
Rigidity at the half-price minimum for a single prime.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
namespace Singer

variable {F : BaseField} {l q : ℕ} {K : Type} [Field K] {z c u v : K}
    {ζ x : Ω}

lemma exact_orbit {A : Multiset Ω} (ha : Sound q A) (hp : l.Prime)
    (hc : A.card ≤ l-1) (hd : l ∣ dEnd A) :
    ∃ x ∈ A, fixes x = level l ∧ A = (block ⊤ x).val := by
  let S : Finset ℕ := {l}
  have hl : l ∈ S := mem_singleton_self _
  have hs : Primes S := fun k hk => (mem_singleton.mp hk).symm ▸ hp
  have pay (x) (hx : x ∈ A.toFinset) (hh : earn ⊤ (radical S) l 0 x) :
      ∃ x ∈ A, fixes x = level l ∧ A = (block ⊤ x).val := by
    have hv := Multiset.mem_toFinset.mp hx
    have hu : (block ⊤ x).val ≤ A :=
      (Multiset.le_iff_subset (Finset.nodup _)).mpr fun _ hy => ha.closed hv hy
    have hx' := Multiset.card_le_card hu
    rw [← Finset.card_def,block_size] at hx'
    rcases hh with ⟨h,_⟩|h
    · have hd := BaseField.degree_min hp h
      rw [Nat.totient_prime hp] at hd
      have hx0 := degree_pos x
      have hb : fixes x ≤ level l := by simpa [enriched] using h
      have hf : level l ≤ fixes x := by
        by_contra he
        have hi : 2*(level l).index ≤ degree x := split_ineq hb he hx0
        rw [level_index hp.pos,Nat.totient_prime hp] at hi
        omega
      refine ⟨x,hv,le_antisymm hb hf,(Multiset.eq_of_le_of_card_le hu ?_).symm⟩
      rw [← Finset.card_def,block_size]; omega
    have he := joint_price (full_top _) (radical_pos hs) (one_dvd _) (enriched_one ⊤ x)
    rw [Nat.totient_one,mul_one,width_top] at he
    simp only [Nat.zero_add,pow_one] at h
    have := Nat.le_of_dvd (degree_pos x) (h.trans he)
    have := hp.one_lt
    omega
  rw [end_period] at hd
  obtain ⟨u,hu,v,hv,ζ,t,w⟩ :=
    extract (k := fun _ => 0) hs (full_top _) ha.clean hl (by simpa using hd)
  rcases w.place with h|h|h
  · exact pay _ hu h
  · exact pay _ hv h
  exact False.elim (by have := h.2.1; omega)

theorem boundary_inverse [NeZero l] {G : Geometry F} (s : G.StructureData)
    (r : G.RankData) (he : l = F.q^2+F.q+1) (hp : l.Prime) (hz : IsPrimitiveRoot ζ l)
    {A : G.Obj} (hg : G.dim A ≤ (l-1)/2) (hd : l ∣ G.endDegree A) :
    ∃ x, fixes x = level l ∧ G.roots A = (block ⊤ x).val ∧ SignedPlanar F.q ζ l x := by
  rw [r.ends] at hd
  obtain ⟨x,hx,hf,h⟩ := exact_orbit (s.sound A) hp (by rw [s.size]; omega) hd
  exact ⟨x,hf,h,classification he hp hz ((s.sound A).weil x hx) hf.ge⟩

end Singer

end FrobDef
