import FrobDef.SingerMotion
import FrobDef.SingerOrder
import FrobDef.ValueDescent

/-!
The order of the characteristic and the integral valuations give local index one. Over a
prime base field these valuations also give ordinarity.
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

lemma full_conjugate (hl : 0 < l) (hx : fixes x = level l)
    {y : Ω} (hy : y ∈ block ⊤ x) : fixes y = level l := by
  have hf : Fixed l x := hx.ge
  refine le_antisymm ?_ (hf.transport hy)
  obtain ⟨τ,_,rfl⟩ := mem_block.mp hy
  intro σ h
  rw [← hx,mem_fixes]
  apply τ.injective
  rw [← fixed_commute hl hf]
  exact h

lemma singer_index (he : l = F.q^2+F.q+1) (hp : l.Prime)
    (hw : Weil F.q x) (hx : fixes x = level l) : F.IndexOK x 1 := by
  have hn := (away he).ne
  constructor
  · intro y hy hr
    have hb := real_degree ((mate_eq (clean_block _ hw.nz y hy)).mp hr)
    rw [degree,full_conjugate hp.pos hx hy,level_index hp.pos,Nat.totient_prime hp] at hb
    have h5 : 5 ≤ l := by nlinarith [F.q_two]
    omega
  intro y hy
  have hv := full_conjugate hp.pos hx hy
  obtain ⟨k,hk⟩ := F.integral_value hp hn hv.ge (integral_conjugate hw.integral hy)
    (clean_block _ hw.nz _ hy)
  obtain ⟨ζ,hz⟩ := primitive hp.pos
  have hu : width F.place.D y = 3*F.f := by
    rw [← order he,← local_degree F.place F.hp ((Nat.coprime_primes F.hp hp).mpr hn) hp.pos hz,
      width,width,hv,level_eq hz hp.pos]
  exact ⟨3*k,by rw [hu,hk]; push_cast; ring⟩

lemma prime_base_ordinary (hp : l.Prime) (hn : F.p ≠ l)
    (hw : Weil F.q x) (hx : Fixed l x) (hf : F.f = 1) :
    F.Ordinary (block ⊤ x).val := by
  intro y hy
  have hb : y ∈ block ⊤ x := hy
  have hy0 := clean_block _ hw.nz _ hb
  obtain ⟨k,hk⟩ := F.integral_value hp hn (hx.transport hb)
    (integral_conjugate hw.integral hb) hy0
  have hq := F.val_q
  rw [← mate_mul F.q hy0,F.add (mate_ne F.hq hy0) hy0] at hq
  have hm : mate F.q y ∈ block ⊤ (mate F.q x) := by
    obtain ⟨σ,_,rfl⟩ := mem_block.mp hb
    exact mem_block.mpr ⟨σ,trivial,mate_map _ σ _⟩
  have hv := F.integral (mate_ne F.hq hy0)
    (integral_conjugate (integral_conjugate hw.integral (mate_in hw)) hm)
  rw [hk,hf,Nat.cast_one] at hq ⊢
  have h : (k : ℚ) ≤ 1 := by linarith
  have hk' : k ≤ 1 := by exact_mod_cast h
  rcases Nat.eq_zero_or_pos k with h0|h1
  · simp [h0]
  simp [show k = 1 by omega]

end Singer

end FrobDef
