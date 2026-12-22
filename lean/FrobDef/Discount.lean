import FrobDef.SimpleIndex

/-!
The discounted class contributes exactly half the usual dimension and preserves the
supersingular condition.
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

lemma marked_fit (s : G.StructureData) (h : J ≠ .ordinary)
    (hm : ∀ x ∈ G.roots A, Marked F.q x) : G.fits J A := by
  cases J with
  | all => trivial
  | ordinary => exact False.elim (h rfl)
  | supersingular => exact (scalar_iff (s.sound A)).mpr hm

lemma discounted (s : G.StructureData) (hs : G.SimpleData)
    (hl : l.Prime) (h5 : 5 ≤ l) (hne : F.p ≠ l)
    (hd : F.Discount J l) (k : ℕ) :
    ∃ A : G.Obj, G.fits J A ∧ G.dim A = (l^(k+1)).totient / 2 ∧
      l^(k+1) ∣ dNS F.q (G.roots A) ∧ l^(k+1) ∣ dEnd (G.roots A) ∧
      ∀ z ∈ G.roots A, z^(l^(k+1)) = F.scale^(l^(k+1)) := by
  have hm := pow_pos hl.pos (k+1)
  obtain ⟨ζ,hz⟩ := primitive hm
  have hw := F.scale_weil hd.1 hm hz
  obtain ⟨A,ha⟩ := simple_one hs hw (minimal_index hl h5 hne hd hz)
  have hx : F.scale*ζ ∈ G.roots A := by rw [ha]; exact mem_self _ _
  have hc := ((Nat.coprime_primes Nat.prime_two hl).mpr
    (show 2 ≠ l by omega)).pow_right (k+1)
  obtain ⟨σ,_,he⟩ := move_generator hm hz (full_top _) hc
  have hy : F.scale*ζ^2 ∈ G.roots A := by
    rw [ha]
    exact mem_block.mpr ⟨σ,trivial,by rw [map_mul,F.scale_fixed,he]⟩
  have h0 := hz.ne_zero hm.ne'
  have ht : F.scale*ζ^2 ≠ F.scale*ζ := by
    intro e
    have hi : 1 < l^(k+1) := one_lt_pow₀ hl.one_lt (Nat.succ_ne_zero _)
    have ee := ratio_scaled (F := F) h0
    rw [e,div_self hw.nz] at ee
    exact hz.ne_one hi ee.symm
  refine ⟨A,marked_fit s hd.2.1 ?_,?_,?_,?_,?_⟩
  · rw [ha]
    exact fun _ h => (F.scale_mark hd.1 hm hz).move h
  · have hm' := s.size A
    rw [ha,← Finset.card_def,block_size,F.scale_price hm hz] at hm'
    omega
  · have h3 := ((Nat.coprime_primes (by decide : Nat.Prime 3) hl).mpr
      (show 3 ≠ l by omega)).pow_right (k+1)
    have hn := ns_value (q := F.q) hx ((Multiset.mem_erase_of_ne ht).mpr hy)
    rwa [product_scaled hd.1,finite_primitive hm (hz.pow_of_coprime 3 h3)] at hn
  · have hn := end_value hy hx
    rwa [ratio_scaled h0,finite_primitive hm hz] at hn
  rw [ha]; intro z hz'
  obtain ⟨τ,_,rfl⟩ := mem_block.mp hz'
  rw [← map_pow,mul_pow,hz.pow_eq_one,mul_one,map_pow,F.scale_fixed]

end Geometry

end FrobDef
