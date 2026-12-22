import FrobDef.LocalBase

/-!
Intersect the two multiplier images. Equal lifts control this intersection, and unequal
images distinguish the two underlying orbits.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Witness

variable {G : GroupQ} {p k R t : ℕ} {ζ u v : Ω} (w : Witness G R p k u v ζ t)
include w

lemma cap [NeZero (p^(k+1))] :
    Nat.card ↥(((fixes u ⊓ slice G R).map (w.hz.autToPow ℚ)) ⊓
        ((fixes v ⊓ slice G R).map (w.hz.autToPow ℚ))) ≤
      budget G R (p^(k+1)) (u^t) := by
  apply spin_bound w.hz (budget_pos _ _ (pow_pos w.hp.pos _) _)
  rintro _ ⟨⟨σ,hs,hσ⟩,⟨τ,ht,rfl⟩⟩
  rw [spin_apply]
  exact equal_shift w.hz w.hu w.link
    ⟨fixes_pow u t hs.1,hs.2⟩ ⟨fixes_pow v t ht.1,ht.2⟩ hσ

lemma small_of_cyclic [IsCyclic (ZMod (p^(k+1)))ˣ] :
    bill G R (p^(k+1)) u ≤ budget G R (p^(k+1)) (u^t) ∨
    bill G R (p^(k+1)) v ≤ budget G R (p^(k+1)) (u^t) := by
  letI : NeZero (p^(k+1)) := ⟨(pow_pos w.hp.pos _).ne'⟩
  have h := cyclic_cap w.hp (a := k) (by rw [multiplier_card]; exact w.dividend u)
    (by rw [multiplier_card]; exact w.dividend v) w.cap
  rw [multiplier_card,multiplier_card] at h
  exact h

lemma cap_unequal (h : budget G R (p^(k+1)) (u^t) < bill G R (p^(k+1)) u) : block G u ≠ block G v := by
  letI : NeZero (p^(k+1)) := ⟨(pow_pos w.hp.pos _).ne'⟩
  intro he
  have hm : u ∈ block G v := he ▸ mem_self G u
  have hc := w.cap
  erw [inf_eq_left.mpr (orbit_image (w.hz.autToPow ℚ) hm R),multiplier_card] at hc
  exact h.not_ge hc

lemma other_right (h : ¬ enriched G p u) : bill G R (p^(k+1)) v ≤ budget G R (p^(k+1)) (u^t) := by
  letI : NeZero (p^(k+1)) := ⟨(pow_pos w.hp.pos _).ne'⟩
  obtain ⟨σ,hs,hσ⟩ := Set.not_subset.mp h
  rw [bill,← multiplier_card w.hz]
  apply spin_bound w.hz (budget_pos _ _ (pow_pos w.hp.pos _) _)
  rintro _ ⟨τ,ht,rfl⟩
  rw [spin_apply]
  exact free_unit w.hp (Nat.succ_pos _) w.hz hσ (w.crossing hs ⟨ht.1,ht.2.2⟩)

lemma other_left (h : ¬ enriched G p v) : bill G R (p^(k+1)) u ≤ budget G R (p^(k+1)) (u^t) := by
  letI : NeZero (p^(k+1)) := ⟨(pow_pos w.hp.pos _).ne'⟩
  obtain ⟨τ,ht,hτ⟩ := Set.not_subset.mp h
  rw [bill,← multiplier_card w.hz]
  apply spin_bound w.hz (budget_pos _ _ (pow_pos w.hp.pos _) _)
  rintro _ ⟨σ,hs,rfl⟩
  rw [spin_apply]
  apply free_unit w.hp (Nat.succ_pos _) w.hz hτ
  rw [correction_symm (pow_pos w.hp.pos _) w.hz]
  exact w.crossing ⟨hs.1,hs.2.2⟩ ht

lemma neither (hu : ¬ enriched G p u) (hv : ¬ enriched G p v) : p^(k+1) ∣ budget G R (p^(k+1)) (u^t) := by
  obtain ⟨σ,hs,hσ⟩ := Set.not_subset.mp hu
  obtain ⟨τ,ht,hτ⟩ := Set.not_subset.mp hv
  exact forced_full w.hp (Nat.succ_pos _) w.hz hτ
    (free_unit w.hp (Nat.succ_pos _) w.hz hσ (w.crossing hs ht))

end Witness

end FrobDef
