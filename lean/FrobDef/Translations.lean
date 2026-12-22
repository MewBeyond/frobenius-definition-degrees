import FrobDef.Freedom

/-!
The stabilizer of the common power, between the cyclotomic kernel and the two point
stabilizers.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {x y ζ : Ω} {G H : GroupQ} {n : ℕ}

def step (x : Ω) (σ : Γ) := σ x / x

lemma step_ne (hx : x ≠ 0) (σ : Γ) : step x σ ≠ 0 :=
  div_ne_zero ((map_ne_zero_iff σ σ.injective).mpr hx) hx

lemma step_pow (hx : x ≠ 0) {σ : Γ} (h : σ ∈ fixes (x^n)) :
    step x σ ^ n = 1 := by
  rw [step,div_pow,← map_pow,mem_fixes.mp h,div_self (pow_ne_zero _ hx)]

lemma step_self (hx : x ≠ 0) (σ : Γ) : step x σ * x = σ x :=
  div_mul_cancel₀ _ hx

lemma fixes_pow (x : Ω) (n : ℕ) : fixes x ≤ fixes (x^n) := by
  intro σ h
  rw [mem_fixes,map_pow,mem_fixes.mp h]

def translations (hx : x ≠ 0) (hl : H ≤ level n) (hp : H ≤ fixes (x^n)) :
    H →* Ωˣ where
  toFun σ := Units.mk0 (step x σ.val) (step_ne hx _)
  map_one' := Units.ext (div_self hx)
  map_mul' σ τ := by
    apply Units.ext
    change σ.val (τ.val x) / x = step x σ.val * step x τ.val
    rw [← step_self hx τ.val,map_mul,mem_level.mp (hl σ.property) _
      (step_pow hx (hp τ.property)),mul_div_assoc, mul_comm]; rfl

lemma translation_size (hx : x ≠ 0) (hl : H ≤ level n) (hp : H ≤ fixes (x^n)) :
    Nat.card (translations hx hl hp).range = width H x := by
  rw [← Subgroup.index_ker]
  suffices (translations hx hl hp).ker = (fixes x).subgroupOf H by
    rw [this]; rfl
  ext σ
  rw [MonoidHom.mem_ker,← Units.val_inj]
  exact div_eq_one_iff_eq hx

lemma translation_exponent (hx : x ≠ 0) (hl : H ≤ level n) (hp : H ≤ fixes (x^n))
    {σ : Γ} (hσ : σ ∈ H) : step x σ ^ width H x = 1 := by
  rw [← translation_size hx hl hp]
  let f := translations hx hl hp
  have he := pow_card_eq_one' (x := f.rangeRestrict ⟨σ,hσ⟩)
  exact congrArg (fun t : f.range => (t.val : Ω)) he

lemma width_tower (G : GroupQ) (h : fixes x ≤ fixes y) :
    width (fixes y ⊓ G) x * width G y = width G x := by
  rw [width,width,width,Subgroup.relIndex_inf_mul_relIndex,inf_eq_left.mpr h]

lemma width_pow (G : GroupQ) (x : Ω) (n : ℕ) : width G (x^n) ∣ width G x :=
  width_dvd (fixes_pow _ _) G

lemma shift_exponent (hx : x ≠ 0) (hl : G ≤ level n)
    {σ : Γ} (hs : σ ∈ G) (he : step x σ ^ n = 1) :
    step x σ ^ width G x = 1 := by
  have hh : σ ∈ fixes (x^n) := by
    rwa [step,div_pow,← map_pow,div_eq_one_iff_eq (pow_ne_zero n hx)] at he
  rw [← width_tower G (fixes_pow x n),pow_mul,
    translation_exponent hx (inf_le_right.trans hl) inf_le_left ⟨hh,hs⟩,one_pow]

end FrobDef
