import FrobDef.Base

/-!
The subgroups fixing all roots of unity of a given order. We compute indices in the
absolute group and compare their restrictions at different levels.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {x y ζ : Ω} {σ τ : Γ} {n m : ℕ}

lemma primitive (hn : 0 < n) : ∃ z : Ω, IsPrimitiveRoot z n := by
  letI := IsSepClosed.isCyclotomicExtension ({n} : Set ℕ) Ω
    (fun a _ h => by haveI : NeZero a := ⟨h⟩; infer_instance)
  exact IsCyclotomicExtension.exists_isPrimitiveRoot Ω Ω (Set.mem_singleton n) hn.ne'

lemma reduce_root (hz : IsPrimitiveRoot ζ n) (hn : 0 < n) (h : m ∣ n) :
    IsPrimitiveRoot (ζ ^ (n/m)) m :=
  hz.pow hn (Nat.div_mul_cancel h).symm

def level (n : ℕ) : GroupQ :=
  ⨅ z : {z : Ω // z^n = 1}, fixes z.val

lemma mem_level : σ ∈ level n ↔ ∀ z : Ω, z ^ n = 1 → σ z = z := by
  simp [level,Subgroup.mem_iInf]

lemma pow_supplies (h : n ∣ m) (hx : x ^ n = 1) : x ^ m = 1 := by
  obtain ⟨k,rfl⟩ := h
  rw [pow_mul,hx,one_pow]

lemma level_anti (h : n ∣ m) : level m ≤ level n :=
  fun _ a => mem_level.mpr fun _ hx => mem_level.mp a _ (pow_supplies h hx)

lemma level_eq (hz : IsPrimitiveRoot ζ n) (hn : 0 < n) : level n = fixes ζ := by
  haveI : NeZero n := ⟨hn.ne'⟩
  ext σ
  rw [mem_level,mem_fixes]
  refine ⟨fun h => h _ hz.pow_eq_one,fun h z he => ?_⟩
  obtain ⟨i,_,rfl⟩ := hz.eq_pow_of_pow_eq_one he
  rw [map_pow,h]

lemma level_index (hn : 0 < n) : (level n).index = n.totient := by
  obtain ⟨ζ,hz⟩ := primitive hn
  rw [level_eq hz hn]
  exact width_of_primitive hz hn

instance level_normal (n : ℕ) : (level n).Normal := by
  refine ⟨fun σ h τ => mem_level.mpr fun z hz => ?_⟩
  change τ (σ (τ.symm z)) = z
  rw [mem_level.mp h _ (show (τ.symm z)^n = 1 by rw [←map_pow,hz,map_one])]
  exact τ.apply_symm_apply z

lemma pow_unique (h : m.Coprime n) (hx : x^m = 1) (hy : x^n = 1) : x = 1 := by
  have hh : orderOf x ∣ 1 := h.gcd_eq_one ▸ Nat.dvd_gcd
    (orderOf_dvd_of_pow_eq_one hx) (orderOf_dvd_of_pow_eq_one hy)
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hh)

lemma level_mul (h : m.Coprime n) : level (m*n) = level m ⊓ level n := by
  refine le_antisymm (le_inf (level_anti (dvd_mul_right m n))
    (level_anti (dvd_mul_left n m))) ?_
  intro σ hs
  refine mem_level.mpr fun z hz => ?_
  by_cases h0 : z = 0
  · simp [h0]
  have aux : (σ z/z)^m = 1 := by
    rw [div_pow, ←map_pow,mem_level.mp hs.2 _ (by rw [←pow_mul,hz]),div_self (pow_ne_zero _ h0)]
  have auy : (σ z/z)^n = 1 := by
    rw [div_pow, ←map_pow,mem_level.mp hs.1 _ (by rw [←pow_mul,mul_comm,hz]),
      div_self (pow_ne_zero _ h0)]
  exact (div_eq_one_iff_eq h0).mp (pow_unique h aux auy)

lemma commutes_at (hn : 0 < n) (hz : ζ^n = 1) (σ τ : Γ) :
    σ (τ ζ) = τ (σ ζ) := by
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨z,h⟩ := primitive hn
  obtain ⟨i,_,rfl⟩ := h.eq_pow_of_pow_eq_one hz
  obtain ⟨a,_,ha⟩ := h.eq_pow_of_pow_eq_one
    (show (σ z)^n = 1 by rw [←map_pow,h.pow_eq_one,map_one])
  obtain ⟨b,_,hb⟩ := h.eq_pow_of_pow_eq_one
    (show (τ z)^n = 1 by rw [←map_pow,h.pow_eq_one,map_one])
  simp only [map_pow]
  rw [←ha,←hb,map_pow,map_pow,←ha,←hb,←pow_mul z a b,←pow_mul z b a,mul_comm a b]

end FrobDef
