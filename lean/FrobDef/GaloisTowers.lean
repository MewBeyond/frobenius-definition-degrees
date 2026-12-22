import FrobDef.RadicalTowers

/-!
Finite Galois fields specified by finite lists of generators.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

def Presented (H : GroupQ) : Prop :=
  H.Normal ∧ ∃ A : Finset Ω, ∀ σ : Γ, σ ∈ H ↔ ∀ x ∈ A, σ x = x

variable {p r t : ℕ}

lemma presented_level {n : ℕ} (hn : 0 < n) : Presented (level n) := by
  classical
  obtain ⟨z,hz⟩ := primitive hn
  refine ⟨level_normal _,{z},fun σ => ?_⟩
  simp [level_eq hz hn,mem_fixes]

lemma index_two (t : ℕ) : (level (twoPower t)).index = 2^t := by
  rw [level_index (two_pos _),twoPower,Nat.totient_prime_pow_succ Nat.prime_two]
  simp

lemma index_tower (hp : p.Prime) (hr : t ≤ r) :
    (towerGroup p t r).index = towerDegree p t r := by
  rw [towerGroup,← width_mul,tower_width hp hr,index_two,towerDegree]

lemma presented_tower (hp : p.Prime) (hr : t ≤ r) :
    Presented (towerGroup p t r) := by
  classical
  obtain ⟨z,hz⟩ := primitive (two_pos r)
  refine ⟨⟨fun σ hσ τ => ?_⟩,{radicalRoot p t,z},fun σ => ?_⟩
  · obtain ⟨hx,hl⟩ := Subgroup.mem_inf.mp hσ
    refine Subgroup.mem_inf.mpr ⟨?_,(level_normal _).conj_mem _ hl _⟩
    have hg : σ ∈ level (twoPower t) :=
      level_anti (pow_dvd_pow 2 (Nat.succ_le_succ hr)) hl
    have he := mem_level.mp hg (τ.symm (radicalRoot p t) / radicalRoot p t)
      (by rw [div_pow,← map_pow,radical_spec,map_natCast,div_self (cast_ne hp.pos)])
    rw [map_div₀,mem_fixes.mp hx,div_left_inj' (radical_ne hp _)] at he
    change τ (σ (τ.symm _)) = _
    rw [he,AlgEquiv.apply_symm_apply]
  simp [towerGroup,level_eq hz (two_pos _),mem_fixes]

lemma tower_pos (p t r : ℕ) : 0 < towerDegree p t r := by
  unfold towerDegree radicalDegree twoPower
  split <;> positivity

end FrobDef
