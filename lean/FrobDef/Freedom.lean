import FrobDef.Level

/-!
Independent cyclotomic motion away from one conductor.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

def Full (G : GroupQ) (n : ℕ) := G ⊔ level n = ⊤

variable {G : GroupQ} {m n : ℕ}

lemma full_top (n : ℕ) : Full ⊤ n := top_sup_eq _

lemma Full.of_dvd (h : Full G n) (d : m ∣ n) : Full G m :=
  top_unique (le_trans h.ge (sup_le_sup_left (level_anti d) _))

lemma Full.price (h : Full G n) (hn : 0 < n) :
    (level n).relIndex G = n.totient := by
  rw [← Subgroup.relIndex_sup_right,show G ⊔ level n = ⊤ from h,
    Subgroup.relIndex_top_right,level_index hn]

lemma level_product (G : GroupQ) (n : ℕ) (hn : 0 < n) :
    (level n).relIndex G * (G ⊔ level n).index = n.totient := by
  rw [← Subgroup.relIndex_sup_right,
    Subgroup.relIndex_mul_index le_sup_right,level_index hn]

lemma joint_independent (h : m.Coprime n) (hm : 0 < m) (hn : 0 < n) :
    level m ⊔ level n = ⊤ := by
  have hp := Nat.totient_pos.mpr hm
  have hg : (level n).relIndex (level m) = n.totient := by
    apply Nat.eq_of_mul_eq_mul_right hp
    rw [← level_index hm,← Subgroup.inf_relIndex_left,Subgroup.relIndex_mul_index inf_le_left,
      ← level_mul h,level_index (Nat.mul_pos hm hn),Nat.totient_mul h,mul_comm,level_index hm]
  apply Subgroup.index_eq_one.mp
  have he := level_product (level m) n hn
  rw [hg] at he
  exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hn) (he.trans (mul_one _).symm)

lemma conductor (hG : G.index ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ ∀ n, 0 < n → m.Coprime n → Full G n := by
  classical
  let B (t : ℕ) := G ⊔ level t
  have bd (t) : (B t).index ≤ G.index :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hG) (Subgroup.index_dvd_of_le le_sup_left)
  let P (d : ℕ) := ∃ t, 0 < t ∧ (B t).index = d
  obtain ⟨m,hm,hmax⟩ := Nat.findGreatest_spec (P := P) (bd 1) ⟨1,by decide,rfl⟩
  refine ⟨m,hm,fun n hn hc => ?_⟩
  have le : B (m*n) ≤ B m :=
    sup_le_sup_left (level_anti (dvd_mul_right m n)) G
  have hmn : (B (m*n)).index ≤ (B m).index := by
    rw [hmax]
    exact Nat.le_findGreatest (bd _) ⟨m*n,Nat.mul_pos hm hn,rfl⟩
  have hh : (B (m*n)).index ≠ 0 := by
    intro he
    have hd : (B (m*n)).index ∣ G.index := Subgroup.index_dvd_of_le le_sup_left
    rw [he,zero_dvd_iff] at hd
    exact hG hd
  have heq := le_antisymm hmn (Nat.le_of_dvd (Nat.pos_of_ne_zero hh)
    (Subgroup.index_dvd_of_le le))
  have hp : (B m).index ≠ 0 := heq ▸ hh
  have key : B m ≤ B (m*n) := by
    apply Subgroup.relIndex_eq_one.mp
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hp)
      ((Subgroup.relIndex_mul_index le).trans (heq.trans (one_mul _).symm))
  apply top_unique
  rw [← joint_independent hc hm hn]
  exact sup_le (le_trans (le_trans le_sup_right key)
    (sup_le_sup_left (level_anti (dvd_mul_left n m)) _)) le_sup_right

end FrobDef
