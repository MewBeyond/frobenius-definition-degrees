import FrobDef.GeometricPrices

/-!
The two-price optimization for each family and each degree. The density comes from the
parity of the order of the characteristic.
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

open Real Extremal Primes
variable {d : G.Obj → ℕ}

def values (G : Geometry F) (d : G.Obj → ℕ) (J : Family) (g n : ℕ) :=
  ∃ A, G.fits J A ∧ G.dim A = g ∧ d A = n

def delta (F : BaseField) (J : Family) : ℝ :=
  if Even F.f ∧ J ≠ .ordinary then evenConstant F.p else 0

lemma delta_nn (F : BaseField) (J : Family) : 0 ≤ delta F J := by
  unfold delta evenConstant
  split_ifs <;> norm_num

lemma discount_density {V : Places} (P : Landau V) (F : BaseField) (J : Family) :
    Density (F.Discount J) (delta F J) := by
  unfold delta
  split
  · rename_i h
    simpa only [show F.Discount J = fun l => 2 ∣ residueOrder F.p l by
      funext l; simp [BaseField.Discount,h.1,h.2]] using P.even_order F.hp
  rename_i h
  rw [show F.Discount J = noHalf by
    funext l
    apply propext
    unfold noHalf BaseField.Discount
    exact iff_false_intro (fun e => h ⟨e.1,e.2.1⟩)]
  exact zero_density

lemma geometric_costs (s : G.StructureData) (hs : G.SimpleData) (e : G.EllipticData)
    (D : G.RestrictionData) (b : G.ProductData) (r : G.RankData)
    (hd : G.Between d) (J : Family) :
    Constraints (G.values d J) (cutoff F) 2 (F.Discount J) := by
  refine ⟨le_trans (by decide : 2 ≤ 5) (safe_cutoff F),?_,?_,?_,?_⟩
  · rintro _ _ _ ⟨A,_,_,rfl⟩
    apply Nat.pos_of_dvd_of_pos (hd A).2
    rw [r.ends,end_period]
    exact period_pos _
  · rintro _ _ _ ⟨A,_,rfl,rfl⟩
    exact broad_cost s r (hd A).2
  · rintro _ _ _ ⟨A,hA,rfl,rfl⟩
    exact above_cost s r hA (hd A).2
  intro _ S _ h he
  obtain ⟨A,hA,hg,hm⟩ := above_powers s hs e D b r h he
  exact ⟨_,⟨A,hA,hg,rfl⟩,hm.trans (hd A).1⟩

theorem fixed_field (s : G.StructureData) (hs : G.SimpleData) (e : G.EllipticData)
    (D : G.RestrictionData) (b : G.ProductData) (r : G.RankData)
    (hd : G.Between d) (J : Family) {V : Places} (P : Landau V) :
    (∀ g : ℕ, 0 < g → IsGreatest {n | G.values d J g n} (optimum (G.values d J) g)) ∧
    Asymptotic (G.values d J) (delta F J) := by
  have h := geometric_costs s hs e D b r hd J
  exact ⟨fun _ => h.maximal,h.sharp (tagged _ P.pnt (discount_density P F J) (delta_nn F J))⟩

end Geometry

end FrobDef
