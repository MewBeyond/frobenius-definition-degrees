import FrobDef.PlaneParameters

/-!
Spectra are the isogeny-class parameters. A single translate is chosen by setting the
sum of the exponents to one.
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

def SmallSpectra (G : Geometry F) (l : ℕ) :=
  {V : Multiset Ω // ∃ A, G.dim A = (l-1)/2 ∧ l ∣ G.endDegree A ∧ G.roots A = V}

variable {G : Geometry F}

lemma label_exists (s : G.StructureData) (hs : G.SimpleData) (r : G.RankData)
    (he : l = F.q^2+F.q+1) (hp : l.Prime) (hz : IsPrimitiveRoot ζ l)
    (c : Parameter F.q l) :
    ∃ A, G.dim A = (l-1)/2 ∧ l ∣ G.endDegree A ∧ G.roots A = labels ζ c := by
  letI : Fact l.Prime := ⟨hp⟩
  obtain ⟨A,hd,hm,hv,_⟩ := (minimizers s hs r he hp hz).mpr (point_off ζ c)
  have hi := dvd_of_eq hv.symm
  exact ⟨A,hd,hi,((characterization s r he hp hz hd.le hi).2.2.2 _ hm).1⟩

def parameterMap (s : G.StructureData) (hs : G.SimpleData) (r : G.RankData)
    (he : l = F.q^2+F.q+1) (hp : l.Prime) (hz : IsPrimitiveRoot ζ l)
    (c : Parameter F.q l) : SmallSpectra G l := ⟨_,label_exists s hs r he hp hz c⟩

theorem parametrization (s : G.StructureData) (hs : G.SimpleData) (r : G.RankData)
    (he : l = F.q^2+F.q+1) (hp : l.Prime) (hz : IsPrimitiveRoot ζ l) :
    Function.Bijective (parameterMap s hs r he hp hz) := by
  letI : Fact l.Prime := ⟨hp⟩
  refine ⟨?_,?_⟩
  · intro c d h
    exact parameter_injective he hz (congrArg Subtype.val h)
  rintro ⟨V,A,hg,hd,rfl⟩
  have h5 : 5 ≤ l := by nlinarith [F.q_two]
  obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp
    (show 0 < (G.roots A).card by rw [s.size,hg]; omega)
  obtain ⟨hb,ho⟩ := (characterization s r he hp hz hg.le hd).2.2.2 x hx
  obtain ⟨c,hc⟩ := normal_form hz ho
  refine ⟨c,Subtype.ext ?_⟩
  change (block ⊤ (pointOf ζ c)).val = G.roots A
  rw [block_eq hc,hb]

theorem exact_count (s : G.StructureData) (hs : G.SimpleData) (r : G.RankData)
    (he : l = F.q^2+F.q+1) (hp : l.Prime) :
    Nat.card (SmallSpectra G l) = 2 * Nat.card (Normalized F.q l) := by
  obtain ⟨ζ,hz⟩ := primitive hp.pos
  have eq := Equiv.ofBijective _ (parametrization s hs r he hp hz)
  rw [← Nat.card_congr eq,Parameter,Nat.card_prod,Nat.card_eq_fintype_card (α := Bool)]
  simp

theorem positive_count (s : G.StructureData) (hs : G.SimpleData) (r : G.RankData)
    (he : l = F.q^2+F.q+1) (hp : l.Prime) : 2 ≤ Nat.card (SmallSpectra G l) := by
  letI : Fact l.Prime := ⟨hp⟩
  obtain ⟨ζ,hz⟩ := primitive hp.pos
  obtain ⟨x,hx⟩ := (boundary_test he hp).1
  obtain ⟨c,_⟩ := normal_form hz ((parameter_test he hp hz).mp hx)
  have hi : 0 < Nat.card (Normalized F.q l) :=
    Nat.card_pos_iff.mpr ⟨⟨c.2⟩,by unfold Normalized; infer_instance⟩
  rw [exact_count s hs r he hp]
  omega

end Singer

end FrobDef
