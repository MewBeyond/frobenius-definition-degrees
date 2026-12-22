import FrobDef.Roots

/-!
Small Galois-stable pieces. The field condition bounds every cross-ratio. The additional
odd condition excludes a factor of two.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical

structure Piece (M a r : ℕ) (S : Finset Ω) : Prop where
  stable : Stable ⊤ S
  clean : Clean S
  live : S.Nonempty
  size : S.card ≤ a
  inside : ∀ x ∈ S, Fixed M x
  odd : ¬ 2 ∣ M → ∀ x ∈ S, x^M = 1
  order : r ∣ period S

variable {M n a r : ℕ} {x y ζ : Ω} {S : Finset Ω}

lemma stable_block (G : GroupQ) (x : Ω) : Stable G (block G x) :=
  fun _ h => by rw [block_eq h]

lemma clean_block (G : GroupQ) (hx : x ≠ 0) : Clean (block G x) := by
  intro y hy
  obtain ⟨σ,_,rfl⟩ := mem_block.mp hy
  exact (map_ne_zero_iff σ σ.injective).mpr hx

lemma Stable.union {G : GroupQ} {A B : Finset Ω} (ha : Stable G A) (hb : Stable G B) :
    Stable G (A ∪ B) := by
  intro y hy
  exact (mem_union.mp hy).elim
    (fun h => (ha y h).trans subset_union_left) (fun h => (hb y h).trans subset_union_right)

lemma Clean.union {A B : Finset Ω} (ha : Clean A) (hb : Clean B) : Clean (A ∪ B) :=
  fun y hy => (mem_union.mp hy).elim (ha y) (hb y)

lemma block_size (x : Ω) : (block ⊤ x).card = degree x := by rw [card_block,width_top]

lemma piece_single (hx : x ≠ 0) (ha : degree x ≤ a)
    (hf : Fixed M x) (ho : ¬2 ∣ M → x^M = 1)
    (hy : y ∈ block ⊤ x) (hr : 0 < r) (ht : IsPrimitiveRoot (x/y) r) :
    Piece M a r (block ⊤ x) where
  stable := stable_block _ _
  clean := clean_block _ hx
  live := ⟨x,mem_self _ _⟩
  size := by rw [block_size]; exact ha
  inside := fun _ h => hf.transport h
  odd h z hz := by
    obtain ⟨σ,_,rfl⟩ := mem_block.mp hz
    rw [← map_pow,ho h,map_one]
  order := (dvd_of_eq (finite_primitive hr ht).symm).trans (ratio_dvd (mem_self _ _) hy)

lemma odd_piece (hn : 2 < n) (hc : Nat.Coprime 2 n) (hd : n ∣ M) :
    ∃ S, Piece M n.totient n S := by
  obtain ⟨ζ,hz⟩ := primitive (by omega : 0 < n)
  obtain ⟨σ,_,hσ⟩ := move_generator (by omega) hz (full_top n) hc
  have hz0 := hz.ne_zero (by omega)
  have h1 : ζ / ζ^2 = ζ⁻¹ := by rw [sq,← div_div,div_self hz0,one_div]
  refine ⟨_,piece_single hz0 (width_of_primitive hz (by omega)).le
    ((fixed_root hz.pow_eq_one).raise hd) (fun _ => pow_supplies hd hz.pow_eq_one)
    (mem_block.mpr ⟨σ,trivial,hσ⟩) (by omega) ?_⟩
  rw [h1]
  exact hz.inv

lemma sign_piece (hn : 2 < n) (he : 2 ∣ M) (hd : n ∣ M)
    (hr : 0 < r) (e : ∀ ζ : Ω, IsPrimitiveRoot ζ n → IsPrimitiveRoot (-ζ) r) :
    ∃ S, Piece M n.totient r S := by
  obtain ⟨ζ,hz⟩ := primitive (by omega : 0 < n)
  obtain ⟨σ,hσ⟩ := inverse_conj (by omega) hz
  have hx : 1-ζ ≠ 0 := sub_ne_zero.mpr (hz.ne_one (by omega)).symm
  have hy : 1-ζ⁻¹ ≠ 0 := sub_ne_zero.mpr (hz.inv.ne_one (by omega)).symm
  have hf : Fixed n (1-ζ) := by
    intro τ h
    rw [mem_fixes,map_sub,map_one,mem_level.mp h _ hz.pow_eq_one]
  have hx' : (1-ζ⁻¹) ∈ block ⊤ (1-ζ) :=
    mem_block.mpr ⟨σ,trivial,by rw [map_sub,map_one,hσ]⟩
  refine ⟨_,piece_single hx (hf.degree_bound (by omega)) (hf.raise hd)
    (fun h => False.elim (h he)) hx' hr ?_⟩
  have h0 := hz.ne_zero (by omega)
  rw [show (1-ζ)/(1-ζ⁻¹) = -ζ from (div_eq_iff hy).mpr (by field_simp; ring)]
  exact e _ hz

end FrobDef
