import FrobDef.Place

/-!
Prime-to-residue-characteristic roots of unity have distinct reductions. The local
degree is the order of the residue characteristic modulo the root order.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Place

variable {p m : ℕ} {ζ x y : Ω} (P : Place p)

lemma unique_lift (hm : 0 < m) (hp : ¬p ∣ m) (hy : IsIntegral ℤ y) (h0 : P.red y ≠ 0)
    (e : x^m = y^m) (h : P.red x = P.red y) : x = y := by
  have hn : y ≠ 0 := by
    intro he
    apply h0
    rw [he]
    simpa using P.red_nat 0
  have hr : (x/y)^m = 1 := by rw [div_pow,e,div_self (pow_ne_zero _ hn)]
  have hi : IsIntegral ℤ (x/y) := IsIntegral.of_pow hm (by rw [hr]; exact isIntegral_one)
  apply (div_eq_one_iff_eq hn).mp
  apply P.away hm hp hr
  apply mul_right_cancel₀ h0
  rw [← P.red_mul hi hy,div_mul_cancel₀ _ hn,h,one_mul]

lemma on_roots (hm : 0 < m) (hp : ¬ p ∣ m) (hz : ζ^m = 1)
    {σ : Γ} {r : ℕ} (hr : P.red (σ ζ) = P.red ζ ^ r) :
    σ ζ = ζ^r := by
  have hi : IsIntegral ℤ ζ := IsIntegral.of_pow hm (by rw [hz]; exact isIntegral_one)
  have he : (ζ^r)^m = 1 := by rw [← pow_mul,mul_comm,pow_mul,hz,one_pow]
  have hn : P.red (ζ^r) ≠ 0 := by
    intro h
    have hg := P.red_pow (hi.pow r) m
    rw [he,P.red_one,h,zero_pow hm.ne'] at hg
    exact one_ne_zero hg
  exact P.unique_lift hm hp (hi.pow r) hn (by rw [← map_pow,hz,map_one,he])
    (by rw [P.red_pow hi,hr])

lemma frob_root (hm : 0 < m) (hp : ¬p ∣ m) (hz : ζ^m = 1) :
    P.frob ζ = ζ^p :=
  P.on_roots hm hp hz (P.lifting ζ (IsIntegral.of_pow hm (by rw [hz]; exact isIntegral_one)))

lemma local_motion (hm : 0 < m) (hp : ¬p ∣ m) (hz : ζ^m = 1) :
    x ∈ block P.D ζ ↔ ∃ i : ℕ, ζ^(p^i) = x := by
  constructor
  · intro h
    obtain ⟨σ,hs,rfl⟩ := mem_block.mp h
    obtain ⟨i,e⟩ := P.conjugate σ hs ζ
      (IsIntegral.of_pow hm (by rw [hz]; exact isIntegral_one))
    exact ⟨i,(P.on_roots hm hp hz e).symm⟩
  rintro ⟨i,rfl⟩
  refine mem_block.mpr ⟨P.frob^i,P.D.pow_mem P.belongs _,?_⟩
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',AlgEquiv.mul_apply,ih,map_pow,P.frob_root hm hp hz,← pow_mul,pow_succ']

end Place

variable {p m i j : ℕ} {ζ : Ω}

def residueOrder (p m : ℕ) := orderOf (p : ZMod m)

lemma order_positive (h : p.Coprime m) : 0 < residueOrder p m := by
  exact orderOf_pos_iff.mpr ((ZMod.isUnit_iff_coprime p m).mpr h).isOfFinOrder

lemma root_congruence (hz : IsPrimitiveRoot ζ m) (hm : 0 < m) :
    ζ^i = ζ^j ↔ (i : ZMod m) = j := by
  have he : IsOfFinOrder ζ := orderOf_pos_iff.mp (by rwa [← hz.eq_orderOf])
  rw [he.pow_eq_pow_iff_modEq,← hz.eq_orderOf,ZMod.natCast_eq_natCast_iff]

lemma local_degree (P : Place p) (hp : p.Prime) (hc : p.Coprime m)
    (hm : 0 < m) (hz : IsPrimitiveRoot ζ m) :
    width P.D ζ = residueOrder p m := by
  classical
  let f (i : ℕ) := ζ^(p^i)
  have hf (a b) : f a = f b ↔ (p : ZMod m)^a = (p : ZMod m)^b := by
    unfold f
    rw [root_congruence hz hm,Nat.cast_pow,Nat.cast_pow]
  have hh : block P.D ζ = (range (residueOrder p m)).image f := by
    ext x
    rw [P.local_motion hm (hp.coprime_iff_not_dvd.mp hc) hz.pow_eq_one,mem_image]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,mem_range.mpr (Nat.mod_lt i (order_positive hc)),
        (hf _ _).mpr (pow_mod_orderOf (p : ZMod m) _)⟩
    rintro ⟨i,_,rfl⟩
    exact ⟨i,rfl⟩
  rw [← card_block,hh,card_image_of_injOn,card_range]
  intro i hi j hj e
  exact pow_injOn_Iio_orderOf (x := (p : ZMod m)) (mem_range.mp hi) (mem_range.mp hj)
    ((hf _ _).mp e)

end FrobDef
