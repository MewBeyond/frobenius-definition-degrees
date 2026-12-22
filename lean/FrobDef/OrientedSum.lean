import FrobDef.SignAlignment

/-!
After choosing a compatible sign, the union with the incoming orbit introduces no
extraneous period.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical
variable {l q m n : ℕ} {x y z : Ω} {A B C : Multiset Ω} {F : BaseField} {J : Family}

lemma Oriented.move (ha : Sound q A) (h : Oriented A n x) (hy : y ∈ block ⊤ x) :
    Oriented A n y := by
  obtain ⟨σ,_,rfl⟩ := mem_block.mp hy
  intro z hz ht
  have hv := ha.closed hz (mem_block.mpr ⟨σ.symm,trivial,rfl⟩)
  have he := move_order σ.symm ht
  rw [AlgEquiv.symm_apply_apply] at he
  rw [← map_pow,h _ hv he,map_pow,AlgEquiv.apply_symm_apply]

lemma combine_orders (ha : Sound q A) (hb : Clean B.toFinset)
    (hd : dEnd A ∣ n) (he : dEnd B ∣ n) (ht : ∀ x ∈ B, Oriented A n x) :
    dEnd (B + A) ∣ n := by
  apply end_dvd.mpr
  intro x hx y hy
  rcases Multiset.mem_add.mp hx with hx|hx <;> rcases Multiset.mem_add.mp hy with hy|hy
  · exact end_dvd.mp he _ hx _ hy
  · exact (power_eq_of_order (ha.nz hy)).mpr (ht x hx y hy)
  · exact (power_eq_of_order (hb y (Multiset.mem_toFinset.mpr hy))).mpr
      fun h => (ht y hy x hx (inv_order h)).symm
  exact end_dvd.mp hd _ hx _ hy

lemma oriented_block (ha : Sound F.q A) (hd : dEnd A ∣ m)
    (hp : l.Prime) (h5 : 5 ≤ l) (hn : F.p ≠ l)
    (ht : F.Test J l x) (h : Oriented A (m*l) x) :
    dEnd ((block ⊤ x).val + A) ∣ m*l := by
  have hn' : ¬ l ∣ F.q := by
    intro he
    exact hn ((Nat.dvd_prime F.hp).mp (hp.dvd_of_dvd_pow (show l ∣ F.p^F.f from he))
      |>.resolve_left hp.ne_one).symm
  exact combine_orders ha (by simpa using clean_block ⊤ ht.1.nz)
    (hd.trans (dvd_mul_right _ _))
    ((internal_period hp h5 hn' ht.1 ht.2.1.ge).trans (dvd_mul_left _ _))
    (fun _ hy => h.move ha hy)

lemma over_existing (hd : dEnd A ∣ m) (hl : 0 < l)
    (h : ∀ x ∈ B, ∃ y ∈ A, x^l = y^l) : dEnd (B + A) ∣ m*l := by
  have hv (x) (hx : x ∈ B + A) : ∃ y ∈ A, x^l = y^l :=
    (Multiset.mem_add.mp hx).elim (h x) (fun hy => ⟨x,hy,rfl⟩)
  apply end_dvd.mpr
  intro x hx y hy
  obtain ⟨u,hu,he⟩ := hv x hx
  obtain ⟨v,hv',hf⟩ := hv y hy
  have hh : (x/y)^l = (u/v)^l := by rw [div_pow,div_pow,he,hf]
  apply finite_dvd.mpr
  intro ht
  have ht' := IsOfFinOrder.of_pow (n := l) (a := u/v) (hh ▸ ht.pow) hl.ne'
  have hi := finite_dvd.mp (end_dvd.mp hd u hu v hv') ht'
  rw [mul_comm,pow_mul,hh,pow_right_comm,hi,one_pow]

end FrobDef
