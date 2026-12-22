import FrobDef.Extraction

/-!
Sum the separate prime-power contributions. A charge coming from a noncyclotomic
endpoint, a full cyclotomic charge and a pair of half-charges obey the same inequality.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {G : GroupQ} {R p k : ℕ} {x y : Ω} {S : Finset Ω}

lemma enriched_one (G : GroupQ) (x : Ω) : enriched G 1 x := by
  intro σ _
  apply mem_level.mpr
  intro z h
  rw [pow_one] at h
  rw [h,map_one]

lemma admissible_flat (h : column p k) (hd : k ∣ width (slice G R) x) :
    Admissible G R p x k :=
  ⟨1,k,col_one _,h,one_dvd _,enriched_one _ _,hd,by rw [Nat.totient_one,one_mul]⟩

lemma Admissible.move (h : Admissible G R p x k) (hy : y ∈ block G x) :
    Admissible G R p y k := by
  obtain ⟨b,c,hb,hc,hd,he,hi,hz⟩ := h
  exact ⟨b,c,hb,hc,hd,enrich_move hy he,by rw [suborbit_eq hy]; exact hi,hz⟩

lemma admissible_le (h : Admissible G R p x k) (hp : p.Prime) (hf : Full G R) (hr : 0 < R) :
    k ≤ width G x := by
  have hh : Primes {p} := by simp [Primes,hp]
  simpa using simultaneous (z := fun _ => k) (x := x) hh hr hf (by simpa)

lemma admissible_earn (h : earn G R p k x) (hp : p.Prime) (hd : p ∣ R) :
    Admissible G R p x (p^(k+1)).totient := by
  rw [Nat.totient_prime_pow_succ hp]
  rcases h with ⟨he,hi⟩ | hi
  · exact ⟨p,p^k,col_self _,col_pow _ _,hd,he,hi,by rw [Nat.totient_prime hp,mul_comm]⟩
  exact ⟨1,p^(k+1),col_one _,col_pow _ _,one_dvd _,enriched_one _ _,hi,by
    rw [Nat.totient_one,one_mul,pow_succ]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)⟩

lemma cost_large (hp : p.Prime) (h : 2 < p^(k+1)) : 2 ≤ (p^(k+1)).totient := by
  rw [Nat.totient_prime_pow_succ hp]
  rcases k with _|k
  · change 2 < p^1 at h
    rw [pow_one] at h
    rw [pow_zero,one_mul]; omega
  exact le_trans (le_trans hp.two_le (Nat.le_self_pow (Nat.succ_ne_zero _) p))
    (Nat.le_mul_of_pos_right _ (by have := hp.two_le; omega))

lemma cost_funds (h : Admissible G R p x k) (hp : p.Prime) (hf : Full G R)
    (hr : 0 < R) (hk : 2 ≤ k) : Funds G R 1 (width G) p x k :=
  ⟨admissible_le h hp hf hr,k,by simpa,by simp,h⟩

lemma cost_row (hp : p.Prime) (hr : 0 < R) (hf : Full G R) (hd : p ∣ R)
    (hc : 2 < p^(k+1)) (hx : x ∈ S) (h : earn G R p k x) :
    Row G R 1 (width G) p (reps G S) (p^(k+1)).totient :=
  alone (rep_mem hx G) (cost_funds
    ((admissible_earn h hp hd).move (point_in _ _)) hp hf hr (cost_large hp hc))

lemma cost_halves (hr : 0 < R) (hf : Full G R) (hx : x ∈ S) (hy : y ∈ S)
    (h : splitCase G R p k x y) :
    Row G R 1 (width G) p (reps G S) (p^(k+1)).totient := by
  obtain ⟨rfl,hk,hxy,ha,hb⟩ := h
  have he : point (block G x) ≠ point (block G y) := by
    intro he
    apply hxy
    exact (block_eq (point_in _ _)).symm.trans
      ((congrArg (block G) he).trans (block_eq (point_in _ _)))
  have ho : 2 ≤ 2^(k-1) := Nat.le_self_pow (by omega) _
  have hz : (2^(k+1)).totient = 2^(k-1) + 2^(k-1) := by
    rw [Nat.totient_prime_pow_succ Nat.prime_two,← two_mul,← pow_succ',
      Nat.sub_add_cancel (by omega : 1 ≤ k)]
    simp
  rw [hz]
  exact together (rep_mem hx G) (rep_mem hy G) he
    (cost_funds ((admissible_flat (col_pow _ _) ha).move (point_in _ _))
      Nat.prime_two hf hr ho)
    (cost_funds ((admissible_flat (col_pow _ _) hb).move (point_in _ _))
      Nat.prime_two hf hr ho)

theorem simultaneous_cost {F : Finset ℕ} {a : ℕ → ℕ}
    (s : Primes F) (h : Full G (frame F a)) (st : Stable G S) (hc : Clean S)
    (hp : ∀ p ∈ F, 2 < p^(a p + 1)) (hd : ∀ p ∈ F, p^(a p+1) ∣ period S) :
    ∑ p ∈ F, (p^(a p+1)).totient ≤ S.card := by
  have hr := radical_pos s
  have hf := h.of_dvd (radical_frame _ _)
  rw [← split_card st]
  apply allocation s hr hf (r := 1) le_rfl (fun _ _ => le_rfl)
  intro p h'
  obtain ⟨u,hu,v,hv,ζ,t,w⟩ := extract s h hc h' (hd p h')
  rcases w.place with hu'|hv'|e
  · exact cost_row w.hp hr hf (radical_dvd h') (hp p h') hu hu'
  · exact cost_row w.hp hr hf (radical_dvd h') (hp p h') hv hv'
  · exact cost_halves hr hf hu hv e

end FrobDef
