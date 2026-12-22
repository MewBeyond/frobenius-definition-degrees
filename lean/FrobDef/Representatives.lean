import FrobDef.Subfield

/-!
Transversals for finite Galois-stable supports.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

def Stable (G : GroupQ) (S : Finset Ω) := ∀ x ∈ S, block G x ⊆ S

variable {G : GroupQ} {S : Finset Ω} {u v : Ω}

open scoped Classical in
def point (B : Finset Ω) : Ω := if h : B.Nonempty then h.choose else 0

lemma point_in (G : GroupQ) (x : Ω) : point (block G x) ∈ block G x := by
  have h : (block G x).Nonempty := ⟨x,mem_self _ _⟩
  rw [point,dif_pos h]
  exact h.choose_spec

open scoped Classical in
def reps (G : GroupQ) (S : Finset Ω) : Finset Ω := S.image (fun x => point (block G x))

open scoped Classical

lemma rep_mem (hu : u ∈ S) (G : GroupQ) : point (block G u) ∈ reps G S :=
  mem_image_of_mem _ hu

lemma rep_source (h : u ∈ reps G S) : ∃ v ∈ S, point (block G v) = u :=
  mem_image.mp h

lemma rep_sub (h : Stable G S) : reps G S ⊆ S := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := rep_source hx
  exact h y hy (point_in G y)

lemma rep_id (hu : u ∈ reps G S) : point (block G u) = u := by
  obtain ⟨x,_,rfl⟩ := rep_source hu
  rw [block_eq (point_in _ _)]

lemma rep_disjoint (G : GroupQ) (S : Finset Ω) :
    (reps G S : Set Ω).PairwiseDisjoint (block G) := by
  intro u hu v hv h
  rw [Function.onFun,Finset.disjoint_left]
  intro x hx hy
  apply h
  have he := (block_eq hx).symm.trans (block_eq hy)
  exact (rep_id hu).symm.trans ((congrArg point he).trans (rep_id hv))

open scoped Classical in
lemma rep_cover (h : Stable G S) : (reps G S).biUnion (block G) = S := by
  ext x
  rw [mem_biUnion]
  constructor
  · rintro ⟨y,hy,hx⟩
    exact h y (rep_sub h hy) hx
  · exact fun hx => ⟨_,rep_mem hx G,block_reverse (point_in _ _)⟩

lemma split_sum (h : Stable G S) {m : Ω → ℕ}
    (hm : ∀ x ∈ S, ∀ y ∈ block G x, m y = m x) :
    ∑ x ∈ reps G S, width G x * m x = ∑ x ∈ S, m x := by
  classical
  conv_rhs => rw [← rep_cover h,sum_biUnion (rep_disjoint _ _)]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_congr rfl (fun y hy => hm x (rep_sub h hx) y hy),sum_const,
    smul_eq_mul,card_block]

lemma split_card (h : Stable G S) : ∑ x ∈ reps G S, width G x = S.card := by
  simpa using split_sum h (m := fun _ => 1) (fun _ _ _ _ => rfl)

end FrobDef
