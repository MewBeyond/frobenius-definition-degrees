import FrobDef.InverseBound
import FrobDef.RankDescent
import FrobDef.Elliptic

/-!
The data of a realization. Dimension zero is used only for empty products. Each
occurrence of a root is one Frobenius label.
-/

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped Classical

structure Geometry (F : BaseField) where
  Obj : Type
  dim : Obj → ℕ
  roots : Obj → Multiset Ω
  endAction : Obj → IntegralAction
  nsAction : Obj → IntegralAction

namespace Geometry

variable {F : BaseField} (G : Geometry F)

def fits (J : Family) (A : G.Obj) := F.Matches J (G.roots A)

def endDegree (A : G.Obj) := (G.endAction A).fieldDegree

def nsDegree (A : G.Obj) := (G.nsAction A).fieldDegree

def commonDegree (A : G.Obj) := (G.endDegree A).gcd (G.nsDegree A)

def RankData : Prop := ∀ A,
  TateRanks (G.endAction A) (endLabels (G.roots A)) 1 ∧
  TateRanks (G.nsAction A) (nsLabels F.q (G.roots A)) 2

structure StructureData : Prop where
  sound : ∀ A, Sound F.q (G.roots A)
  size : ∀ A, (G.roots A).card = 2 * G.dim A
  determinant : ∀ A, (G.roots A).prod = (F.q : Ω)^(G.dim A)
  invariants : ∀ A, F.Consistent (G.roots A)

def SimpleData : Prop := ∀ x, Weil F.q x →
  ∃ (A : G.Obj) (e : ℕ), IsLeast {t | 0 < t ∧ F.IndexOK x t} e ∧
    ∀ y : Ω, (G.roots A).count y = if y ∈ block ⊤ x then e else 0

def TraceAllowed (F : BaseField) (a : ℕ) : Prop :=
  a^2 ≤ 4*F.q ∧ (¬ F.p ∣ a ∨
    (Even F.f ∧ a^2 = 4*F.q) ∨
    (Even F.f ∧ F.p % 3 ≠ 1 ∧ a^2 = F.q) ∨
    (Odd F.f ∧ (F.p = 2 ∨ F.p = 3) ∧ a^2 = F.p*F.q) ∨
    ((Odd F.f ∨ F.p % 4 ≠ 1) ∧ a = 0))

def EllipticData : Prop := ∀ a : ℕ, TraceAllowed F a →
  ∃ (E : G.Obj) (x y : Ω), G.dim E = 1 ∧ G.roots E = {x,y} ∧ x+y = a

def ProductData : Prop := (∃ A : G.Obj, G.dim A = 0) ∧
  ∀ A B : G.Obj, ∃ C : G.Obj, G.roots C = G.roots A + G.roots B

def Restricted (A B : G.Obj) (m : ℕ) : Prop :=
  ∀ x : Ω, (G.roots B).count x = ((G.roots A).map (fun y => y^m)).count (x^m)

def RestrictionData : Prop := ∀ A : G.Obj, ∀ d m : ℕ, 0 < d → 0 < m → d ∣ m →
  ∃ B C Q : G.Obj, G.Restricted A B d ∧ G.Restricted A C m ∧
    G.dim B = d * G.dim A ∧ G.dim C = m * G.dim A ∧ G.roots C = G.roots B + G.roots Q

end Geometry

end FrobDef
