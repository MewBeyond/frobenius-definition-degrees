import FrobDef.Embeddings
import FrobDef.Eight
import FrobDef.GeometricLimit
import FrobDef.FixedQuotients
import FrobDef.PlaneCount
import FrobDef.TwoPricesExplicit

noncomputable section

open Finset Filter
open scoped Topology BigOperators

namespace FrobDef

set_option autoImplicit false
set_option maxHeartbeats 650000
/-!
# Frobenius definition degrees over finite fields and the cost of torsion ratios

Fix $q=p^f$ with $p$ prime and $f\ge1$. In each dimension $g\ge1$ over $\mathbb{F}_q$ we consider all abelian varieties, the ordinary family and the supersingular family separately. The degrees $d_{\mathrm{End}}$ and $d_{\mathrm{NS}}$ are the least extension degrees fixing every geometric endomorphism and every geometric Néron–Severi class, respectively. In dimension one $d_{\mathrm{NS}}=1$. For $M>1$ supported away from $p,2,3$ we minimize dimension subject to divisibility by $M$ of either specified degree or both. We solve this problem for every squarefree $M$ in all three families and for arbitrary such $M$ in the supersingular family only. A finite cyclotomic test determines the cost at each squarefree target prime. At prime $\ell=q^2+q+1$ the unrestricted minimizers correspond up to isogeny to a sign and a cyclic planar difference set with exponent sum $1$ modulo $\ell$. The class degree divides the endomorphism degree with quotient in $\{1,2,3,4,6\}$. For each fixed $q$ and $g$ we determine exactly which quotients occur in the unrestricted family. For either degree the logarithm of the maximum is asymptotic to $\sqrt{(1+\delta)g\log g}$ as $g\to\infty$. Here $\delta=0$ for odd $f$ or the ordinary family. Otherwise $\delta=17/24$ for $p=2$ and $\delta=2/3$ for odd $p$. For nonconstant polynomials with nonzero constant term we determine the exact rational inverse cost for every $M\ge1$ and the sharp asymptotic over every fixed number field. All results are unconditional. The geometric arguments use classical local theory, functoriality and theorems of Weil, Tate, Milne, Honda–Tate and Waterhouse. The polynomial limit uses the classical prime number theorem. The geometric limits and even-order densities use Landau’s prime ideal theorem.

The statements below separate the algebra from its interpretation.
The root sets and all multiplicities live in an algebraic closure of
the rationals. We take integral actions with faithful coordinates in
their rational spans. Size zero permits empty products.

* A Place records reduction, the decomposition group and an arithmetic
  Frobenius lift. A BaseField adds a prime, an exponent and a normalized
  rational-valued prime valuation. Its ordinary and supersingular predicates
  use the two extreme slopes and eventual scalar Frobenius, respectively.
* StructureData records the Weil spectrum, dimension, determinant,
  conjugacy multiplicities and divisibility by local index denominators.
  SimpleData takes the full Honda–Tate rule for a Weil number, with
  the least common denominator expressed by IndexOK.
* RankData is Tate's rank identity at each positive extension,
  together with the exterior square calculation for divisors.
  The endomorphism labels use all ordered pairs. The class labels use
  both orders of distinct occurrences, hence the invariant rank is doubled.
  The integral model uses the finite free groups in Milne's account.
* EllipticData is the nonnegative trace part of Waterhouse's list.
  ProductData and RestrictionData express ordinary product, restriction
  of scalars and quotient spectra. They specify no order of definition.
* For fixed finite Galois extensions the prime ideal input gives only the
  raw ideal count and the residue law outside finitely many primes.
  Splitting tests, densities and optimizations are separate proofs.
-/

open scoped Classical
open Real Primes Extremal
universe u

variable {F : BaseField} {G : Geometry F} {M l n g : ℕ}
    {J : Family} {d : G.Obj → ℕ} {A : G.Obj}

structure ClassicalGeometry (G : Geometry F) : Prop where
  spectra : G.StructureData
  ranks : G.RankData
  simple : G.SimpleData
  elliptic : G.EllipticData
  product : G.ProductData
  restriction : G.RestrictionData

/-- For examples where the field varies, the four fields used below
only need the rank, spectrum, elliptic and product data. -/
def FieldModels : Prop :=
  ∀ p f : ℕ, p.Prime → 0 < f →
    ∃ F : BaseField, F.p = p ∧ F.f = f ∧
      ∃ G : Geometry F, G.StructureData ∧ G.RankData ∧ G.EllipticData ∧ G.ProductData

abbrev PNT : Prop := Primes.Density Primes.allP 1

abbrev PrimeIdealTheorem (V : Primes.Places) : Prop := Primes.Landau V

/-- Theorem 1(a). Both minima have a common witness. -/
theorem rational_cost (hm : 0 < M) :
    IsLeast {d | ∃ f, ValidPoly f ∧ M ∣ torsion iq f ∧ f.natDegree = d} (minimumDegree M) ∧
    IsLeast {d | ∃ f, ValidPoly f ∧ torsion iq f = M ∧ f.natDegree = d} (minimumDegree M) := by
  refine ⟨rational_minimum hm,rational_attainment hm,?_⟩
  rintro d ⟨f,hf,he,hd⟩
  exact (rational_minimum hm).2 ⟨f,hf,dvd_of_eq he.symm,hd⟩

/-- Theorem 1(b). No uniformity in a varying ground field is requested. -/
theorem number_field {K : Type u} [Field K] [NumberField K] (ι : K →+* Ω) (P : PNT) :
    (∀ d, 0 < d → IsGreatest {n | polyValues ι d n} (optimum (polyValues ι) d)) ∧
    Tendsto (fun d : ℕ => log (optimum (polyValues ι) d:ℝ) / √((d:ℝ)*log d))
      atTop (𝓝 1) :=
  ⟨fun _ hd => polynomial_max ι hd,polynomial_limit ι P⟩

def InverseLaw (G : Geometry F) (J : Family) (M a : ℕ) : Prop :=
  IsLeast (G.Dimensions G.endDegree J M) a ∧
  IsLeast (G.Dimensions G.nsDegree J M) a ∧
  IsLeast (G.Dimensions G.commonDegree J M) a ∧
  ∀ g : ℕ, (∃ A, G.fits J A ∧ G.dim A = g ∧
    G.endDegree A = Geometry.factor F J * M ∧ G.nsDegree A = Geometry.factor F J * M) ↔ a ≤ g

/-- Theorem 2. The congruence price applies to LargeTarget in every
family and to PureTarget at all exponents in the pure family. -/
theorem inverse (C : ClassicalGeometry G) (h : F.Target J M) :
    InverseLaw G J M (F.dimensionCost J M) := by
  obtain ⟨s,r,b,e,a,D⟩ := C
  have hi := fun {d} => Geometry.inverse_minimum s b e D a r h (d := d)
  exact ⟨hi (Geometry.end_between s r),hi (Geometry.ns_between s r),
    hi (Geometry.common_between s r),Geometry.exact_pair s b e D a r h⟩

theorem six_box_inverse (C : ClassicalGeometry G) (J : Family) (hm : 1 < M)
    (hf : Squarefree M) (hl : ∀ l ∈ M.primeFactors, max F.p (max 5 (6^(2*F.q))) < l) :
    InverseLaw G J M (F.dimensionCost J M) :=
  inverse C (Or.inl ⟨hm,hf,fun l h => BaseField.initial_large (hl l h)⟩)

theorem supersingular_inverse (C : ClassicalGeometry G) (h : F.PureTarget M) :
    InverseLaw G .supersingular M (F.dimensionCost .supersingular M) :=
  inverse C (Or.inr ⟨rfl,h⟩)

theorem nonsquare_forces_two (C : ClassicalGeometry G) (h : F.PureTarget M)
    (ha : G.fits .supersingular A) (hf : Odd F.f) (hd : M ∣ G.endDegree A) :
    2*M ∣ G.endDegree A ∧ 2*M ∣ G.nsDegree A :=
  Geometry.forced_both C.spectra C.ranks h ha hf hd

/-- Finite-test version of Theorem 2, including the small primes. -/
theorem squarefree_inverse (C : ClassicalGeometry G) (J : Family) (h : F.PureTarget M)
    (hf : Squarefree M) : InverseLaw G J M (F.adjustedCost J M) := by
  obtain ⟨s,r,b,e,a,D⟩ := C
  have hi := fun {d} => Geometry.all_squarefree s b e D a r J h hf (d := d)
  exact ⟨hi (Geometry.end_between s r),hi (Geometry.ns_between s r),
    hi (Geometry.common_between s r),Geometry.exact_squarefree s b e D a r h hf J⟩

def LimitLaw (G : Geometry F) (J : Family) (d : G.Obj → ℕ) : Prop :=
  (∀ g, 0 < g → IsGreatest {n | G.values d J g n} (optimum (G.values d J) g)) ∧
  Asymptotic (G.values d J) (Geometry.delta F J)

/-- Theorem 3. The two maxima need not be taken on the same objects. -/
theorem fixed_field_limits (C : ClassicalGeometry G) (J : Family)
    {V : Primes.Places} (P : PrimeIdealTheorem V) :
    LimitLaw G J G.endDegree ∧ LimitLaw G J G.nsDegree := by
  obtain ⟨s,r,b,e,a,D⟩ := C
  exact ⟨Geometry.fixed_field s b e D a r (Geometry.end_between s r) J P,
    Geometry.fixed_field s b e D a r (Geometry.ns_between s r) J P⟩

theorem density {V : Primes.Places} (P : PrimeIdealTheorem V) {p : ℕ} (hp : p.Prime) :
    Tendsto (fun x => Primes.count (fun l => 2 ∣ residueOrder p l) x /
      Primes.count Primes.allP x) atTop (𝓝 (if p = 2 then 17/24 else 2/3)) :=
  Primes.Landau.even_natural P hp

def LonePair (G : Geometry F) (A : G.Obj) (x : Ω) :=
  mate F.q x ≠ x ∧ (G.roots A).filter (Marked F.q) = {x,mate F.q x}

/-- Theorem 4. The pair formula also applies if the ratio is one. -/
theorem comparison (s : G.StructureData) (r : G.RankData) (A : G.Obj) :
    G.nsDegree A ∣ G.endDegree A ∧ QuotientValue (G.endDegree A / G.nsDegree A) ∧
    (G.dim A = 1 → G.nsDegree A = 1) ∧
    (G.fits .ordinary A → G.endDegree A = G.nsDegree A) ∧
    (G.fits .supersingular A → 2 ≤ G.dim A → G.endDegree A = G.nsDegree A) ∧
    (G.endDegree A ≠ G.nsDegree A → ∃ x, LonePair G A x) ∧
    ∀ x, LonePair G A x → Exception (orderOf (angle F.q x)) ∧
      G.endDegree A = (G.nsDegree A).lcm (orderOf (angle F.q x)) := by
  obtain ⟨h,hq,hp⟩ := Geometry.all_definitions s r A
  refine ⟨h,hq,Geometry.dimension_one s r,Geometry.ordinary_equal s r,
    Geometry.supersingular_equal s r,?_,?_⟩
  · intro hn
    obtain ⟨x,_,h₁,h₂,_⟩ := hp.resolve_left hn
    exact ⟨x,h₁,h₂⟩
  rintro x ⟨h₁,h₂⟩
  have hv := from_labels h₁ h₂
  rw [r.ends,r.ns]
  exact ⟨hv.orders (s.sound A),hv.formula (s.sound A)⟩

/-- Fixed-field part of Theorem 4. The last two statements give examples,
without asserting minimal dimension. -/
theorem fixed_quotients (s : G.StructureData) (r : G.RankData)
    (e : G.EllipticData) (b : G.ProductData) (D : G.RestrictionData)
    (hg : 0 < g) :
    (G.HasQuotient g n ↔ F.QuotientTable g n) ∧
    (∀ t : ℕ, 0 < t → t ≤ g →
      ∃ B, G.dim B = g ∧ G.fits .ordinary B ∧ G.nsDegree B = t ∧ G.endDegree B = t) ∧
    (F.TracePeriod n → ∀ t : ℕ, 0 < t → t < g →
      ∃ A, G.dim A = g ∧ G.nsDegree A = t ∧ G.endDegree A = t.lcm n) :=
  ⟨Geometry.fixed_table s b r e D hg,
    fun _ ht ht' => Geometry.ordinary_periods s b r e D ht ht',
    fun h _ ht ht' => Geometry.mixed_periods s b r e D h ht ht'⟩

theorem all_quotients (B : FieldModels) (hn : QuotientValue n) (hg : 0 < g) :
    ∃ (F : BaseField) (G : Geometry F), G.StructureData ∧ G.RankData ∧ G.Example n g := by
  rcases hn with rfl|hn
  · obtain ⟨F,_,_,G,s,r,e,b⟩ := B 2 1 (by decide) (by decide)
    exact ⟨F,G,s,r,Geometry.example_one s b r e hg⟩
  obtain ⟨p,f,a,hp,hf,ht⟩ := Geometry.choices hn
  obtain ⟨F,h₁,h₂,G,s,r,e,b⟩ := B p f hp hf
  obtain ⟨ha,hu⟩ := ht F h₁ h₂
  exact ⟨F,G,s,r,Geometry.from_trace s b r e ha hu hg⟩

/-- Theorem 5. The spectra parameterize isogeny classes. -/
theorem prime_boundary [NeZero l] (s : G.StructureData) (hs : G.SimpleData)
    (r : G.RankData) (he : l = F.q^2+F.q+1) (hp : l.Prime)
    {ζ : Ω} (hz : IsPrimitiveRoot ζ l) :
    Function.Bijective (Singer.parameterMap s hs r he hp hz) ∧
    Nat.card (Singer.SmallSpectra G l) = 2 * Nat.card (Singer.Normalized F.q l) ∧
    2 ≤ Nat.card (Singer.SmallSpectra G l) :=
  ⟨Singer.parametrization s hs r he hp hz,Singer.exact_count s hs r he hp,
    Singer.positive_count s hs r he hp⟩

end FrobDef
