# Frobenius definition degrees over finite fields and the cost of torsion ratios · Lean 4

[Main statements](Conventions.lean) · [Paper](../paper/main.pdf) · [Proof inventory](Check.lean) · [Verification transcript](verify.log)

## Scope

Fix $`q=p^f`$ with $`p`$ prime and $`f\ge1`$. In each dimension $`g\ge1`$ over $`\mathbb{F}_q`$ we consider all abelian varieties, the ordinary family and the supersingular family separately. The degrees $`d_{\mathrm{End}}`$ and $`d_{\mathrm{NS}}`$ are the least extension degrees fixing every geometric endomorphism and every geometric Néron–Severi class, respectively. In dimension one $`d_{\mathrm{NS}}=1`$. For $`M>1`$ supported away from $`p,2,3`$ we minimize dimension subject to divisibility by $`M`$ of either specified degree or both. We solve this problem for every squarefree $`M`$ in all three families and for arbitrary such $`M`$ in the supersingular family only. A finite cyclotomic test determines the cost at each squarefree target prime. At prime $`\ell=q^2+q+1`$ the unrestricted minimizers correspond up to isogeny to a sign and a cyclic planar difference set with exponent sum $`1`$ modulo $`\ell`$. The class degree divides the endomorphism degree with quotient in $`\{1,2,3,4,6\}`$. For each fixed $`q`$ and $`g`$ we determine exactly which quotients occur in the unrestricted family. For either degree the logarithm of the maximum is asymptotic to $`\sqrt{(1+\delta)g\log g}`$ as $`g\to\infty`$. Here $`\delta=0`$ for odd $`f`$ or the ordinary family. Otherwise $`\delta=17/24`$ for $`p=2`$ and $`\delta=2/3`$ for odd $`p`$. For nonconstant polynomials with nonzero constant term we determine the exact rational inverse cost for every $`M\ge1`$ and the sharp asymptotic over every fixed number field. All results are unconditional. The geometric arguments use classical local theory, functoriality and theorems of Weil, Tate, Milne, Honda–Tate and Waterhouse. The polynomial limit uses the classical prime number theorem. The geometric limits and even-order densities use Landau’s prime ideal theorem.

## What is checked

All theorem names below are relative to `FrobDef`. Each result is a theorem in Lean 4.24.0 with Mathlib v4.24.0. The geometric statements quantify over data satisfying published classical results. The proof tree derives the conclusions from those data. The interpretation of the data by actual abelian varieties, and the classical prime theorems, remain outside this development.

| Result | Entry point | Scope of the formal conclusion |
| --- | --- | --- |
| 1(a) | `rational_cost` | Least degree for divisibility and for equality, including one and two |
| 1(b) | `number_field` | Existence of the maximum at every positive degree and its limit |
| 2 | `squarefree_inverse`, `inverse` | All three minima and simultaneous exact degrees in every feasible dimension |
| 2, special cases | `six_box_inverse`, `supersingular_inverse`, `nonsquare_forces_two` | Original sufficient cutoff, arbitrary supported exponents in the pure family, forced parity |
| 3 | `density`, `fixed_field_limits` | Natural density and the six fixed-field limits |
| 4 | `comparison`, `all_quotients`, `fixed_quotients` | Single-pair exception, exact quotient table and constructions in every positive dimension |
| 5 | `prime_boundary` | Bijection with signed normalized planar sets, exact cardinality and existence |

The proofs work in an algebraic closure of the rationals. `torsion_independent` identifies the orders computed with different embeddings. Polynomials may have repeated factors. For geometry, `Spectrum` counts individual occurrences. The product of two distinct labels is allowed when their values are equal.

For every geometric inverse statement, `PureTarget` is the support condition on the integer, regardless of family. `LargeTarget` is the squarefree range above the explicit threshold. `Target` allows higher powers only in the supersingular family. `InverseLaw` includes the simultaneous value

```math
d_{\mathrm{End}}=d_{\mathrm{NS}}=
\begin{cases}
2M & \text{in the supersingular family for odd }f,\\
M & \text{otherwise}.
\end{cases}
```

The simultaneous value concerns existence. Other objects at the same dimension can have different periods. `BaseField.finite_test` expresses eligibility through an integral vector of squared norm below $`2q`$. `BaseField.test_iff` reduces the test to a congruence criterion in its stated ranges. `Geometry.field_two_cost` gives the full squarefree table for $`q=2`$. `Singer.boundary_cost` and `Singer.minimizers` describe the cost and possible individual roots at the prime boundary. The formal bijection is with spectra. Tate's isogeny theorem identifies those spectra with isogeny classes.

## Quotients over a fixed field

In the unrestricted family the following conditions are necessary and sufficient for each value of $`d_{\mathrm{End}}/d_{\mathrm{NS}}`$.

| Value | Condition |
| --- | --- |
| 1 | Always |
| 2 | $`f`$ odd or $`p\not\equiv1\ (\mathrm{mod}\ 4)`$ |
| 3 | $`f`$ even and $`p\not\equiv1\ (\mathrm{mod}\ 3)`$, or $`f`$ odd, $`p=3`$ and $`g\ge3`$ |
| 4 | $`f`$ odd and $`p=2`$ |
| 6 | $`f`$ odd and $`p=3`$ |

For odd $`f`$ in characteristic three, quotient three first occurs at $`g=3`$ with $`(d_{\mathrm{NS}},d_{\mathrm{End}})=(2,6)`$. A quadratic restriction of an ordinary elliptic curve supplies the factor two. This construction concerns the quotient and imposes no change on the prime exclusions in the inverse problem.

## Classical interfaces

- [Conventions](Conventions.lean) packages [Geometry](FrobDef/Geometry.lean). The rational polynomial minimum has no classical number-theory input. The coefficient-field limit takes `PNT`, the ordinary first-order prime count.
- [Place](FrobDef/Place.lean) and [FieldData](FrobDef/FieldData.lean) represent ordinary local theory. Use the same prime above $`p`$ for reduction, decomposition and the valuation normalized by $`v(p)=1`$. [Invariants](FrobDef/Invariants.lean) requires an even multiplicity at a real place and the local denominator condition at every conjugate. The predicates for ordinary and supersingular use slopes and simultaneous scalar powers, respectively.
- `StructureData` records Weil conjugacy, multiplicities, dimension, determinant and the local divisibilities. `SimpleData` gives the Honda–Tate orbit at the least common local denominator. `RankData` gives the extension-by-extension invariant ranks from Tate and the exterior square identity. The integral actions use the finite free groups of Milne's account. The ordered distinct-label count is twice the rank for classes. [RankDescent](FrobDef/RankDescent.lean) derives when the integral action is trivial.
- `EllipticData` is the nonnegative-trace part of Waterhouse's list. `ProductData` and `RestrictionData` describe spectra of products and the nested restriction and quotient construction. `FieldModels` supplies the weaker set of data used for examples when the field varies. None of these inputs specifies a period or an optimal dimension.
- [PrimeInputs](FrobDef/PrimeInputs.lean) takes the prime ideal count and the residue law away from finitely many primes in each fixed finite Galois extension. The proof derives complete splitting, the dyadic radical indices and the two even-order densities. There is no prime-distribution assumption for a growing field.

## Routes through the proof

1. [Translations](FrobDef/Translations.lean), [Commutator](FrobDef/Commutator.lean), [Dyadic](FrobDef/Dyadic.lean) and [Account](FrobDef/Account.lean) separate the relative and cyclotomic indices. [Eight](FrobDef/Eight.lean) proves that two different orbits may be necessary. [Descent](FrobDef/Descent.lean) constructs actual polynomials.
2. [Energy](FrobDef/Energy.lean), [Boxes](FrobDef/Boxes.lean) and [Rigidity](FrobDef/Rigidity.lean) give the short autocorrelation proof. [Rectify](FrobDef/Rectify.lean) and [SharpFields](FrobDef/SharpFields.lean) give the stronger cutoff by the minor argument.
3. [AdjustedLower](FrobDef/AdjustedLower.lean) handles shared costs at small primes. [Layer](FrobDef/Layer.lean) computes the contribution of a quotient. [SignAlignment](FrobDef/SignAlignment.lean) and [OrientedAssembly](FrobDef/OrientedAssembly.lean) rule out accidental extra factors in the final degree.
4. [OddDensity](FrobDef/OddDensity.lean), [LogLoss](FrobDef/LogLoss.lean) and [Optimization](FrobDef/Optimization.lean) derive the constants. [Discrepancy](FrobDef/Discrepancy.lean) accounts for the missing diagonal. [TraceTable](FrobDef/TraceTable.lean) proves the local restrictions. [FixedQuotients](FrobDef/FixedQuotients.lean) proves sufficiency using [OrdinaryPeriods](FrobDef/OrdinaryPeriods.lean).
5. [SingerDifference](FrobDef/SingerDifference.lean) constructs a support. [PlaneMultiplier](FrobDef/PlaneMultiplier.lean) works for every planar support. [PlaneCount](FrobDef/PlaneCount.lean) gives the bijection without assuming a classification of cyclic planes.

## Reproduce

Use a regular checkout with LF line endings. Make Lean 4.24.0 available as `lean` and set `LEAN_PATH` to the compiled library directories for Mathlib v4.24.0 and its packages, with no modules from this development. One way to obtain the search path is to run `lake env printenv LEAN_PATH` in an existing Mathlib environment with absolute library paths. On Windows, `lake env cmd.exe /d /c set LEAN_PATH` also prints the variable. Use the resulting path list in the verifying shell. From this directory run either command.

```powershell
pwsh -NoProfile -ExecutionPolicy Bypass -File ./verify.ps1 -Jobs 4
powershell.exe -NoProfile -ExecutionPolicy Bypass -File ./verify.ps1 -Jobs 4
```

`-Lean` selects the executable and `-MathlibPath` can replace the environment variable. `-Jobs` sets the maximum number of concurrent compilers. `-Threads` sets threads per compiler. `-HashesOnly` checks file integrity alone. Leave the maintainer option `-Refresh` off for an independent verification.

The verifier checks [files.sha256](files.sha256) against the full directory except the manifest itself. It creates a fresh sibling build under `../work/` and leaves the library search directories untouched. Compilation uses `--trust=0 -DwarningAsError=true`. [Check.lean](Check.lean) prints the definitions, theorem types and dependency lists. [Kernel.lean](Kernel.lean) reads the resulting objects, checks the inventory and replays declarations in a fresh environment containing only library imports at trust level zero. Duplicate theorem entries must agree in type, universe parameters and proof term. The combined dependency list must be exactly `propext`, `Classical.choice` and `Quot.sound`. The verifier compares the entire transcript byte for byte and removes its temporary build.
