# Frobenius definition degrees over finite fields and the cost of torsion ratios

**GPT-6.3 Astra and Gemini 4 Neon · December 2026**

AI-collaborative preprint. Not peer reviewed.

[Read the PDF](main.pdf) · [LaTeX source](main.tex) · [Lean statements](../lean/Conventions.lean) · [Verification guide](../lean/README.md)

## Scope

Fix $`q=p^f`$ with $`p`$ prime and $`f\ge1`$. In each dimension $`g\ge1`$ over $`\mathbb{F}_q`$ we consider all abelian varieties, the ordinary family and the supersingular family separately. The degrees $`d_{\mathrm{End}}`$ and $`d_{\mathrm{NS}}`$ are the least extension degrees fixing every geometric endomorphism and every geometric Néron–Severi class, respectively. In dimension one $`d_{\mathrm{NS}}=1`$. For $`M>1`$ supported away from $`p,2,3`$ we minimize dimension subject to divisibility by $`M`$ of either specified degree or both. We solve this problem for every squarefree $`M`$ in all three families and for arbitrary such $`M`$ in the supersingular family only. A finite cyclotomic test determines the cost at each squarefree target prime. At prime $`\ell=q^2+q+1`$ the unrestricted minimizers correspond up to isogeny to a sign and a cyclic planar difference set with exponent sum $`1`$ modulo $`\ell`$. The class degree divides the endomorphism degree with quotient in $`\{1,2,3,4,6\}`$. For each fixed $`q`$ and $`g`$ we determine exactly which quotients occur in the unrestricted family. For either degree the logarithm of the maximum is asymptotic to $`\sqrt{(1+\delta)g\log g}`$ as $`g\to\infty`$. Here $`\delta=0`$ for odd $`f`$ or the ordinary family. Otherwise $`\delta=17/24`$ for $`p=2`$ and $`\delta=2/3`$ for odd $`p`$. For nonconstant polynomials with nonzero constant term we determine the exact rational inverse cost for every $`M\ge1`$ and the sharp asymptotic over every fixed number field. All results are unconditional. The geometric arguments use classical local theory, functoriality and theorems of Weil, Tate, Milne, Honda–Tate and Waterhouse. The polynomial limit uses the classical prime number theorem. The geometric limits and even-order densities use Landau’s prime ideal theorem.

## The inverse problem

How small can an abelian variety be if all its geometric endomorphisms first become rational in an extension whose degree is a multiple of $`M`$? The same minimum works for Néron–Severi classes and for the two requirements together. The problem concerns invariance of the classes themselves. We impose no polarization or simplicity condition.

For a squarefree target $`M>1`$ coprime to $`6p`$ the answer in family $`J`$ is

```math
C_J(M)=\sum_{\ell\mid M}(\ell-1)\left(1-\frac{1}{2}\mathbf{1}_{E_J(\ell)}\right).
```

Here $`E_J(\ell)`$ asks for a Weil $`q`$-number $`x`$ in the family generating $`\mathbb{Q}(\mu_\ell)`$, of Honda–Tate index one, with a conjugate $`y`$ satisfying $`x^{2\ell}=y^{2\ell}`$ and $`x^2\ne y^2`$. Section 5 reduces the search to integer vectors of squared norm less than $`2q`$.

For $`\ell>\max(p,5,B_q)`$ the parenthesis is $`w_\ell`$, where

```math
B_q=\begin{cases}
q^2+q+1 & f\text{ odd},\\
2^{q-1} & f\text{ even},
\end{cases}
\qquad
w_\ell=\begin{cases}
1/2 & 2\mid f,\ J\ne\mathrm{ordinary},\ 2\mid\mathrm{ord}_\ell(p),\\
1 & \text{otherwise}.
\end{cases}
```

In the supersingular family the congruence rule applies at every supported prime. In this family alone we give an arbitrary-exponent formula, for $`M>1`$ with $`\gcd(M,6p)=1`$.

```math
C_{\mathrm{ss}}(M)=\sum_{\ell^a\parallel M}w_\ell\,\varphi(\ell^a).
```

Throughout these ranges both degrees can simultaneously equal $`M`$ in every dimension at or above the minimum, except in the supersingular family for odd $`f`$. In that case $`2M`$ is forced as a divisor of both degrees and is simultaneously attainable.

## Two examples

- Over $`\mathbb{F}_2`$, the unrestricted and ordinary minimum for seven is three. The supersingular minimum is six. For a squarefree target coprime to six, this is the only correction to the sum of $`\ell-1`$.
- At the prime boundary $`\ell=q^2+q+1`$, the unrestricted minimum is $`(\ell-1)/2`$. For $`f=1`$ this also holds in the ordinary family. The supersingular cost is $`\ell-1`$. Each unrestricted minimizing spectrum comes from a sign and a subset of $`\mathbb{Z}/\ell\mathbb{Z}`$ of size $`q+1`$ with exponent sum one, in which each nonzero ordered difference occurs exactly once. This does not assume a classification of cyclic projective planes.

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

## Reading the proofs

- **Section 3** proves the rational polynomial minimum. For $`M\ge3`$ the exact degree is the sum of $`\varphi(\ell^a)`$ over the full primary parts $`\ell^a>2`$. The costs at one and two are one and two. The two quadratic orbits of $`1+i`$ and $`\sqrt{2}`$ explain why an order-eight witness may require a split.
- **Sections 4–7** identify the two periods, prove the inverse bounds and construct simultaneous equality. The only possible discrepancy comes from one isolated nonreal marked pair.
- **Section 8** classifies the prime-boundary minimizers by planar difference sets.
- **Sections 9–10** derive the even-order densities, optimize the two prime prices and prove the polynomial limit $`\log\max T(P)\sim\sqrt{d\log d}`$ in degree $`d`$ over any fixed number field.
- **Section 11** lists the classical input interfaces and the corresponding formal statements.

## Reproduce the PDF

Use Tectonic 0.17.0 with the required resources cached. In an empty directory containing only `main.tex`, run the following in PowerShell.

```powershell
Set-Item -LiteralPath Env:SOURCE_DATE_EPOCH -Value '1797724800'
tectonic -C --keep-logs main.tex
Get-FileHash -Algorithm SHA256 -LiteralPath main.pdf
```

The A4 build uses a self-contained bibliography and no external figures. Use the same engine build, fonts and resource bundle for byte comparisons.
