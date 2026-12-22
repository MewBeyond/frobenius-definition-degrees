# Frobenius Definition Degrees over Finite Fields and the Cost of Torsion Ratios

[![Lean 4.24.0](https://img.shields.io/badge/Lean-4.24.0-blue.svg)](lean/README.md)
[![Paper PDF](https://img.shields.io/badge/Paper-17%20pages%20A4-brightgreen.svg)](paper/main.pdf)
[![Unconditional](https://img.shields.io/badge/Status-Unconditional-blueviolet.svg)](lean/Conventions.lean)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

[Paper (PDF)](paper/main.pdf) · [Paper Overview](paper/README.md) · [LaTeX Source](paper/main.tex) · [Lean 4 Verification](lean/README.md) · [Public Lean Statements](lean/Conventions.lean) · [Verification Log](lean/verify.log) · [Third-Party Notices](THIRD_PARTY_NOTICES.md)

---

## 简介 / Overview

本仓库**完全无条件**研究有限域 $`\mathbb{F}_q`$（$`q=p^f`$）上阿贝尔簇的几何自同态定义域次数 $`d_{\mathrm{End}}`$ 与几何 Néron–Severi 类定义域次数 $`d_{\mathrm{NS}}`$ 的逆维数最小化与渐近极大值问题，并同步给出多项式根比挠阶 $`T(P)`$ 的精确有理最小次数与任意数域上的锐利渐近律。核心结果涵盖：全部无平方支撑目标在三族（全体、普通、超奇异）中的精确最小维数（含有限分圆判据与素数边界 $`\ell=q^2+q+1`$ 上与循环平面差集的精确一一对应）、纯超奇异族中任意支撑素数幂的精确公式、三族六条全新 Landau 型精确常数 $`\sqrt{(1+\delta)g\log g}`$（$`\delta \in \{0, 2/3, 17/24\}`$），以及固定 $`(q, g)`$ 下 $`d_{\mathrm{End}}/d_{\mathrm{NS}} \in \{1,2,3,4,6\}`$ 的完整分类表。

This repository gives **unconditional** solutions to the inverse dimension problem, fixed-field quotient classification, prime-boundary minimizer classification, and Landau-type asymptotic maxima for the Frobenius definition degrees $`d_{\mathrm{End}}(A)`$ and $`d_{\mathrm{NS}}(A)`$ of abelian varieties over a fixed finite field $`\mathbb{F}_q`$ ($`q = p^f`$), together with the exact rational inverse cost and sharp number-field asymptotic for the multiplicative root-ratio torsion order $`T(P)`$ of polynomials. It contains a 17-page zero-warning preprint and a standalone Lean 4.24.0 formalization verified at trust level zero (`--trust=0 -DwarningAsError=true`) with full kernel replay.

---

## 统一范围与经典输入 / Scope and Classical Inputs

> Fix $`q=p^f`$ with $`p`$ prime and $`f\ge1`$. In each dimension $`g\ge1`$ over $`\mathbb{F}_q`$ we consider all abelian varieties, the ordinary family and the supersingular family separately. The degrees $`d_{\mathrm{End}}`$ and $`d_{\mathrm{NS}}`$ are the least extension degrees fixing every geometric endomorphism and every geometric Néron–Severi class, respectively. In dimension one $`d_{\mathrm{NS}}=1`$. For $`M>1`$ supported away from $`p,2,3`$ we minimize dimension subject to divisibility by $`M`$ of either specified degree or both. We solve this problem for every squarefree $`M`$ in all three families and for arbitrary such $`M`$ in the supersingular family only. A finite cyclotomic test determines the cost at each squarefree target prime. At prime $`\ell=q^2+q+1`$ the unrestricted minimizers correspond up to isogeny to a sign and a cyclic planar difference set with exponent sum $`1`$ modulo $`\ell`$. The class degree divides the endomorphism degree with quotient in $`\{1,2,3,4,6\}`$. For each fixed $`q`$ and $`g`$ we determine exactly which quotients occur in the unrestricted family. For either degree the logarithm of the maximum is asymptotic to $`\sqrt{(1+\delta)g\log g}`$ as $`g\to\infty`$. Here $`\delta=0`$ for odd $`f`$ or the ordinary family. Otherwise $`\delta=17/24`$ for $`p=2`$ and $`\delta=2/3`$ for odd $`p`$. For nonconstant polynomials with nonzero constant term we determine the exact rational inverse cost for every $`M\ge1`$ and the sharp asymptotic over every fixed number field. All results are unconditional. The geometric arguments use classical local theory, functoriality and theorems of Weil, Tate, Milne, Honda–Tate and Waterhouse. The polynomial limit uses the classical prime number theorem. The geometric limits and even-order densities use Landau’s prime ideal theorem.

* **Zero conjectural hypotheses**: Every theorem is **unconditional**.
* **Explicit classical interfaces in Lean**: Theorem 1(a) (`rational_cost`) uses zero classical number-theory inputs; Theorem 1(b) uses only the ordinary prime number theorem (`PNT`); geometric theorems separate classical local theory, Weil/Tate/Milne/Honda–Tate/Waterhouse/functoriality (`ClassicalGeometry`) and Landau's prime ideal theorem (`PrimeIdealTheorem`) as explicit parameters while proving every orbit allocation, cyclotomic rigidity bound, quotient table, planar-set bijection, natural even-order density, and two-price optimization inside Lean.

---

## 主要结果 / Main Results

* **Theorem 1 (Exact rational polynomial cost & sharp number-field asymptotic)** — For nonconstant $`P \in K[X]`$ with $`P(0) \ne 0`$, let $`T(P) = \operatorname{lcm}\{\operatorname{ord}(\alpha/\beta) : P(\alpha)=P(\beta)=0,\, \alpha/\beta \text{ torsion}\}`$ and $`c(M) = \sum_{\ell^a \parallel M,\, \ell^a > 2} \varphi(\ell^a)`$. Over $`\mathbb{Q}`$, the least degree for $`M \mid T(P)`$ and for $`T(P) = M`$ both equal $`1`$ ($`M=1`$), $`2`$ ($`M=2`$), and $`c(M)`$ ($`M \ge 3`$). For every fixed number field $`K`$:

```math
\max_{\substack{P \in K[X],\, \deg P = d \\ P(0) \ne 0}} \log T(P) \sim \sqrt{d \log d} \qquad (d \to \infty).
```

* **Theorem 2 (Fixed-field inverse dimension costs for $`d_{\mathrm{End}}`$ and $`d_{\mathrm{NS}}`$)** — For $`M > 1`$ with $`\gcd(M, 6p) = 1`$, the three requirements $`M \mid d_{\mathrm{End}}`$, $`M \mid d_{\mathrm{NS}}`$, and $`M \mid \gcd(d_{\mathrm{End}}, d_{\mathrm{NS}})`$ have the same minimum dimension $`C_J(M)`$:
  * For every **squarefree** supported $`M`$ in any family $`J \in \{\mathrm{all}, \mathrm{ord}, \mathrm{ss}\}`$:

```math
C_J(M) = \sum_{\ell \mid M} (\ell - 1)\left(1 - \frac{1}{2}\mathbf{1}_{E_J(\ell)}\right),
```

    where the finite cyclotomic test $`E_J(\ell)`$ reduces to integer vectors of squared norm $`< 2q`$, and agrees with the congruence weight $`w_\ell`$ for all $`\ell > \max(p, 5, B_q)`$ ($`B_q = q^2+q+1`$ for odd $`f`$, $`B_q = 2^{q-1}`$ for even $`f`$).
  * In the **supersingular** family alone, the formula extends to **arbitrary** supported prime powers:

```math
C_{\mathrm{ss}}(M) = \sum_{\ell^a \parallel M} w_\ell\, \varphi(\ell^a), \qquad
w_\ell = \begin{cases} 1/2 & 2 \mid f,\ 2 \mid \operatorname{ord}_\ell(p), \\ 1 & \text{otherwise}. \end{cases}
```

  * Simultaneous exact equality $`d_{\mathrm{End}} = d_{\mathrm{NS}} = \epsilon_J M`$ ($`\epsilon_J = 2`$ when $`J = \mathrm{ss}`$ and $`f`$ is odd, where $`2M`$ is forced; $`\epsilon_J = 1`$ otherwise) is attainable in dimension $`g`$ if and only if $`g \ge C_J(M)`$.

* **Theorem 3 (Three exact fixed-field Landau-type asymptotic maxima)** — For fixed $`\mathbb{F}_q`$, either $`d \in \{d_{\mathrm{End}}, d_{\mathrm{NS}}\}`$, and each family $`J`$:

```math
\log \max_{\substack{A/\mathbb{F}_q \text{ in } J \\ \dim A = g}} d(A) \sim \sqrt{(1 + \delta)\, g \log g}, \qquad
\delta = \begin{cases}
0 & 2 \nmid f \text{ or } J = \mathrm{ord}, \\
17/24 & 2 \mid f,\ J \ne \mathrm{ord},\ p = 2, \\
2/3 & 2 \mid f,\ J \ne \mathrm{ord},\ p > 2.
\end{cases}
```

* **Theorem 4 (Individual discrepancy & complete fixed-field quotient table)** — Always $`d_{\mathrm{NS}} \mid d_{\mathrm{End}}`$ with $`d_{\mathrm{End}}/d_{\mathrm{NS}} \in \{1, 2, 3, 4, 6\}`$; equality holds unless the marked Frobenius roots ($`x^2/q`$ torsion) form a single multiplicity-one nonreal conjugate pair $`\{x, q/x\}`$, in which case $`d_{\mathrm{End}} = \operatorname{lcm}(d_{\mathrm{NS}}, \operatorname{ord}(x^2/q))`$. Equality always holds for ordinary varieties and for supersingular varieties of dimension $`g \ge 2`$ (in all characteristics). For every fixed $`(q, g)`$, the exact realizable quotient set in the unrestricted family is determined explicitly (with quotient $`3`$ first appearing at $`g = 3`$ for odd $`f`$, $`p = 3`$, via $`(d_{\mathrm{NS}}, d_{\mathrm{End}}) = (2, 6)`$).

* **Theorem 5 (Quadratic prime boundary & cyclic planar difference sets)** — When $`\ell = q^2 + q + 1`$ is prime (forcing $`f`$ odd), the minimum dimension for $`M = \ell`$ is $`(\ell - 1)/2`$ in the unrestricted family (and ordinary family if $`f = 1`$) versus $`\ell - 1`$ in the supersingular family. Unrestricted minimizing isogeny classes are simple with $`d_{\mathrm{End}} = d_{\mathrm{NS}} = \ell`$ and stand in explicit bijection with pairs $`(\eta, D)`$ where $`\eta \in \{\pm 1\}`$ and $`D \subset \mathbb{Z}/\ell\mathbb{Z}`$ is a cyclic planar difference set of size $`q + 1`$ normalized by $`\sum_{i \in D} i \equiv 1 \pmod{\ell}`$ (count $`2 \cdot \#\{\text{normalized planar sets}\} \ge 2`$).

---

## Lean 4 形式化与核验 / Lean 4 Formalization & Verification

| Metric | Value |
| --- | --- |
| Lean / Mathlib | `Lean 4.24.0` + `Mathlib v4.24.0` (`--trust=0 -DwarningAsError=true`) |
| Lean source files | `195` `.lean` files (`16,786` lines; `193` proof modules incl. `Conventions.lean`, plus `Check.lean` & `Kernel.lean`) |
| Verified named proofs | `925` (`Check.lean`: 925 dependency lists verified) |
| Kernel replay | `193` modules, `2,007` distinct declarations, `1,603` theorem entries (`Exact repeats = 5`) |
| Global axioms | `[propext, Classical.choice, Quot.sound]` only (`sorry`/`admit`/custom `axiom` = `0`) |
| Integrity manifest | `200` files in [`lean/files.sha256`](lean/files.sha256), byte-identical [`lean/verify.log`](lean/verify.log) (`309,724` bytes) |

Key public declarations in [`lean/Conventions.lean`](lean/Conventions.lean) (`namespace FrobDef`):

* `rational_cost`, `number_field` (Theorem 1)
* `squarefree_inverse`, `inverse`, `six_box_inverse`, `supersingular_inverse`, `nonsquare_forces_two` (Theorem 2)
* `density`, `fixed_field_limits` (Theorem 3)
* `comparison`, `fixed_quotients`, `all_quotients` (Theorem 4)
* `prime_boundary` (Theorem 5 — Singer planar difference set bijection & exact count)

### 复现步骤 / Reproduce

**PDF (Tectonic `0.17.0`, offline deterministic rebuild):**

```powershell
# Copy paper/main.tex into an empty directory and run:
Set-Item -LiteralPath Env:SOURCE_DATE_EPOCH -Value '1797724800'
tectonic -C --keep-logs main.tex
```

**Lean 4.24.0 (clean-directory build + `Check.lean` + `Kernel.lean` replay):**

```powershell
# From lean/, with LEAN_PATH (or -MathlibPath) pointing to compiled Mathlib v4.24.0:
powershell.exe -NoProfile -ExecutionPolicy Bypass -File ./verify.ps1 -Jobs 4 -Threads 2
```

---

## 目录结构 / Repository Layout

```text
.
├── README.md                 # Overview (this file)
├── LICENSE                   # MIT License
├── THIRD_PARTY_NOTICES.md    # Third-party attributions
├── paper/
│   ├── README.md             # Paper summary & build instructions
│   ├── main.tex              # LaTeX source
│   └── main.pdf              # 17-page A4 zero-warning PDF
└── lean/
    ├── README.md             # Lean architecture & verification guide
    ├── Conventions.lean      # Public theorem statements (namespace FrobDef)
    ├── Check.lean            # Axiom & signature audit for all 925 named proofs
    ├── Kernel.lean           # Trust-level-0 kernel declaration replayer
    ├── verify.ps1            # Reproducible PowerShell verification script
    ├── verify.log            # Exact reference verification log
    ├── files.sha256          # SHA-256 manifest for all 200 Lean tree files
    └── FrobDef/              # 192 modular proof files
```

---

## 协作说明 / Credits

> 由 **Gemini 4 Neon** 与 **GPT-6.3 Astra** 一起完成：包括本仓库的 17 页零警告论文与 195 个 Lean 4 文件（16,786 行，193 个证明模块，925 条核验证明，2,007 条独立内核重放声明）。
>
> *Completed jointly by **Gemini 4 Neon** and **GPT-6.3 Astra**: this repository contains a 17-page zero-warning preprint and 195 standalone Lean 4.24.0 files (16,786 lines, 193 proof modules, 925 verified proofs, 2,007 distinct kernel-replayed declarations).*
