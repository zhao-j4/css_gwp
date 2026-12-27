# Section 6 in Lean: a guide to the formalisation

This folder contains a Lean 4 formalisation of Section 6 of *The Cauchy problem for Manton's Chern-Simons-Schrödinger equation*: the bounds for the electromagnetic field (Proposition 6.1), the frequency envelope bounds for the tension fields (Proposition 6.2), and the difference bounds (Proposition 6.3). Every statement has a complete proof. The proofs of (6.10) and (6.14) are described in Section [5](#sec-gaps). Apart from the points listed in Section [7](#sec-differences), the statements are those of the paper.

**Contents**

1. [How to use this folder](#sec-1)
2. [Setting](#sec-setting)
3. [Bounds for a single solution](#sec-single)
4. [Difference bounds](#sec-difference)
5. [The proofs of (6.10) and (6.14)](#sec-gaps)
6. [Structure of the proofs](#sec-structure)
7. [Differences from the paper](#sec-differences)

<a id="sec-1"></a>

## 1. How to use this folder

**Files.** All links are relative to the folder `css_gwp/Tension`, which contains this document. The other parts of the paper have their own folders and guides: Section 1 is in [`../Introduction/README.md`](../Introduction/README.md), Section 2 in [`../Magnetic/README.md`](../Magnetic/README.md), Section 3 in [`../Caloric/README.md`](../Caloric/README.md), Section 4 in [`../Continuation/README.md`](../Continuation/README.md), Section 5 in [`../Paradifferential/README.md`](../Paradifferential/README.md), Appendix A in [`../Conservation/README.md`](../Conservation/README.md), Appendix B in [`../Configurations/README.md`](../Configurations/README.md) and Appendix C in [`../Picard/README.md`](../Picard/README.md).

| In the paper | Subject | Lean file |
| :-- | :-- | :-- |
| Notation | fields, norms, $`\mathrm{dist}_{\mathscr{E}^0}`$, envelopes at a fixed time | [`Defs.lean`](Defs.lean) |
| Proposition 6.1 | bounds for $`F_{12}`$ and $`F_{tx}`$ | [`Main/FieldBounds.lean`](Main/FieldBounds.lean) |
| Proposition 6.2, (6.7), (6.8) | envelope bounds for $`\boxed{\scriptstyle\mathrm{AMP}}`$, $`F_{tx}`$, $`\boxed{\scriptstyle\mathrm{SCH}}`$ | [`Main/Envelopes.lean`](Main/Envelopes.lean) |
| Proposition 6.3 | difference bounds | [`Main/Differences.lean`](Main/Differences.lean) |

Primed numbers mark statements that are not numbered in the paper or are not in it.

**Checking the proofs.** Run `lake build` in the main folder of the repository. This compiles every file of the project; the root of this part is [`css_gwp/Tension.lean`](../Tension.lean). The versions of Lean and Mathlib are fixed in `lean-toolchain` and `lakefile.toml`. All results live in the namespace `Magnetic`. The files of this folder contain no `sorry`, and the only axioms are the three standard ones of Mathlib (`propext`, `Classical.choice`, `Quot.sound`); to confirm this for a given theorem, write for example `#print axioms Magnetic.schr_diff` in a file that imports `css_gwp.Tension`.

<a id="sec-setting"></a>

## 2. Setting

Throughout, $`\lambda\gt 0`$, $`T,\underline s\gt 0`$, and $`(A,\phi)`$ is a smooth solution of (dP-CSS) on $`[0,T]\times\mathbb R^2\times[0,\underline s]`$ in the sense of Definition 5.1 (`IsSmoothDP`, in [`../Paradifferential/Defs.lean`](../Paradifferential/Defs.lean)). Overlined quantities are taken at $`s=0`$ and underlined ones at $`s=\underline s`$. The norms $`L^{2}_{\frac{ds}{s}}`$ are taken over $`(0,\underline s)`$ if no interval is written, and $`\mathcal E_{\mathrm{AH}}[\overline A,\overline{\vphantom{A}\phi}]`$ is the energy of the abelian Higgs model at the time $`t`$ (`higgsEnergy`, in [`../Caloric/Defs.lean`](../Caloric/Defs.lean)). In Lean the configuration at time $`t`$ and $`s=0`$ is `X t 0`, with the fields `a` for $`\overline A_x`$, `Dφ` for $`\overline{\mathbf D\phi}`$ and `G` for $`\overline{\boxed{\scriptstyle\mathrm{G}}}`$. Recall that

```math
\begin{gather*}
\boxed{\scriptstyle\mathrm{G}} = \tfrac12(1-|\phi|^2) - F_{12}\,, \qquad \boxed{\scriptstyle\mathrm{AMP}}_j = F_{tj} + \varepsilon_{jk}\bigl(\Im(\overline{\vphantom{A}\phi}\,\mathbf D^k\phi) + \partial^\ell F{}_{\ell}{}^{k}\bigr)\,,\\
\boxed{\scriptstyle\mathrm{SCH}} = \bigl(i\mathbf D_t + \mathbf D^j\mathbf D_j + \tfrac\lambda2(1-|\phi|^2)\bigr)\phi\,.
\end{gather*}
```

> <a id="st-6-0p"></a>**Definition 6.0′ (Fields and norms at a fixed time).** Fix $`t\in[0,T]`$.
>
> - (a) At each heat-time $`s`$, the fields $`A_x`$, $`\phi`$, $`F_{12}`$, $`F_{tj}`$, $`\boxed{\scriptstyle\mathrm{AMP}}_j`$ and $`\boxed{\scriptstyle\mathrm{SCH}}`$ are regarded as functions of $`x\in\mathbb R^2`$.
>
> - (b) For a function $`U`$ on $`\mathbb R^2\times[0,\underline s]`$, $`\alpha\in\mathbb R`$ and $`n\ge0`$, the norms
>
>   ```math
>   \|s^\alpha(s^{\frac12}\mathbf D)^{(n)}U(s)\|_{L^p_x} \qquad\text{and}\qquad \|s^\alpha\,\delta(s^{\frac12}\mathbf D)^{(n)}U(s)\|_{L^p_x}
>   ```
>
>   are sums over the words of length $`n`$ in $`\mathbf D_1,\mathbf D_2`$.
>
> - (c) Let $`(A',\phi')`$ be a second configuration. We write $`\delta U = U-U'`$, where the primed quantities are those of $`(A',\phi')`$; for example $`\delta\mathbf D^{(m)}\phi = \mathbf D^{(m)}\phi - \mathbf D'^{(m)}\phi'`$. For $`N,M\ge0`$,
>
>   ```math
>   \begin{align*}
>   \mathrm{dist}_{\mathscr{E}^0} = {}&\sum_{m=1}^{N+2}\bigl\| \delta(s^{\frac12}\mathbf D)^{(m)}\phi \bigr\|_{L^{2}_{\frac{ds}{s}}L^2_x} + \bigl\| \delta\overline{\boxed{\scriptstyle\mathrm{G}}} \bigr\|_{L^2_x} + \sum_{m=1}^{M+1}\bigl\| \delta\underline{\mathbf D}^{(m)}\underline{\phi} \bigr\|_{L^2_x}\\
>   &+ \bigl\| \delta\underline A_x \bigr\|_{L^4_x} + \sum_{m=1}^{M+1}\bigl\| \nabla^{(m)}\delta\underline A_x \bigr\|_{L^2_x} + \bigl\| \delta\underline{\phi} \bigr\|_{L^\infty_x}\,.
>   \end{align*}
>   ```
>
>   The paper has $`N=2026`$ and $`M=100`$.

*Lean proof.* [`Defs.lean`](Defs.lean).

- (a) `DConn.slice`, `dslice`, `DConn.mag`, `DConn.elec`, `ampSlice` and `schrSlice`.
- (b) `pathNorm` and `pathNormDiff`. For ordinary derivatives of real functions, `gradNorm` from Section 2 is used, in [`../Magnetic/Defs.lean`](../Magnetic/Defs.lean).
- (c) `distPathE0`. ∎

Since the derivatives are only in $`x`$, these norms make sense at $`s=\underline s`$ as well.

> <a id="st-6-0pp"></a>**Definition 6.0′′ (Frequency envelopes at a fixed time).** Let $`K\ge0`$. An $`\mathfrak E`$-*frequency envelope* for $`(A,\phi)(t)`$ with constant $`K`$ is a finite, slowly varying function $`\mathtt c`$ on $`(0,\underline s]`$ such that
>
> ```math
> \begin{gather*}
> \Bigl(\bigl\| s^{-\frac12}(s\nabla^{(2)})e^{s\Delta}\overline{\boxed{\scriptstyle\mathrm{G}}} \bigr\|_{L^2_x}^2 + \bigl\| s^{-\frac12}(s\mathbf D^{(2)})\phi(s) \bigr\|_{L^2_x}^2\Bigr)^{\frac12} \le \mathtt c(s)\,,\\
> \mathcal E_{\mathrm{AH}}[\overline A,\overline{\vphantom{A}\phi}]^{\frac12} \le K\,\mathtt c(\underline s)\,, \qquad \mathtt c(\underline s) \le K\,\mathsf E^{\frac12}\,, \qquad \bigl\| \mathtt c \bigr\|_{L^{2}_{\frac{ds}{s}}([0,\underline s])}^2 \le K\,\mathsf E\,,
> \end{gather*}
> ```
>
> where $`\mathsf E = \mathcal E_{\mathrm{AH}}[\overline A,\overline{\vphantom{A}\phi}] + \|\nabla\overline{\boxed{\scriptstyle\mathrm{G}}}\|_{L^2_x}^2`$.

*Lean proof.* [`Defs.lean`](Defs.lean). `IsPathEnvelope`. This is Definition 3.18, `IsFreqEnvelope` in [`../Caloric/MetricDefs.lean`](../Caloric/MetricDefs.lean), for the restriction of $`(A,\phi)`$ to the time $`t`$. ∎

> <a id="st-6-0ppp"></a>**Proposition 6.0′′′.** There is an absolute constant $`K`$ such that $`(A,\phi)(t)`$ has an $`\mathfrak E`$-frequency envelope with constant $`K`$ for every smooth solution of (dP-CSS) and every $`t\in[0,T]`$.

*Lean proof.* [`Main/Envelopes.lean`](Main/Envelopes.lean). `exists_isPathEnvelope`. This is Proposition 3.19 at the time $`t`$. ∎

<a id="sec-single"></a>

## 3. Bounds for a single solution

> <a id="st-6-1"></a>**Proposition 6.1.** For each $`n\in\mathbb N_0`$ and $`2\le p\le\infty`$, and for all $`s\in(0,\underline s]`$:
>
> - (a) (Magnetic field uniform bound) for $`t\in[0,T]`$,
>
>   ```math
>   \bigl\| (s^{\frac12}\nabla)^{(n)}F_{12}(s) \bigr\|_{L^\infty_x} \lesssim_n \|\phi(s)\|_{L^\infty_x}^2 + \min\bigl(\|\boxed{\scriptstyle\mathrm{G}}(s)\|_{L^\infty_x},\|\overline{\boxed{\scriptstyle\mathrm{G}}}\|_{L^\infty_x}\bigr) + \underline s^{-1}\,, \tag{6.1}
>   ```
>
> - (b) (Magnetic field $`L^p`$-bound) for $`t\in[0,T]`$,
>
>   ```math
>   \bigl\| s^{\frac12-\frac1p}(s^{\frac12}\nabla)^{(n)}\nabla F_{12}(s) \bigr\|_{L^p_x} \lesssim_n \|\phi(s)\|_{L^\infty_x}\|\overline{\mathbf D\phi}\|_{L^2_x} + \underline s^{-1}\,, \tag{6.2}
>   ```
>
> - (c) (Electric field $`L^p`$-bound) for $`t\in(0,T)`$,
>
>   ```math
>   \bigl\| s^{\frac12-\frac1p}(s^{\frac12}\nabla)^{(n)}F_{tx}(s) \bigr\|_{L^p_x} \lesssim_{n,\lambda} \|\phi(s)\|_{L^\infty_x}\|\overline{\mathbf D\phi}\|_{L^2_x} + \underline s^{-1}\,. \tag{6.3}
>   ```

*Lean proof.* [`Main/FieldBounds.lean`](Main/FieldBounds.lean).

- (a) `magField_uniform`.
- (b) `magField_Lp`.
- (c) `elec_Lp`. ∎

> <a id="st-6-2"></a>**Proposition 6.2.** Let $`t\in(0,T)`$, and let $`\mathtt c`$ be an $`\mathfrak E`$-frequency envelope for $`(A,\phi)(t)`$ with constant $`K`$. For each $`n\in\mathbb N_0`$ and all $`s\in(0,\underline s]`$, with implicit constants that depend on $`\lambda`$, $`K`$ and $`n`$:
>
> - (a) (Ampère tension field bound)
>
>   ```math
>   \bigl\| \boxed{\scriptstyle\mathrm{AMP}}(s) \bigr\|_{L^2_x} \lesssim \|\overline{\mathbf D\phi}\|_{L^2_x}\,\mathtt c(s)\,, \tag{6.4}
>   ```
>
> - (b) (Electric field bound)
>
>   ```math
>   \bigl\| (s^{\frac12}\nabla)^{(n+1)}F_{tx}(s) \bigr\|_{L^2_x} \lesssim \bigl(1 + \|\phi(s)\|_{L^\infty_x} + \|\overline{\mathbf D\phi}\|_{L^2_x}\bigr)\,\mathtt c(s)\,, \tag{6.5}
>   ```
>
> - (c) (Schrödinger tension field bound)
>
>   ```math
>   \bigl\| s^{-\frac12}(s^{\frac12}\mathbf D)^{(n)}\boxed{\scriptstyle\mathrm{SCH}}(s) \bigr\|_{L^2_x} \lesssim \bigl(\|\phi(s)\|_{L^\infty_x}\|\overline{\mathbf D\phi}\|_{L^2_x} + \underline s^{-1}\bigr)\,\mathtt c(s)\,. \tag{6.6}
>   ```

*Lean proof.* [`Main/Envelopes.lean`](Main/Envelopes.lean).

- (a) `amp_envelope`.
- (b) `elec_envelope`.
- (c) `schr_envelope`. The bound (6.9) for the right side of the equation for $`\boxed{\scriptstyle\mathrm{SCH}}`$ is `core_schrSource_envelope`, in [`Schrodinger.lean`](Schrodinger.lean). ∎

> <a id="st-6-2p"></a>**Definition 6.2′ (The two parts of the Ampère tension field).** For $`t\in(0,T)`$ and $`s\in(0,\underline s]`$, $`\boxed{\scriptstyle\mathrm{AMP}}_j = \boxed{\scriptstyle\mathrm{AMP-I}}_j + \boxed{\scriptstyle\mathrm{AMP-II}}_j`$, where
>
> ```math
> \begin{align*}
> \boxed{\scriptstyle\mathrm{AMP-I}}_j(s) &= -2\,\varepsilon_{jk}\int_0^s e^{(s-s')\Delta}\,\Im\bigl(\overline{\mathbf D^\ell\phi}\,\mathbf D_\ell\mathbf D^k\phi\bigr)(s')\,ds'\,, \tag{6.7}\\
> \boxed{\scriptstyle\mathrm{AMP-II}}_j(s) &= -2\,\varepsilon_{jk}\int_0^s e^{(s-s')\Delta}\bigl(F{}^{k}{}^{\ell}\,\Re(\overline{\vphantom{A}\phi}\,\mathbf D_\ell\phi)\bigr)(s')\,ds'\,. \tag{6.8}
> \end{align*}
> ```

*Lean proof.* [`Defs.lean`](Defs.lean) and [`Main/Envelopes.lean`](Main/Envelopes.lean). The two terms are `ampHigh` and `ampLow`, and the identity is `ampSlice_eq`. It uses the heat equation (5.3), the fact that $`\boxed{\scriptstyle\mathrm{AMP}}\to0`$ as $`s\to0^+`$, and the uniqueness for the heat equation. ∎

<a id="sec-difference"></a>

## 4. Difference bounds

> <a id="st-6-3"></a>**Proposition 6.3.** Let $`(A,\phi)`$, $`(A',\phi')`$ be smooth solutions of (dP-CSS) on $`[0,T]\times\mathbb R^2\times[0,\underline s]`$ in caloric gauge, $`A_s = A_s' = 0`$. Let $`t\in(0,T)`$, $`0\lt s_*\lt \frac1{1000}\underline s`$ and $`n,N,M\in\mathbb N_0`$. The implicit constants depend on $`\underline s`$, $`\lambda`$, $`n`$, $`N`$, $`M`$, and not on $`T`$, $`s_*`$, $`t`$ and the solutions.
>
> - (a) (Ampère tension field, higher order terms)
>
>   ```math
>   \bigl\| s^{\frac12}\delta\boxed{\scriptstyle\mathrm{AMP-I}} \bigr\|_{L^\infty_sL^2_x} + \bigl\| s^{\frac12}\delta\boxed{\scriptstyle\mathrm{AMP-I}} \bigr\|_{L^{2}_{\frac{ds}{s}}L^2_x} \lesssim \log^{\frac12}\Bigl(\frac{\underline s}{s_*}\Bigr)\bigl(|s_*|^{\frac12} + \mathrm{dist}_{\mathscr{E}^0}\bigr)\,, \tag{6.10}
>   ```
>
> - (b) (Ampère tension field, lower order terms)
>
>   ```math
>   \bigl\| s^{\frac12}\delta\boxed{\scriptstyle\mathrm{AMP-II}} \bigr\|_{L^\infty_sL^2_x} + \bigl\| s^{\frac12}\delta\boxed{\scriptstyle\mathrm{AMP-II}} \bigr\|_{L^{2}_{\frac{ds}{s}}L^2_x} \lesssim \mathrm{dist}_{\mathscr{E}^0}\,, \tag{6.11}
>   ```
>
> - (c) (Electric field)
>
>   ```math
>   \bigl\| s^{\frac12}(s^{\frac12}\nabla)^{(n)}\delta F_{tx} \bigr\|_{L^{2}_{\frac{ds}{s}}L^2_x} \lesssim \log^{\frac12}\Bigl(\frac{\underline s}{s_*}\Bigr)\bigl(|s_*|^{\frac12} + \mathrm{dist}_{\mathscr{E}^0}\bigr)\,, \tag{6.12}
>   ```
>
> - (d) (Electric field at $`s=\underline s`$)
>
>   ```math
>   \bigl\| \nabla^{(n)}\delta\underline F_{tx} \bigr\|_{L^2_x} \lesssim \log^{\frac12}\Bigl(\frac{\underline s}{s_*}\Bigr)\bigl(|s_*|^{\frac12} + \mathrm{dist}_{\mathscr{E}^0}\bigr)\,, \tag{6.13}
>   ```
>
> - (e) (Schrödinger tension field) for $`n\le N+1`$,
>
>   ```math
>   \begin{align*}
>   &\bigl\| \delta(s^{\frac12}\mathbf D)^{(n)}\boxed{\scriptstyle\mathrm{SCH}} \bigr\|_{L^\infty_sL^2_x} + \bigl\| \delta(s^{\frac12}\mathbf D)^{(n+1)}\boxed{\scriptstyle\mathrm{SCH}} \bigr\|_{L^{2}_{\frac{ds}{s}}L^2_x}\\
>   &\qquad\lesssim \bigl(1 + \|\overline A_x\|_{L^4_x} + \|\overline A'_x\|_{L^4_x}\bigr)\log^{\frac12}\Bigl(\frac{\underline s}{s_*}\Bigr)\bigl(|s_*|^{\frac12} + \mathrm{dist}_{\mathscr{E}^0}\bigr)\,. \tag{6.14}
>   \end{align*}
>   ```

*Lean proof.* [`Main/Differences.lean`](Main/Differences.lean).

- (a) `ampHigh_diff`; see Section [5](#sec-gaps).
- (b) `ampLow_diff`.
- (c) `elec_diff`.
- (d) `elec_diff_end`.
- (e) `schr_diff`; see Section [5](#sec-gaps). ∎

<a id="sec-gaps"></a>

## 5. The proofs of (6.10) and (6.14)

**The higher order terms, (6.10).** As in the paper, Duhamel's integral over $`s'\in(0,s)`$ is split at $`\frac12s`$, and in the first part one derivative is moved by the product rule. We write

```math
\delta\bigl(\overline{\mathbf D^\ell\phi}\,\mathbf D_\ell\mathbf D_k\phi\bigr) = \overline{\delta\mathbf D^\ell\phi}\,\mathbf D_\ell\mathbf D_k\phi + \overline{\mathbf D'^\ell\phi'}\,\delta(\mathbf D_\ell\mathbf D_k\phi)\,, \qquad \delta(\mathbf D_\ell\mathbf D_k\phi) = \mathbf D'_\ell(\delta\mathbf D_k\phi) - i\,\delta A_\ell\,\mathbf D_k\phi\,,
```

and use the identity

```math
\overline{\mathbf D'^\ell\phi'}\,\mathbf D'_\ell(\delta\mathbf D_k\phi) = \partial_\ell\bigl(\overline{\mathbf D'^\ell\phi'}\,\delta\mathbf D_k\phi\bigr) - \overline{\mathbf D'^\ell\mathbf D'_\ell\phi'}\,\delta\mathbf D_k\phi\,.
```

- (a) For $`s'\lt \frac12s`$, the derivative in the first term of the identity falls on the heat kernel. It gains the factor $`(s'/s)^{\frac12}`$, which is summable.
- (b) For $`s'\lt \frac12s`$, the second term of the identity is a product of $`s'^{\frac12}\mathbf D'^{(2)}\phi'`$ and $`s'^{\frac12}\delta\mathbf D\phi`$, up to the measure $`ds'/s'`$. Both belong to $`L^{2}_{\frac{ds}{s}}L^2_x`$, and the Cauchy–Schwarz inequality in $`ds'/s'`$ applies. The term $`\overline{\delta\mathbf D^\ell\phi}\,\mathbf D_\ell\mathbf D_k\phi`$ is estimated in the same way, and the term with $`\delta A`$ is of lower order.
- (c) For $`s'\gt \frac12s`$, no integration by parts is needed. The factors $`\delta(s'^{\frac12}\mathbf D)^{(1)}\phi`$ and $`\delta(s'^{\frac12}\mathbf D)^{(2)}\phi`$ are placed in $`L^{2}_{\frac{ds}{s}}L^2_x`$, and the factors without $`\delta`$, $`s'\mathbf D^{(2)}\phi`$ and $`s'^{\frac12}\mathbf D'\phi'`$, in $`L^{2}_{\frac{ds}{s}}L^\infty_x`$, by (3.5) and (3.6).

This gives a bound without logarithm for the supremum in $`s`$,

```math
\sup_{0\lt s\le\underline s}\bigl\| s^{\frac12}\delta\boxed{\scriptstyle\mathrm{AMP-I}}(s) \bigr\|_{L^2_x} \lesssim_{\underline s,\lambda} \mathrm{dist}_{\mathscr{E}^0}\,.
```

For the norm in $`L^{2}_{\frac{ds}{s}}`$, this bound is integrated in $`ds/s`$ over $`[s_*,\underline s]`$, which gives the factor $`\log^{\frac12}(\underline s/s_*)`$. For $`s\lt s_*`$, each of the two solutions satisfies $`\| s^{\frac12}\boxed{\scriptstyle\mathrm{AMP-I}}(s) \|_{L^2_x} \lesssim_{\underline s,\lambda} s^{\frac12}`$. The proof is `core_high_diff`, in [`HighDiff.lean`](HighDiff.lean), and the identity above is in [`HighDiff/Slice.lean`](HighDiff/Slice.lean).

**The Schrödinger tension field, (6.14).** The proof follows the paper. The last term is $`s^{\frac12}(s^{\frac12}\nabla)^{(a)}\mathsf Q\cdot\delta(s^{\frac12}\mathbf D)^{(b+1)}\phi`$ with $`\mathsf Q\in\{\nabla F_{12},F_{tx}\}`$. It needs

```math
\bigl\| s^{\frac12}(s^{\frac12}\nabla)^{(a)}\mathsf Q \bigr\|_{L^{2}_{\frac{ds}{s}}L^\infty_x([s_*,\underline s])} \lesssim_{\underline s,\lambda,a} \log^{\frac12}\Bigl(\frac{\underline s}{s_*}\Bigr)\,.
```

Integrating a bound at each $`s`$ would give a full power of $`\log(\underline s/s_*)`$. Instead, $`\mathsf Q`$ solves the linear heat equation, and the Strichartz bound (2.31) from the heat-time $`\frac12s_*`$ gives the estimate above, because the data $`\mathsf Q(\frac12s_*)`$ are bounded in $`L^2_x`$ by $`C_{\underline s,\lambda}\log^{\frac12}(\underline s/s_*)`$. The proof is `core_schr_diff`, in [`SchrodingerDiff.lean`](SchrodingerDiff.lean).

<a id="sec-structure"></a>

## 6. Structure of the proofs

The estimates are proved for a fixed time first, and then carried over to the solution.

- (a) *Fixed time.* The restriction of $`(A,\phi)`$ to a time $`t\in(0,T)`$, in caloric gauge, is a caloric extension together with an electric field and a Schrödinger tension field that solve (5.2)–(5.4). This is the structure `IsTensionSlice`, in [`Defs.lean`](Defs.lean), and `IsSmoothDP.exists_tensionSlice`, in [`Slice.lean`](Slice.lean), shows that every smooth solution gives one. The gauge transformation is obtained by integrating $`A_s`$ in $`s`$.

- (b) *Regularity in time.* The bounds on $`F_{tx}`$ and $`\boxed{\scriptstyle\mathrm{SCH}}`$ that are needed for Duhamel's formula, and the vanishing of the tension fields at $`s=0`$, are in [`TimeRegularity.lean`](TimeRegularity.lean).

- (c) *Tools.* Duhamel's formula, the uniqueness for the heat equation and the bounds for the heat propagator are in [`HeatTools.lean`](HeatTools.lean).

- (d) *Estimates at a fixed time.* The theorems whose names start with `core_` correspond to the estimates of the paper:

  - (6.1) and (6.2) in [`MagneticField.lean`](MagneticField.lean),
  - (6.4) in [`Ampere.lean`](Ampere.lean), (6.3) and (6.5) in [`Electric.lean`](Electric.lean), (6.6) and (6.9) in [`Schrodinger.lean`](Schrodinger.lean),
  - (6.10) in [`HighDiff.lean`](HighDiff.lean), (6.11) in [`LowDiff.lean`](LowDiff.lean), (6.12) and (6.13) in [`ElectricDiff.lean`](ElectricDiff.lean), (6.14) in [`SchrodingerDiff.lean`](SchrodingerDiff.lean).

- (e) *Transfer.* The norms and the envelopes do not change under the gauge transformation. In Proposition 6.3 the solutions are already in caloric gauge, and no transformation is needed. The bounds extend to $`s=\underline s`$ by continuity. This is in [`Main.lean`](Main.lean) and the folder `Main`.

<a id="sec-differences"></a>

## 7. Differences from the paper

- (a) The bounds that involve $`F_{tx}`$, $`\boxed{\scriptstyle\mathrm{AMP}}`$ or $`\boxed{\scriptstyle\mathrm{SCH}}`$ are stated for $`0\lt t\lt T`$, because these fields contain a derivative in $`t`$. The paper states them for $`t\in[0,T]`$. The constants do not depend on $`t`$. The bounds (6.1) and (6.2) are stated for $`t\in[0,T]`$.
- (b) The paper assumes the caloric-temporal gauge in Proposition 6.3. Only $`A_s = A'_s = 0`$ is used; the condition $`\underline A_t = 0`$ is not needed.
- (c) The constants in (6.3)–(6.6) and (6.10)–(6.14) depend on $`\lambda`$. In (6.1) and (6.2) they do not.
- (d) The orders $`2026`$ and $`100`$ in $`\mathrm{dist}_{\mathscr{E}^0}`$ are replaced by arbitrary $`N`$ and $`M`$.
- (e) In (6.10) the supremum in $`s`$ and the norm in $`L^{2}_{\frac{ds}{s}}`$ are both bounded with the factor $`\log^{\frac12}(\underline s/s_*)`$. The paper has the stronger bound $`\lesssim_{\underline s}\mathrm{dist}_{\mathscr{E}^0}`$ for the supremum. It is a step in the proof of `core_high_diff` and not a separate theorem.
- (f) The distance $`\mathrm{dist}_{\mathscr{E}^0}`$ is the sum of the norms. In Definition 3.12 of the paper it is the square root of the sum of their squares, which is equivalent.
- (g) The factor $`1+\|\overline A_x\|_{L^4_x}`$ in (6.14) contains the potentials of both solutions in Lean.
- (h) The heuristic discussion at the beginning of Section 6 and Remark 6.4 are not formalised.
