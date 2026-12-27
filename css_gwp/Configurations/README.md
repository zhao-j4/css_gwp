# Appendix B in Lean: a guide to the formalisation

This folder contains a Lean 4 formalisation, with complete proofs, of Appendix B (“Spaces of configurations”) of *The Cauchy problem for Manton's Chern-Simons-Schrödinger equation*. The present document lists the statements that are proved, in the notation and with the numbering of the paper. In place of a proof, each statement has a link to the Lean file that proves it and the name of the corresponding theorem. The hypotheses that the paper leaves implicit are written out in full, and Section [7](#sec-changes) lists the differences from the paper.

**Contents**

1. [How to use this folder](#sec-1)
2. [Conventions and definitions](#sec-conventions)
3. [Examples of smooth configurations](#sec-examples)
4. [Space of smooth configurations](#sec-smooth)
5. [Comparing magnetic derivatives](#sec-comparing)
6. [Supporting results](#sec-support)
7. [Differences from the paper](#sec-changes)

<a id="sec-1"></a>

## 1. How to use this folder

**Files.** All links are relative to the folder `css_gwp/Configurations`, which contains this document. The definitions are in [`Defs.lean`](Defs.lean). The other parts of the paper have their own folders and guides: Section 2 is in [`../Magnetic/README.md`](../Magnetic/README.md), Section 3 in [`../Caloric/README.md`](../Caloric/README.md), Appendix A in [`../Conservation/README.md`](../Conservation/README.md) and Appendix C in [`../Picard/README.md`](../Picard/README.md).

| In the paper | Subject | Lean file |
| :-- | :-- | :-- |
| Propositions B.1, B.2 | examples of smooth configurations | [`Examples.lean`](Examples.lean) |
| Proposition B.3 | $`\mathfrak E_\phi`$ is not contained in familiar spaces | [`NonEmbedding.lean`](NonEmbedding.lean) |
| Proposition B.4 | smoothness of $`A`$ in Coulomb gauge | [`ConnSmooth.lean`](ConnSmooth.lean) |
| Proposition B.5 | smoothness of $`\phi`$ in Coulomb gauge | [`ScalarSmooth.lean`](ScalarSmooth.lean) |
| Proposition B.6 | Lipschitz continuity of the energy | [`Lipschitz.lean`](Lipschitz.lean) |
| Lemma B.7 | schematic magnetic derivative identity | [`Schematic.lean`](Schematic.lean) |
| Lemma B.8 | equivalence of magnetic Sobolev norms | [`MagneticSobolev.lean`](MagneticSobolev.lean) |
| Proposition B.9 | Lipschitz continuity of higher derivatives | [`HigherLipschitz.lean`](HigherLipschitz.lean) |

**Checking the proofs.** Run `lake build` in the main folder of the repository. This compiles every file of the project; the root of this part is [`css_gwp/Configurations.lean`](../Configurations.lean). The versions of Lean and Mathlib are fixed in `lean-toolchain` and `lakefile.toml`. All results live in the namespace `Magnetic`. No proof uses `sorry`, and the only axioms are the three standard ones of Mathlib (`propext`, `Classical.choice`, `Quot.sound`); to confirm this for a given theorem, write for example `#print axioms Magnetic.example_smooth` in a file that imports `css_gwp.Configurations`.

<a id="sec-conventions"></a>

## 2. Conventions and definitions

The conventions of the guides to Sections 2 and 3 remain in force. In particular, all norms take values in $`[0,\infty]`$, the indices $`1,2`$ of the paper are `0,1` in Lean, and an element of $`\mathfrak E`$ is a term `X` of the structure `FEConfig`, which contains the weak derivatives of $`A`$ and $`\phi`$. That $`(A,\phi) \in \mathfrak E`$ is a smooth configuration, $`(A,\phi) \in \mathfrak E^\infty`$, is `IsSmoothConfig`: the covariant derivatives $`\mathbf D^{(n)}\phi`$, $`n \ge 1`$, and the derivatives $`\nabla^{(n)}F_{12}`$, $`n \ge 0`$, are in $`L^2(\mathbb R^2)`$. The elements of $`\mathfrak E`$ and $`\mathfrak E^\infty`$ are not assumed to be smooth in the usual sense.

**The examples.** Let $`\rho`$ be a smooth function of the radius with $`\rho(r) = 1`$ for $`|r| \le 1`$ and $`\rho(r) = 0`$ for large $`r`$ (`IsCutoff`; such functions exist by `exists_isCutoff`). For $`n \in \mathbb Z`$ and $`\alpha, \gamma \in \mathbb R`$, the configuration $`(A^{(n,\alpha,\gamma)},\phi^{(n,\alpha,\gamma)})`$ of the paper is

```math
A_r = 0\,, \qquad A_\theta = (1-\rho(r))(n+\alpha\cos\theta)\,, \qquad \phi = (1-\rho(r))\,e^{i\log^\gamma(2+r)}\,e^{i(n\theta+\alpha\sin\theta)}\,.
```

In Lean it is given in Cartesian coordinates by `exConn` and `exScalar`. That these agree with the formulas above is `example_polar`, in [`Examples.lean`](Examples.lean).

**Weak derivatives.** A family $`(V_J)_{|J| \le N}`$ of weak derivatives $`V_J = \partial_Jf`$ of a function $`f`$ is a *weak jet* (`IsWeakJet`); for covariant derivatives $`\mathbf D_J\Phi`$ the corresponding notion is `IsCovJet`. The norms are

```math
\begin{align*}
\bigl\| f \bigr\|_{H^N} &= \sum_{|J| \le N}\bigl\| V_J \bigr\|_{L^2}\,, && \texttt{sobNorm}\,,\\
\bigl\| f \bigr\|_{X^N} &= \bigl\| f \bigr\|_{L^\infty} + \sum_{1 \le |J| \le N}\bigl\| V_J \bigr\|_{L^2}\,, && \texttt{zhidNorm}\,,\\
\bigl\| A \bigr\|_{L^4} + \bigl\| \nabla A \bigr\|_{H^{N-1}} &= \sum_k\Bigl(\bigl\| A_k \bigr\|_{L^4} + \sum_{1 \le |J| \le N}\bigl\| \partial_JA_k \bigr\|_{L^2}\Bigr)\,, && \texttt{connNorm}\,,\\
\bigl\| f \bigr\|_{L^p+L^q} &= \inf_{f = g+h}\bigl\| g \bigr\|_{L^p} + \bigl\| h \bigr\|_{L^q}\,, && \texttt{normSum}\,.
\end{align*}
```

With covariant derivatives the first two are the norms of $`H^N_A`$ and $`X^N_A`$. In an estimate, a constant written $`C(M)`$ depends only on $`M`$ and on the order of differentiation.

<a id="sec-examples"></a>

## 3. Examples of smooth configurations

In this section $`\rho`$ is a cutoff as above, $`n \in \mathbb Z`$, and $`\alpha,\alpha',\gamma,\gamma' \in \mathbb R`$.

> <a id="st-b-1"></a>**Proposition B.1.** Let $`0 \le \gamma \lt \frac12`$. Then $`(A^{(n,\alpha,\gamma)},\phi^{(n,\alpha,\gamma)}) \in \mathfrak E^\infty \cap C^\infty(\mathbb R^2)`$. Moreover, $`F_{12}`$ and $`1-|\phi|^2`$ vanish for large $`|x|`$.

*Lean proof.* [`Examples.lean`](Examples.lean).

- (a) `example_smooth`,
- (b) `example_angular`, for the formula $`\mathbf D_\theta\phi = i\rho\,(n+\alpha\cos\theta)\,\phi`$ used in the proof. ∎

> <a id="st-b-2"></a>**Proposition B.2.** For $`x \ne 0`$ one has $`\partial^jA^{(n,\alpha,\gamma)}_j = -r^{-2}\alpha(1-\rho)\sin\theta`$. In particular, $`(A^{(n,\alpha,\gamma)},\phi^{(n,\alpha,\gamma)})`$ is in Coulomb gauge if and only if $`\alpha = 0`$.

*Lean proof.* [`Examples.lean`](Examples.lean).

- (a) `example_div`, for the divergence,
- (b) `example_coulomb_iff`, for the equivalence. ∎

> <a id="st-b-3"></a>**Proposition B.3.** Let $`\mathfrak E_\phi = \{\phi : (A,\phi) \in \mathfrak E \text{ for some } A\}`$.
>
> - (1) If $`\gamma,\gamma' \in [0,\frac12)`$ and $`\gamma \ne \gamma'`$, then $`\phi^{(n,\alpha,\gamma)} - \phi^{(n,\alpha,\gamma')} \notin L^p(\mathbb R^2)`$ for every $`1 \le p \lt \infty`$. In particular, $`\mathfrak E_\phi \not\subseteq \mathring{\vphantom{A}\phi} + L^p(\mathbb R^2)`$ for every function $`\mathring{\vphantom{A}\phi} : \mathbb R^2 \to \mathbb C`$.
> - (2) If $`n \ne 0`$, then $`\nabla\phi^{(n,\alpha,\gamma)} \notin L^2(\mathbb R^2)`$. In particular, $`\mathfrak E_\phi \not\subseteq \dot H^1(\mathbb R^2)`$.
> - (3) If $`\alpha \ne \alpha'`$, then $`(\nabla - iA^{(n,\alpha,\gamma)})\phi^{(n,\alpha',\gamma)} \notin L^2(\mathbb R^2)`$. In particular, $`\mathfrak E_\phi \not\subseteq \dot H^1_{\mathring A}(\mathbb R^2)`$ for every connection $`1`$-form $`\mathring A : \mathbb R^2 \to \mathbb R^2`$.
>
> In each of the three cases, the element of $`\mathfrak E_\phi`$ outside the given space can be chosen from a smooth configuration.

*Lean proof.* [`NonEmbedding.lean`](NonEmbedding.lean).

- (1) `example_sub_not_memLp` and `scalar_not_affine_Lp`,
- (2) `example_grad_not_memLp` and `scalar_not_H1dot`,
- (3) `example_covD_not_memLp` and `scalar_not_magnetic_H1dot`. ∎

<a id="sec-smooth"></a>

## 4. Space of smooth configurations

> <a id="st-b-4"></a>**Proposition B.4 ($`A`$ is smooth).** Let $`(A,\phi) \in \mathfrak E^\infty`$ be in Coulomb gauge. Then $`A \in C^\infty(\mathbb R^2)`$, after a modification on a null set. Moreover $`\nabla^{(n)}A \in L^\infty(\mathbb R^2)`$ for $`n \ge 0`$ and $`\nabla^{(n)}A \in L^2(\mathbb R^2)`$ for $`n \ge 1`$, and if
>
> ```math
> \bigl\| \tfrac12(1-|\phi|^2) \bigr\|_{L^2} \le M\,, \qquad \bigl\| F_{12} \bigr\|_{H^{n+1}} \le M\,, \qquad \bigl\| \mathbf D^{(\le1)}\mathbf D\phi \bigr\|_{L^2} \le M\,,
> ```
>
> then
>
> ```math
> \bigl\| \nabla^{(n)}A \bigr\|_{L^\infty} \le C_n(M)\,. \tag{B.1}
> ```

*Lean proof.* [`ConnSmooth.lean`](ConnSmooth.lean).

- (a) `conn_smooth`, for the smoothness and the qualitative bounds,
- (b) `conn_bound`, for (B.1). It needs only $`\mathbf D\phi`$, $`\mathbf D^{(2)}\phi`$ and $`n+1`$ derivatives of $`F_{12}`$. ∎

> <a id="st-b-5"></a>**Proposition B.5 ($`\phi`$ is smooth).** Let $`(A,\phi) \in \mathfrak E^\infty`$ be in Coulomb gauge. Then $`\phi \in C^\infty(\mathbb R^2)`$, after a modification on a null set, and $`\nabla^{(n)}\phi \in L^\infty(\mathbb R^2)`$ for $`n \ge 0`$. If
>
> ```math
> \bigl\| \mathbf D^{(\le n+1)}\mathbf D\phi \bigr\|_{L^2} \le M\,, \qquad \bigl\| \tfrac12(1-|\phi|^2) \bigr\|_{L^2} \le M\,, \qquad \bigl\| F_{12} \bigr\|_{H^n} \le M\,,
> ```
>
> then
>
> ```math
> \bigl\| \nabla^{(n)}\phi \bigr\|_{L^\infty} \le C_n(M)\,. \tag{B.2}
> ```

*Lean proof.* [`ScalarSmooth.lean`](ScalarSmooth.lean).

- (a) `scalar_smooth`, for the smoothness and the qualitative bounds,
- (b) `scalar_bound`, for (B.2). It takes smooth representatives of $`A`$ and $`\phi`$ as given. ∎

<a id="sec-comparing"></a>

## 5. Comparing magnetic derivatives

> <a id="st-b-6"></a>**Proposition B.6 (Lipschitz continuity of abelian Higgs energy).** The following estimates hold with absolute constants.
>
> - (1) If $`\Phi,\Psi \in (L^4+L^\infty)(\mathbb R^2)`$ and $`\Phi-\Psi \in H^1(\mathbb R^2)`$, then
>
>   ```math
>   \bigl\| |\Phi|^2-|\Psi|^2 \bigr\|_{L^2} \lesssim \bigl(\bigl\| \Phi \bigr\|_{L^4+L^\infty} + \bigl\| \Psi \bigr\|_{L^4+L^\infty}\bigr)\bigl\| \Phi-\Psi \bigr\|_{H^1}\,. \tag{B.3}
>   ```
>
>   If $`\mathring{\vphantom{A}\Phi} \in (L^4+L^\infty)(\mathbb R^2)`$ and $`u,v \in H^1(\mathbb R^2)`$, then
>
>   ```math
>   \bigl\| |\mathring{\vphantom{A}\Phi}+u|^2-|\mathring{\vphantom{A}\Phi}+v|^2 \bigr\|_{L^2} \lesssim \bigl(\bigl\| \mathring{\vphantom{A}\Phi} \bigr\|_{L^4+L^\infty} + \bigl\| u \bigr\|_{H^1} + \bigl\| v \bigr\|_{H^1}\bigr)\bigl\| u-v \bigr\|_{H^1}\,. \tag{B.4}
>   ```
>
> - (2) If $`A,B \in H^1_{\mathrm{loc}}(\mathbb R^2)`$ and $`\nabla(A-B) \in L^2(\mathbb R^2)`$, then
>
>   ```math
>   \bigl\| (F_A)_{12}-(F_B)_{12} \bigr\|_{L^2} \le \bigl\| \nabla(A-B) \bigr\|_{L^2}\,. \tag{B.5}
>   ```
>
>   If $`\mathring A \in H^1_{\mathrm{loc}}(\mathbb R^2)`$ and $`a,b \in H^1(\mathbb R^2)`$, then
>
>   ```math
>   \bigl\| (F_{\mathring A+a})_{12}-(F_{\mathring A+b})_{12} \bigr\|_{L^2} \le \bigl\| a-b \bigr\|_{H^1}\,. \tag{B.6}
>   ```
>
> - (3) Let $`\Phi \in (L^4+L^\infty)(\mathbb R^2)`$ and $`B \in L^4(\mathbb R^2)`$, let $`\mathbf D_A\Phi`$ and $`\mathbf D_B\Psi`$ exist as weak derivatives, and let $`A-B, \Phi-\Psi \in H^1(\mathbb R^2)`$. Then
>
>   ```math
>   \bigl\| \mathbf D_A\Phi-\mathbf D_B\Psi \bigr\|_{L^2} \lesssim \bigl(1 + \bigl\| \Phi \bigr\|_{L^4+L^\infty} + \bigl\| B \bigr\|_{L^4}\bigr)\bigl\| (A,\Phi)-(B,\Psi) \bigr\|_{H^1}\,. \tag{B.7}
>   ```
>
>   If $`\mathring{\vphantom{A}\Phi} \in (L^4+L^\infty)(\mathbb R^2)`$ and $`\mathring A \in L^4(\mathbb R^2)`$, if $`\mathbf D_{\mathring A+a}(\mathring{\vphantom{A}\Phi}+u)`$ and $`\mathbf D_{\mathring A+b}(\mathring{\vphantom{A}\Phi}+v)`$ exist as weak derivatives, and if $`(a,u),(b,v) \in H^1(\mathbb R^2)`$, then
>
>   ```math
>   \begin{align*}
>   &\bigl\| \mathbf D_{\mathring A+a}(\mathring{\vphantom{A}\Phi}+u)-\mathbf D_{\mathring A+b}(\mathring{\vphantom{A}\Phi}+v) \bigr\|_{L^2} \tag{B.8}\\
>   &\qquad \lesssim \bigl(1 + \bigl\| \mathring{\vphantom{A}\Phi} \bigr\|_{L^4+L^\infty} + \bigl\| \mathring A \bigr\|_{L^4} + \bigl\| u \bigr\|_{L^4} + \bigl\| b \bigr\|_{L^4}\bigr)\bigl\| (a,u)-(b,v) \bigr\|_{H^1}\,.
>   \end{align*}
>   ```

*Lean proof.* [`Lipschitz.lean`](Lipschitz.lean).

- (B.3) `charge_lipschitz`,
- (B.4) `charge_lipschitz_affine`,
- (B.5) `curl_lipschitz`,
- (B.6) `curl_lipschitz_affine`,
- (B.7) `covD_lipschitz`,
- (B.8) `covD_lipschitz_affine`. The estimate fails without the summand $`1`$; this is `covD_lipschitz_affine_needs_one`. ∎

> <a id="st-b-7"></a>**Lemma B.7 (Schematic magnetic derivative identity).** Let $`J`$ be a word of length $`n+1`$ in the indices $`1,2`$. There are finitely many terms
>
> ```math
> \tau(A-B,\Phi) = \partial_{K_1}(A-B)_{\ell_1}\cdots\partial_{K_m}(A-B)_{\ell_m}\,\mathbf D_{B,L}\Phi\,, \qquad m \ge 1\,, \quad m + |K_1| + \cdots + |K_m| + |L| = n+1\,,
> ```
>
> and coefficients $`c_\tau \in \mathbb C`$, which depend only on $`J`$, such that for all smooth $`A`$, $`B`$ and $`\Phi`$
>
> ```math
> \mathbf D_{A,J}\Phi = \mathbf D_{B,J}\Phi + \sum_\tau c_\tau\,\tau(A-B,\Phi)\,. \tag{B.9}
> ```

*Lean proof.* [`Schematic.lean`](Schematic.lean).

- (a) `schematic_identity`. A term $`\tau`$ is an element of the type `STerm`, which is defined in [`Defs.lean`](Defs.lean). ∎

> <a id="st-b-8"></a>**Lemma B.8 (Equivalence of magnetic Sobolev norms).** Let $`n \ge 2`$.
>
> - (1) If $`B \in L^2_{\mathrm{loc}}(\mathbb R^2)`$, $`A-B \in H^{n-1}(\mathbb R^2)`$ and $`\Phi \in H^n_B(\mathbb R^2)`$, then $`\Phi \in H^n_A(\mathbb R^2)`$ and
>
>   ```math
>   \bigl\| \Phi \bigr\|_{H^n_A} \lesssim_n \bigl(1 + \bigl\| A-B \bigr\|_{H^{n-1}}^n\bigr)\bigl\| \Phi \bigr\|_{H^n_B}\,. \tag{B.10}
>   ```
>
>   Exchanging $`A`$ and $`B`$ gives the lower bound in the paper.
>
> - (2) Let $`A \in L^4(\mathbb R^2)`$ and $`\nabla A \in H^{n-2}(\mathbb R^2)`$. Then $`\Phi \in H^n(\mathbb R^2)`$ if and only if $`\Phi \in H^n_A(\mathbb R^2)`$, and
>
>   ```math
>   \bigl(1 + \bigl\| A \bigr\|_{L^4}^n + \bigl\| \nabla A \bigr\|_{H^{n-2}}^n\bigr)^{-1}\bigl\| \Phi \bigr\|_{H^n} \lesssim_n \bigl\| \Phi \bigr\|_{H^n_A} \lesssim_n \bigl(1 + \bigl\| A \bigr\|_{L^4}^n + \bigl\| \nabla A \bigr\|_{H^{n-2}}^n\bigr)\bigl\| \Phi \bigr\|_{H^n}\,. \tag{B.11}
>   ```

*Lean proof.* [`MagneticSobolev.lean`](MagneticSobolev.lean).

- (1) `magnetic_sobolev_equiv`,
- (2) `magnetic_sobolev_le`, for the upper bound, and `sobolev_le_magnetic`, for the lower bound. ∎

> <a id="st-b-9"></a>**Proposition B.9 (Lipschitz continuity of higher-order derivatives).** Let $`n \ge 0`$.
>
> - (1) Let $`A,B \in L^4(\mathbb R^2)`$, $`\nabla A \in H^{n-1}(\mathbb R^2)`$, $`A-B \in H^n(\mathbb R^2)`$, $`\Phi \in X^n_A(\mathbb R^2)`$ and $`\Phi-\Psi \in H^{n+1}(\mathbb R^2)`$, and let the weak derivatives $`\mathbf D_A^{(m)}\Phi`$ and $`\mathbf D_B^{(m)}\Psi`$ exist for $`m \le n+1`$. Then
>
>   ```math
>   \bigl\| \mathbf D_A^{(n+1)}\Phi-\mathbf D_B^{(n+1)}\Psi \bigr\|_{L^2} \le C_n\bigl(\bigl\| A-B \bigr\|_{H^n} + \bigl\| \Phi-\Psi \bigr\|_{H^{n+1}}\bigr)\,, \tag{B.12}
>   ```
>
>   where $`C_n`$ depends on $`\bigl\| A \bigr\|_{L^4}`$, $`\bigl\| \nabla A \bigr\|_{H^{n-1}}`$, $`\bigl\| A-B \bigr\|_{H^n}`$ and $`\bigl\| \Phi \bigr\|_{X^n_A}`$, for $`n = 0`$ also on $`\bigl\| B \bigr\|_{L^4}`$, and for $`n = 1`$ also on $`\bigl\| \mathbf D_A^{(2)}\Phi \bigr\|_{L^2}`$.
>
> - (2) Let $`\mathring A \in L^4(\mathbb R^2)`$, $`\nabla\mathring A \in H^{n-1}(\mathbb R^2)`$, $`\mathring{\vphantom{A}\Phi} \in X^n_{\mathring A}(\mathbb R^2)`$ and $`(a,u),(b,v) \in (H^n \times H^{n+1})(\mathbb R^2)`$, and let the weak derivatives $`\mathbf D_{\mathring A}^{(m)}\mathring{\vphantom{A}\Phi}`$, $`\mathbf D_{\mathring A+a}^{(m)}(\mathring{\vphantom{A}\Phi}+u)`$ and $`\mathbf D_{\mathring A+b}^{(m)}(\mathring{\vphantom{A}\Phi}+v)`$ exist for $`m \le n+1`$. Then
>
>   ```math
>   \bigl\| \mathbf D_{\mathring A+a}^{(n+1)}(\mathring{\vphantom{A}\Phi}+u)-\mathbf D_{\mathring A+b}^{(n+1)}(\mathring{\vphantom{A}\Phi}+v) \bigr\|_{L^2} \le C_n\bigl\| (a,u)-(b,v) \bigr\|_{H^n \times H^{n+1}}\,, \tag{B.13}
>   ```
>
>   where $`C_n`$ depends on $`\bigl\| \mathring A \bigr\|_{L^4}`$, $`\bigl\| \nabla\mathring A \bigr\|_{H^{n-1}}`$, $`\bigl\| \mathring{\vphantom{A}\Phi} \bigr\|_{X^n_{\mathring A}}`$, $`\bigl\| (a,u) \bigr\|_{H^n \times X^n}`$ and $`\bigl\| (b,v) \bigr\|_{H^n \times X^n}`$, for $`n = 0`$ also on $`\bigl\| b \bigr\|_{L^4}`$, and for $`n = 1`$ also on $`\bigl\| \mathbf D_{\mathring A}^{(2)}\mathring{\vphantom{A}\Phi} \bigr\|_{L^2}`$ and $`\bigl\| \nabla^{(2)}u \bigr\|_{L^2}`$.

*Lean proof.* [`HigherLipschitz.lean`](HigherLipschitz.lean).

- (1) `magnetic_lipschitz`,
- (2) `magnetic_lipschitz_affine`. ∎

<a id="sec-support"></a>

## 6. Supporting results

The main facts used in the proofs that are not in the paper are the following.

- (a) <a id="sup-rep"></a> **Smooth representatives.** If all weak derivatives of $`f`$ exist and are in $`L^2_{\mathrm{loc}}(\mathbb R^2)`$, then $`f`$ agrees almost everywhere with a smooth function. [`SmoothRep.lean`](SmoothRep.lean): `exists_contDiff_rep`.

- (b) <a id="sup-jet"></a> **Derivatives of a divergence-free field.** Let $`A \in L^4(\mathbb R^2)`$, $`\nabla A \in L^2(\mathbb R^2)`$, $`\partial^jA_j = 0`$ and $`F = \partial_1A_2-\partial_2A_1`$. If $`F \in H^N(\mathbb R^2)`$ with $`0 \le N \le \infty`$, then $`A`$ has weak derivatives up to order $`N+1`$, and $`\bigl\| \nabla\partial_KA \bigr\|_{L^2} \lesssim \bigl\| \partial_KF \bigr\|_{L^2}`$ for $`|K| \le N`$. [`ConnSmooth/Jet.lean`](ConnSmooth/Jet.lean): `exists_coulomb_jet`.

- (c) <a id="sup-four"></a> **The $`L^4`$ bound.** If $`A \in L^4(\mathbb R^2)`$ is divergence-free and its curl $`F`$ is in $`L^{\frac43}(\mathbb R^2)`$, then $`\bigl\| A \bigr\|_{L^4} \lesssim \bigl\| F \bigr\|_{L^{\frac43}}`$. [`ConnSmooth/L4.lean`](ConnSmooth/L4.lean): `eLpNorm_four_le_curl_of_div_free`.

- (d) <a id="sup-leibniz"></a> **Leibniz rule.** If $`f`$ is real-valued and the products $`\partial_Jf\,\mathbf D_{J'}\Phi`$ and $`A\,\partial_Jf\,\mathbf D_{J'}\Phi`$ that occur are locally integrable, then $`f\Phi`$ has covariant weak derivatives, given by the Leibniz rule. [`ProductJet.lean`](ProductJet.lean): `IsCovJet.leibniz`.

- (e) <a id="sup-change"></a> **Change of connection.** Let $`n \ge 2`$, $`B \in L^2_{\mathrm{loc}}(\mathbb R^2)`$, $`A-B \in L^4(\mathbb R^2)`$, $`\nabla(A-B) \in H^{n-2}(\mathbb R^2)`$ and $`\Phi \in H^n_B(\mathbb R^2)`$. Then $`\Phi \in H^n_A(\mathbb R^2)`$, and

  ```math
  \bigl\| \Phi \bigr\|_{H^n_A} \lesssim_n \bigl(1 + \bigl\| A-B \bigr\|_{L^4}^n + \bigl\| \nabla(A-B) \bigr\|_{H^{n-2}}^n\bigr)\bigl\| \Phi \bigr\|_{H^n_B}\,.
  ```

  This contains both parts of [Lemma B.8](#st-b-8). [`ChangeConnection.lean`](ChangeConnection.lean): `covJet_change`.

<a id="sec-changes"></a>

## 7. Differences from the paper

### 7.1. Statements that hold under weaker assumptions

1. <a id="it-range"></a> **Parameters of the examples.** The restriction $`0 \le \alpha \le \frac1{1000}`$ of the paper is not needed. [Proposition B.2](#st-b-2) and the first assertions in (2) and (3) of [Proposition B.3](#st-b-3) hold for all real $`\gamma`$.
2. <a id="it-order"></a> **The norm in (B.10).** The paper has $`\bigl\| A-B \bigr\|_{H^n}`$ in the upper bound. The norm of $`H^{n-1}`$ is enough on both sides.
3. <a id="it-const"></a> **The cases $`n = 0, 1`$ of [Proposition B.9](#st-b-9).** The paper assumes $`n \ge 2`$. The estimates (B.12) and (B.13) also hold for $`n = 0`$ and $`n = 1`$, with a constant that depends on one more quantity. For $`n = 0`$ this is $`\bigl\| B \bigr\|_{L^4}`$, because the other quantities do not control the term $`B(\Phi-\Psi)`$. For $`n = 1`$ it is $`\bigl\| \mathbf D_A^{(2)}\Phi \bigr\|_{L^2}`$: since $`A-B`$ is only in $`H^1`$ and not in $`L^\infty`$, the term $`(A-B)\cdot\mathbf D_A\Phi`$ is estimated in $`L^4 \cdot L^4`$.
4. <a id="it-top"></a> **The top order in [Proposition B.9](#st-b-9).** The derivatives of order $`n+1`$ of $`\Phi`$ and $`\Psi`$ need not be in $`L^2`$, except for $`\mathbf D_A^{(2)}\Phi`$ when $`n = 1`$; only their difference is estimated.

### 7.2. Arguments that differ from the paper

5. <a id="it-schematic"></a> **Meaning of (B.9).** The schematic formula in the paper is replaced by an exact one: a finite sum with coefficients that do not depend on $`A`$, $`B`$, $`\Phi`$, where the number of factors and the number of derivatives in each term are specified.
6. <a id="it-rep"></a> **Representatives.** The elements of $`\mathfrak E`$ are defined up to null sets, so [Proposition B.4](#st-b-4) and [Proposition B.5](#st-b-5) assert that there is a smooth representative.

### 7.3. What is not formalised

The remarks between the statements of Appendix B, which motivate them or explain the notation, are not formalised. No statement above depends on them.
