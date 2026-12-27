# Section 3 in Lean: a guide to the formalisation

This folder contains a Lean 4 formalisation, with complete proofs, of Section 3 (“Geometric Littlewood-Paley theory”) of *The Cauchy problem for Manton's Chern-Simons-Schrödinger equation*. The present document lists the statements that are proved, in the notation and with the numbering of the paper. In place of a proof, each statement has a link to the Lean file that proves it and the name of the corresponding theorem. The hypotheses that the paper leaves implicit are written out in full, and Section [9](#sec-changes) collects the places where a statement or a proof of the paper needs a change.

**Contents**

1. [How to use this folder](#sec-1)
2. [Conventions and definitions](#sec-conventions)
3. [Covariant energy and smoothing estimates](#sec-smoothing)
4. [Littlewood-Paley characterisation of the energy topology](#sec-topology)
5. [Weak distance functional](#sec-weak)
6. [Frequency envelopes](#sec-envelopes)
7. [Regularisation of initial data](#sec-regularise)
8. [Supporting results](#sec-support)
9. [Hidden assumptions and corrections](#sec-changes)

<a id="sec-1"></a>

## 1. How to use this folder

**Files.** All links are relative to the folder `css_gwp/Caloric`, which contains this document. The definitions are in [`Defs.lean`](Defs.lean), [`MetricDefs.lean`](MetricDefs.lean) and [`ExtDefs.lean`](ExtDefs.lean); those that Theorem 1.2 needs (finite-energy configurations and their metric) are in [`../Basic.lean`](../Basic.lean). Section 2 of the paper is formalised in the folder `css_gwp/Magnetic`, which has its own guide, [`../Magnetic/README.md`](../Magnetic/README.md).

| In the paper | Subject | Lean file |
| :-- | :-- | :-- |
| Lemma 3.1 | covariant equations of motion | [`Equations.lean`](Equations.lean) |
| Proposition 3.2 | smoothing and Strichartz estimates for $`\mathbf D\phi`$ | [`GradientSmoothing.lean`](GradientSmoothing.lean) |
|  | estimates for the Gauss tension field | [`GaussTension.lean`](GaussTension.lean) |
| Corollary 3.3 | charge density and $`L^\infty`$-bounds for $`\phi`$ | [`ScalarBounds.lean`](ScalarBounds.lean) |
| Proposition 3.4 | higher-order energy estimates | [`HigherEnergy.lean`](HigherEnergy.lean) |
| Lemma 3.6 | existence, data in Coulomb gauge | [`Existence.lean`](Existence.lean) |
|  | general data and uniqueness | [`Extension.lean`](Extension.lean) |
| Proposition 3.7 | equivalence of topologies | [`GeneralMetric.lean`](GeneralMetric.lean) |
| Proposition 3.8 | caloric extension map | [`ExtensionMap.lean`](ExtensionMap.lean) |
| Proposition 3.9, Lemma 3.10 | caloric trace map | [`TraceMap.lean`](TraceMap.lean) |
| Lemma 3.11 | almost orthogonality | [`Orthogonality.lean`](Orthogonality.lean) |
| Lemma 3.13 | weak distance | [`MetricEquivalence.lean`](MetricEquivalence.lean) |
| Lemma 3.14 | Gauss tension field difference | [`GaussDiff.lean`](GaussDiff.lean) |
| Lemma 3.15 | low-high interpolation | [`LowHigh.lean`](LowHigh.lean) |
| Proposition 3.16 | magnetic field difference | [`MagneticDiff.lean`](MagneticDiff.lean) |
| Proposition 3.16, Corollary 3.17 | magnetic potential difference | [`MagneticPotential.lean`](MagneticPotential.lean) |
| Proposition 3.19 | frequency envelopes | [`FrequencyEnvelope.lean`](FrequencyEnvelope.lean) |
| Lemmas 3.20, 3.22 | abstract envelopes | [`Envelope.lean`](Envelope.lean) |
| Propositions 3.21, 3.23 | envelope bounds, dyadic smoothing | [`DyadicSmoothing.lean`](DyadicSmoothing.lean) |
| Proposition 3.25, Corollary 3.26 | regularisation | [`GeneralRegularisation.lean`](GeneralRegularisation.lean) |

**Checking the proofs.** Run `lake build` in the main folder of the repository. This compiles every file of the project; the roots of these two parts are [`css_gwp/Magnetic.lean`](../Magnetic.lean) and [`css_gwp/Caloric.lean`](../Caloric.lean). The versions of Lean and Mathlib are fixed in `lean-toolchain` and `lakefile.toml`. All results live in the namespace `Magnetic`, except for the Schur test in Section [8](#sec-support), which is in `Magnetic.Ortho`. No proof uses `sorry`, and the only axioms are the three standard ones of Mathlib (`propext`, `Classical.choice`, `Quot.sound`); to confirm this for a given theorem, write for example `#print axioms Magnetic.covD_smoothing` in a file that imports `css_gwp.Caloric`.

<a id="sec-conventions"></a>

## 2. Conventions and definitions

The conventions of the guide to Section 2 remain in force. In particular, all norms take values in $`[0,\infty]`$, so an estimate with a finite right-hand side proves that the left-hand side is finite. The norm of $`\mathbf D^{(n)}\Phi`$ is the sum over all words of length $`n`$, the norm $`L^\infty_s`$ is a genuine supremum, and the indices $`1,2`$ of the paper are `0,1` in Lean. The final heat-time $`\underline s`$ is `S` in Lean.

**Finite-energy configurations.** An element $`(\overline A,\overline{\vphantom{A}\phi})`$ of $`\mathfrak E`$ is a term `X` of the structure `FEConfig`. It consists of $`\overline A \in L^4(\mathbb R^2)`$ and $`\overline{\vphantom{A}\phi}`$ together with the weak derivatives $`\nabla\overline A \in L^2`$, $`\overline{\mathbf D\phi} \in L^2`$ and $`\nabla\overline{\boxed{\scriptstyle\mathrm{G}}} \in L^2`$, and satisfies $`1 - |\overline{\vphantom{A}\phi}|^2 \in L^2`$ and $`\overline{\boxed{\scriptstyle\mathrm{G}}} \in L^\infty`$. As in the paper, $`\boxed{\scriptstyle\mathrm{G}} = \frac12(1-|\phi|^2) - F_{12}`$. The abelian Higgs energy with coupling constant $`\lambda`$ is

```math
\mathcal E_{\mathrm{AH}}[A,\phi] = \tfrac12\int_{\mathbb R^2}|\mathbf D\phi|^2 + |F_{12}|^2 + \tfrac\lambda4\,(1-|\phi|^2)^2\,dx\,, \qquad \texttt{FEConfig.higgsEnergy}\,.
```

We assume $`\lambda \gt 0`$ throughout. The neighbourhood $`\mathfrak E(\underline s)`$ is defined by the condition

```math
1 + \mathcal E_{\mathrm{AH}}[A,\phi] + \bigl\| \nabla\boxed{\scriptstyle\mathrm{G}} \bigr\|_{L^2_x}^2 \lt \varepsilon\,\underline s^{-1}\,, \qquad \texttt{MemE ε lam S X}\,.
```

The formal statements hold with $`\varepsilon = \frac12`$, for every number of derivatives. The neighbourhoods $`\mathfrak E(\underline s)`$ cover $`\mathfrak E`$ (`FEConfig.exists_memE`, in [`Energy.lean`](Energy.lean)).

**Solutions of the covariant heat equation.** In caloric gauge the curl-free part of $`A`$ does not depend on $`s`$. It is therefore not smoothed, and a solution with general data in $`\mathfrak E`$ is not smooth for $`s \gt 0`$. It becomes smooth after a gauge transformation that does not depend on $`s`$. For this reason there are two notions of a solution.

- (a) <a id="def-flow"></a> A *smooth caloric flow* on $`(0,\underline s)`$ with data $`(\overline A,\overline{\vphantom{A}\phi}) \in \mathfrak E`$, `IsCaloricFlow`, is a smooth solution $`(A,\phi)`$ of

  ```math
  (\mathbf D_s - \mathbf D^\ell\mathbf D_\ell)\phi = 0\,, \qquad F_{sj} = \partial^\ell F_{\ell j}\,, \qquad A_s = 0
  ```

  on the open slab $`(0,\underline s)\times\mathbb R^2`$ such that $`F_{12} \in L^2_{s,x}`$ and $`\mathbf D\phi \in L^\infty_sL^2_x`$, and such that $`A(s) \to \overline A`$ in $`L^1_{\mathrm{loc}}(\mathbb R^2)`$ and $`\phi(s) \to \overline{\vphantom{A}\phi}`$, $`F_{12}(s) \to \overline F_{12}`$, $`\mathbf D\phi(s) \to \overline{\mathbf D\phi}`$ in $`L^2_{\mathrm{loc}}(\mathbb R^2)`$ as $`s \to 0^+`$.

- (b) <a id="def-ext"></a> An $`\mathfrak E`$-*caloric extension* to $`[0,\underline s]`$ of a configuration in $`\mathfrak E`$, `CaloricExt`, is<a id="eq-general-ext"></a>

  ```math
  A(s) = B(s) + \nabla\chi\,, \qquad \phi(s) = e^{i\chi}\psi(s)\,, \tag{2.1}
  ```

  where $`\chi`$ is a function on $`\mathbb R^2`$ with $`\nabla\chi \in L^4 \cap \dot H^1`$ (`Gauge`), and $`(B,\psi)`$ is a smooth caloric flow with data in $`\mathfrak E(\underline s)`$ on an interval $`(0,T)`$ with $`T \gt \underline s`$ (`IsSmoothExt`). The covariant derivatives of $`\phi`$ are $`\mathbf D_J\phi = e^{i\chi}\mathbf D_J\psi`$ (`CaloricExt.jet`).

We call $`(B,\psi)`$ a *smooth representative* of $`(A,\phi)`$. By [Lemma 3.6](#st-3-6) below, every configuration in $`\mathfrak E(\underline s)`$ has exactly one $`\mathfrak E`$-caloric extension. The norms of $`\mathbf D^{(n)}\phi`$, $`F_{12}`$ and $`\boxed{\scriptstyle\mathrm{G}}`$ are the same for $`(A,\phi)`$ and for $`(B,\psi)`$. Results about these norms are stated in Lean for smooth caloric flows, and they apply to every $`\mathfrak E`$-caloric extension through its smooth representative. Differences of two extensions are not gauge-invariant, and the results about them are stated in Lean for [(2.1)](#eq-general-ext). The exceptions are the results that involve $`\mathrm{dist}_{\mathscr{E}^0}`$, see [Definition 3.12](#st-3-12), and the estimate (3.31), which are stated for smooth representatives only.

**Notation for differences.** For two extensions, $`\delta\mathbf D_J\phi = \mathbf D_J\phi - \mathbf D'_J\phi'`$. The norm $`\|s^\alpha\delta(s^{\frac12}\mathbf D)^{(n)}\phi\|_{L^p_x}`$ is `CaloricExt.parDiff`, and `parNormDiff` for smooth representatives. A bar denotes the value at $`s = 0`$ and an underline the value at $`s = \underline s`$. The norm of $`L^2+L^\infty`$ is `normL2Linf`, and

```math
\bigl\| \delta\overline A \bigr\|_{\dot H^1\cap L^4} = \bigl\| \delta\overline A \bigr\|_{L^4_x} + \bigl\| \nabla\delta\overline A \bigr\|_{L^2_x}\,, \qquad \texttt{distA}\,.
```

**Constants.** The symbol $`\lesssim_{a,b}`$ means that there is a constant $`C`$ depending only on $`a,b`$; in Lean it is quantified before all other objects.

<a id="sec-smoothing"></a>

## 3. Covariant energy and smoothing estimates

> <a id="st-3-1"></a>**Lemma 3.1 (Covariant equations of motion).** Let $`(A,\phi)`$ be a smooth solution of $`(\mathbf D_s - \mathbf D^\ell\mathbf D_\ell)\phi = 0`$ and $`F_{sj} = \partial^\ell F_{\ell j}`$ on $`(0,\underline s)\times\mathbb R^2`$. Then
>
> ```math
> \begin{align*}
> (\mathbf D_s - \mathbf D^\ell\mathbf D_\ell)\,\mathbf D_j\phi &= -2i\,F_{j\ell}\,\mathbf D^\ell\phi\,, \tag{3.1}\\
> (\mathbf D_s - \mathbf D^\ell\mathbf D_\ell)\,\mathbf D_i\mathbf D_j\phi &= -2i\,\bigl(F_{i\ell}\,\mathbf D^\ell\mathbf D_j\phi + F_{j\ell}\,\mathbf D_i\mathbf D^\ell\phi + \partial_iF_{j\ell}\,\mathbf D^\ell\phi\bigr)\,, \tag{3.2}\\
> (\partial_s - \Delta)\,\tfrac12(1-|\phi|^2) &= |\mathbf D\phi|^2\,, \tag{3.3}\\
> (\partial_s - \Delta)\boxed{\scriptstyle\mathrm{G}} &= |\mathbf D\phi|^2\,. \tag{3.4}
> \end{align*}
> ```

*Lean proof.* [`Equations.lean`](Equations.lean).

- (3.1) `parOp_covD`,
- (3.2) `parOp_covD_covD`,
- (3.3) `heat_chargeField`, which does not use the equation for $`A`$,
- (3.4) `heat_gaussField`.

No gauge condition is used. In caloric gauge, the resulting equations for $`\partial_s\phi`$, $`\partial_s\mathbf D_j\phi`$ and $`\partial_sA_j`$ are in [`Evolution.lean`](Evolution.lean). ∎

> <a id="st-3-2"></a>**Proposition 3.2.** Let $`(A,\phi)`$ be a smooth caloric flow on $`(0,\underline s)`$ with $`\|\overline F_{12}\|_{L^2_x} \le \underline s^{-\frac12}`$; this holds if $`(\overline A,\overline{\vphantom{A}\phi}) \in \mathfrak E(\underline s)`$. Let $`n \in \mathbb N_0`$ and $`2 \le p \le \infty`$. Then
>
> ```math
> \begin{align*}
> \bigl\| s^{\frac12-\frac1p}(s^{\frac12}\mathbf D)^{(n)}\mathbf D\phi \bigr\|_{L^\infty_sL^p_x} + \bigl\| s^{\frac12-\frac1p}(s^{\frac12}\mathbf D)^{(n+1)}\mathbf D\phi \bigr\|_{L^{2}_{\frac{ds}{s}} L^p_x} &\lesssim_n \bigl\| \overline{\mathbf D\phi} \bigr\|_{L^2_x}\,, \tag{3.5}\\
> \bigl\| s^{\frac12-\frac1p}\mathbf D\phi \bigr\|_{L^{2}_{\frac{ds}{s}} L^p_x} &\lesssim_p \bigl\| \overline{\mathbf D\phi} \bigr\|_{L^2_x}\,, \qquad p \ne 2\,, \tag{3.6}\\
> \bigl\| s^{\frac12-\frac1p}(s^{\frac12}\nabla)^{(n)}\nabla\boxed{\scriptstyle\mathrm{G}} \bigr\|_{L^\infty_sL^p_x} + \bigl\| s^{\frac12-\frac1p}(s^{\frac12}\nabla)^{(n+1)}\nabla\boxed{\scriptstyle\mathrm{G}} \bigr\|_{L^{2}_{\frac{ds}{s}} L^p_x} &\lesssim_n \bigl\| \nabla\overline{\boxed{\scriptstyle\mathrm{G}}} \bigr\|_{L^2_x} + \bigl\| \overline{\mathbf D\phi} \bigr\|_{L^2_x}^2\,, \tag{3.7}\\
> \bigl\| \boxed{\scriptstyle\mathrm{G}} \bigr\|_{L^\infty_{s,x}} &\le \bigl\| \overline{\boxed{\scriptstyle\mathrm{G}}} \bigr\|_{L^\infty_x} + C\,\bigl\| \overline{\mathbf D\phi} \bigr\|_{L^2_x}^2\,. \tag{3.8}
> \end{align*}
> ```
>
> Moreover, $`\boxed{\scriptstyle\mathrm{G}}(s) = e^{s\Delta}\overline{\boxed{\scriptstyle\mathrm{G}}} + \int_0^se^{(s-s')\Delta}|\mathbf D\phi(s')|^2\,ds'`$.

*Lean proof.* [`GradientSmoothing.lean`](GradientSmoothing.lean) and [`GaussTension.lean`](GaussTension.lean).

- (3.5) `covD_smoothing`, in [`GradientSmoothing.lean`](GradientSmoothing.lean),
- (3.6) `covD_strichartz`, in [`GradientSmoothing.lean`](GradientSmoothing.lean),
- (3.7) `gauss_smoothing`, in [`GaussTension.lean`](GaussTension.lean),
- (3.8) `gauss_Linfty`, in [`GaussTension/Duhamel.lean`](GaussTension/Duhamel.lean).

The last formula is `gaussField_eq_duhamel`, in [`GaussTension/Duhamel.lean`](GaussTension/Duhamel.lean). The bound for $`\overline F_{12}`$ on $`\mathfrak E(\underline s)`$ is part of `MemE.bounds`, in [`Energy.lean`](Energy.lean). The constants in (3.5) and (3.7) do not depend on $`p`$. ∎

> <a id="st-3-3"></a>**Corollary 3.3.** Let $`(A,\phi)`$ be a smooth caloric flow on $`(0,\underline s)`$ with $`(\overline A,\overline{\vphantom{A}\phi}) \in \mathfrak E(\underline s)`$. Then
>
> ```math
> \begin{align*}
> \bigl\| 1-|\phi|^2 \bigr\|_{L^\infty_sL^2_x} &\lesssim \bigl\| 1-|\overline{\vphantom{A}\phi}|^2 \bigr\|_{L^2_x} + \bigl\| \overline{\mathbf D\phi} \bigr\|_{L^2_x}\,, \tag{3.9}\\
> \bigl\| \phi(s_1) \bigr\|_{L^\infty_x} &\le \bigl\| \phi(s_2) \bigr\|_{L^\infty_x} + C\log^{\frac12}\Bigl(\frac{s_2}{s_1}\Bigr)\bigl\| \overline{\mathbf D\phi} \bigr\|_{L^2_x}\,, \qquad 0 \lt s_1 \le s_2 \lt \underline s\,, \tag{3.10}\\
> \bigl\| \phi(s) \bigr\|_{L^\infty_x} &\lesssim_\lambda \underline s^{-\frac12}\Bigl(1+\log^{\frac12}\Bigl(\frac{\underline s}s\Bigr)\Bigr)\,, \qquad 0 \lt s \lt \underline s\,, \tag{3.11}\\
> \bigl\| s^\gamma\phi \bigr\|_{L^\infty_{s,x}} &\lesssim_{\lambda,\gamma} \underline s^{\gamma-\frac12}\,, \qquad \gamma \gt 0\,. \tag{3.12}
> \end{align*}
> ```

*Lean proof.* [`ScalarBounds.lean`](ScalarBounds.lean) and [`ScalarBounds/Charge.lean`](ScalarBounds/Charge.lean).

- (3.9) `charge_bound`, in [`ScalarBounds/Charge.lean`](ScalarBounds/Charge.lean),
- (3.10) `brezis_gallouet`, which only needs $`\|\overline F_{12}\|_{L^2_x} \le \underline s^{-\frac12}`$,
- (3.11) `scalar_Linfty`,
- (3.12) `scalar_weighted_Linfty`.

The last three are in [`ScalarBounds.lean`](ScalarBounds.lean). For the dependence on $`\lambda`$ see Section [9](#sec-changes), item [2](#it-lambda). ∎

> <a id="st-3-4"></a>**Proposition 3.4 (Higher-order energy estimates).** Let $`(A,\phi)`$ be a smooth caloric flow on $`(0,\underline s)`$ with $`(\overline A,\overline{\vphantom{A}\phi}) \in \mathfrak E(\underline s)`$, and let $`n \ge 1`$. Suppose that as $`s \to 0^+`$
>
> ```math
> \mathbf D^{(n)}\mathbf D\phi(s) \to \overline{\mathbf D}{}^{(n)}\overline{\mathbf D\phi}\,, \qquad \nabla^{(n)}F_{12}(s) \to \nabla^{(n)}\overline F_{12} \qquad \text{in } L^2_{\mathrm{loc}}(\mathbb R^2)\,,
> ```
>
> and that $`\mathbf D^{(n)}\mathbf D\phi \in L^\infty_sL^2_x`$ and $`\nabla^{(n)}F_{12} \in L^2_{s,x}`$. Then
>
> ```math
> \bigl\| \mathbf D^{(n)}\mathbf D\phi \bigr\|_{L^\infty_sL^2_x} + \bigl\| (s^{\frac12}\mathbf D)\mathbf D^{(n)}\mathbf D\phi \bigr\|_{L^{2}_{\frac{ds}{s}} L^2_x} \lesssim_n \bigl\| \overline{\mathbf D}{}^{(n)}\overline{\mathbf D\phi} \bigr\|_{L^2_x} + \bigl\| \nabla^{(n)}\overline F_{12} \bigr\|_{L^2_x}\,. \tag{3.13}
> ```
>
> If in addition $`\nabla^{(n)}\nabla\boxed{\scriptstyle\mathrm{G}}(s) \to \nabla^{(n)}\nabla\overline{\boxed{\scriptstyle\mathrm{G}}}`$ in $`L^2_{\mathrm{loc}}(\mathbb R^2)`$ and $`\nabla^{(n)}\nabla\boxed{\scriptstyle\mathrm{G}} \in L^2_{s,x}`$, then
>
> ```math
> \bigl\| \nabla^{(n)}\nabla\boxed{\scriptstyle\mathrm{G}} \bigr\|_{L^\infty_sL^2_x} \lesssim_n \bigl\| \nabla^{(n)}\nabla\overline{\boxed{\scriptstyle\mathrm{G}}} \bigr\|_{L^2_x} + \bigl\| \overline{\mathbf D\phi} \bigr\|_{L^2_x}\Bigl(\bigl\| \overline{\mathbf D}{}^{(n)}\overline{\mathbf D\phi} \bigr\|_{L^2_x} + \bigl\| \nabla^{(n)}\overline F_{12} \bigr\|_{L^2_x}\Bigr)\,. \tag{3.14}
> ```

*Lean proof.* [`HigherEnergy.lean`](HigherEnergy.lean).

- (3.13) `covD_higher_energy`,
- (3.14) `gauss_higher_energy`.

The additional hypotheses are the meaning of “sufficiently regular”, see Section [9](#sec-changes), item [5](#it-regular). ∎

<a id="sec-topology"></a>

## 4. Littlewood-Paley characterisation of the energy topology

The metric on finite-energy configurations is

```math
\mathrm{dist}_{\mathfrak E} = \bigl\| \delta\mathbf D\phi \bigr\|_{L^2} + \bigl\| \delta\boxed{\scriptstyle\mathrm{G}} \bigr\|_{H^1} + \bigl\| \delta A \bigr\|_{L^4\cap\dot H^1} + \bigl\| \delta\phi \bigr\|_{L^2+L^\infty}\,, \qquad \texttt{distE}\,.
```

> <a id="st-3-5"></a>**Definition 3.5.** The metric on $`\mathfrak E`$-caloric extensions is
>
> ```math
> \begin{align*}
> \mathrm{dist}_{\mathscr{E}^1([0,\underline s])} ={}& \bigl\| s^{-\frac12}\delta(s^{\frac12}\mathbf D)^{(\le N)}(s\mathbf D^{(2)})\phi \bigr\|_{L^{2}_{\frac{ds}{s}} L^2_x} + \bigl\| \delta\overline{\boxed{\scriptstyle\mathrm{G}}} \bigr\|_{H^1_x}\\
> &+ \bigl\| \delta\underline{\mathbf D}{}^{(\le M)}\underline{\mathbf D\phi} \bigr\|_{L^2_x} + \bigl\| \delta\overline A \bigr\|_{\dot H^1\cap L^4} + \bigl\| \delta\underline{\phi} \bigr\|_{L^\infty_x}\,, \qquad N = 2026\,,\ M = 100\,.
> \end{align*}
> ```

*Lean proof.* [`ExtDefs.lean`](ExtDefs.lean) and [`MetricDefs.lean`](MetricDefs.lean). This is `CaloricExt.dist1`, in [`ExtDefs.lean`](ExtDefs.lean), and `distE1`, in [`MetricDefs.lean`](MetricDefs.lean), for smooth representatives. In Lean, $`N`$ and $`M`$ are parameters, and the results below hold for all values in the stated range. ∎

> <a id="st-3-6"></a>**Lemma 3.6 (Well-posedness of the covariant heat equation).**
>
> - (a) (Existence). For every $`(\overline A,\overline{\vphantom{A}\phi}) \in \mathfrak E`$ there are $`\chi`$ with $`\nabla\chi \in L^4\cap\dot H^1`$ and $`(B,\psi)`$, which is a smooth caloric flow on $`(0,\underline s)`$ for every $`\underline s \gt 0`$, such that $`A(s) = B(s) + \nabla\chi`$, $`\phi(s) = e^{i\chi}\psi(s)`$ has data $`(\overline A,\overline{\vphantom{A}\phi})`$. The data of $`(B,\psi)`$ satisfy the Coulomb gauge, and $`B(s) = e^{s\Delta}\overline B`$. If $`(\overline A,\overline{\vphantom{A}\phi})`$ satisfies the Coulomb gauge, one can take $`\chi = 0`$.
>
> - (b) (Uniqueness). Two solutions of the form [(2.1)](#eq-general-ext) with the same data agree: for every $`s \gt 0`$ in the common interval, $`A(s) = A'(s)`$ and $`\mathbf D_J\phi(s) = \mathbf D'_J\phi'(s)`$ almost everywhere, for all words $`J`$. Two smooth caloric flows with the same data agree everywhere.
>
> - (c) (Equations). An $`\mathfrak E`$-caloric extension satisfies, in the sense of distributions on $`(0,\underline s)\times\mathbb R^2`$,
>
>   ```math
>   \partial_s\phi = \mathbf D^\ell\mathbf D_\ell\phi\,, \qquad \partial_sA_j = \partial^\ell F_{\ell j}\,.
>   ```

*Lean proof.* Five files, named below.

- (a) `exists_global_extension`, in [`Extension/Existence.lean`](Extension/Existence.lean); for data in Coulomb gauge, `exists_isCaloricFlow`, in [`Existence.lean`](Existence.lean),
- (b) `IsGaugeTransform.flow_unique` and `CaloricExt.unique`, in [`Extension.lean`](Extension.lean); for smooth caloric flows, `IsCaloricFlow.unique`, in [`Uniqueness.lean`](Uniqueness.lean),
- (c) `CaloricExt.weak_equations`, in [`Extension/Equations.lean`](Extension/Equations.lean). It also says that $`\mathbf D_J\phi(s)`$ and $`F_{12}(s)`$ are the weak covariant derivatives and the weak curl.

For the class in which solutions are unique and for the proof of existence see Section [9](#sec-changes), items [3](#it-solution) and [7](#it-lwp). ∎

> <a id="st-3-7"></a>**Proposition 3.7 (Equivalence of topologies).** The map $`\mathscr{E}^1([0,\underline s]) \to \mathfrak E(\underline s)`$, $`(A,\phi) \mapsto (\overline A,\overline{\vphantom{A}\phi})`$, is a bijection. Let $`K \lt \infty`$. If $`\|\overline A_k\|_{L^4_x}, \|\overline A{}'_k\|_{L^4_x} \le K`$ for $`k = 1,2`$, then
>
> ```math
> \mathrm{dist}_{\mathscr{E}^1([0,\underline s])}\bigl((A,\phi),(A',\phi')\bigr) \lesssim_{\lambda,\underline s,K,N,M} \mathrm{dist}_{\mathfrak E}\bigl((\overline A,\overline{\vphantom{A}\phi}),(\overline A{}',\overline{\vphantom{A}\phi}{}')\bigr)\,.
> ```
>
> If $`N \ge 2`$, then without a condition on $`\overline A, \overline A{}'`$
>
> ```math
> \mathrm{dist}_{\mathfrak E}\bigl((\overline A,\overline{\vphantom{A}\phi}),(\overline A{}',\overline{\vphantom{A}\phi}{}')\bigr) \lesssim_{\lambda,\underline s,N,M} \mathrm{dist}_{\mathscr{E}^1([0,\underline s])}\bigl((A,\phi),(A',\phi')\bigr)\,.
> ```

*Lean proof.* Four files, named below.

- (i) The map is well defined by `CaloricExt.memE`, in [`GeneralRegularisation.lean`](GeneralRegularisation.lean),
- (ii) it is surjective by `exists_caloricExt`, in [`Extension/Existence.lean`](Extension/Existence.lean), and injective by `CaloricExt.unique`, in [`Extension.lean`](Extension.lean),
- (iii) the first estimate is `CaloricExt.dist1_le_distE`, in [`GeneralMetric.lean`](GeneralMetric.lean),
- (iv) the second estimate is `CaloricExt.distE_le_dist1`, in [`GeneralMetric.lean`](GeneralMetric.lean).

For smooth representatives, the estimates in (iii) and (iv) are `distE1_le_distE` and `distE_le_distE1` in the file [`MetricEquivalence.lean`](MetricEquivalence.lean). ∎

> <a id="st-3-8"></a>**Proposition 3.8 (Lipschitz continuity of caloric extension map).** Let $`(A,\phi),(A',\phi')`$ be $`\mathfrak E`$-caloric extensions to $`[0,\underline s]`$ with $`\|\overline A_k\|_{L^4_x}, \|\overline A{}'_k\|_{L^4_x} \le K`$ for $`k = 1,2`$, and let $`n \in \mathbb N_0`$. Then
>
> ```math
> \begin{align*}
> \bigl\| \delta\underline{\phi} \bigr\|_{L^\infty_x} &\lesssim_{\lambda,\underline s,K} \bigl\| \delta\overline{\vphantom{A}\phi} \bigr\|_{(L^2+L^\infty)_x} + \bigl\| \delta\overline A \bigr\|_{(\dot H^1\cap L^4)_x}\,, \tag{3.15}\\
> \bigl\| \delta(s^{\frac12}\mathbf D)^{(n)}\mathbf D\phi \bigr\|_{L^\infty_sL^2_x} + \bigl\| \delta(s^{\frac12}\mathbf D)^{(n+1)}\mathbf D\phi \bigr\|_{L^{2}_{\frac{ds}{s}} L^2_x} &\lesssim_{\lambda,\underline s,K,n} \bigl\| \delta\overline{\mathbf D\phi} \bigr\|_{L^2_x} + \bigl\| \delta\overline A \bigr\|_{(\dot H^1\cap L^4)_x}\,. \tag{3.16}
> \end{align*}
> ```

*Lean proof.* [`GeneralMetric.lean`](GeneralMetric.lean); for smooth representatives, the folder `ExtensionMap`.

- (3.15) `CaloricExt.phi_extend`; for smooth representatives, `phi_extend`, in [`ExtensionMap/PhiExtend.lean`](ExtensionMap/PhiExtend.lean),
- (3.16) `CaloricExt.heat_lip`; for smooth representatives, `heat_lip`, in [`ExtensionMap/HeatLip.lean`](ExtensionMap/HeatLip.lean).

The general statements follow from the ones for smooth representatives by smoothing the gauge function $`\chi`$; see Section [8](#sec-support), item [(a)](#sup-gauge). ∎

> <a id="st-3-9"></a>**Proposition 3.9 (Lipschitz continuity of caloric trace map).** Let $`(A,\phi),(A',\phi')`$ be $`\mathfrak E`$-caloric extensions to $`[0,\underline s]`$. Then
>
> ```math
> \begin{align*}
> \bigl\| \delta\overline{\vphantom{A}\phi} \bigr\|_{L^2+L^\infty} &\lesssim \bigl\| \delta\underline{\phi} \bigr\|_{L^\infty_x} + \bigl\| s^{-\frac12}\delta(s\mathbf D^{(2)})\phi \bigr\|_{L^{2}_{\frac{ds}{s}} L^2_x}\,, \tag{3.17}\\
> \bigl\| \delta\overline{\mathbf D\phi} \bigr\|_{L^2_x} &\lesssim_{\lambda,\underline s} \bigl\| \delta\overline A \bigr\|_{(\dot H^1\cap L^4)_x} + \bigl\| \delta\underline{\mathbf D\phi} \bigr\|_{L^2_x} + \bigl\| s^{-\frac12}\delta(s^{\frac12}\mathbf D)^{(\le 2)}(s\mathbf D^{(2)})\phi \bigr\|_{L^{2}_{\frac{ds}{s}} L^2_x}\,. \tag{3.18}
> \end{align*}
> ```

*Lean proof.* [`GeneralMetric.lean`](GeneralMetric.lean); for smooth representatives, the files named below.

- (3.17) `CaloricExt.phi_trace`; for smooth representatives, `phi_trace`, in [`TraceMap/Basic.lean`](TraceMap/Basic.lean),
- (3.18) `CaloricExt.covD_diff_trace`; for smooth representatives, `covD_diff_trace`, in [`TraceMap.lean`](TraceMap.lean).

In `phi_trace`, the constant is $`1`$ and the last norm carries a factor $`\underline s^{\frac12}`$, which is less than $`1`$ on $`\mathfrak E(\underline s)`$. ∎

> <a id="st-3-10"></a>**Lemma 3.10.** Let $`(A,\phi),(A',\phi')`$ be $`\mathfrak E`$-caloric extensions to $`[0,\underline s]`$. Then for $`0 \lt s' \le \underline s`$
>
> ```math
> \begin{align*}
> \bigl\| \delta\mathbf D\phi(s') \bigr\|_{L^2_x} &\lesssim \bigl\| \delta\underline{\mathbf D\phi} \bigr\|_{L^2_x} + \sup_{s'\le\sigma\lt \underline s}\Bigl\|\int_\sigma^{\underline s}\delta(\mathbf D^\ell\mathbf D_\ell\mathbf D\phi)\,ds\Bigr\|_{L^2_x} + \bigl\| \delta\overline F_{12} \bigr\|_{L^2_x}\,, \tag{3.19}\\
> \bigl\| \delta\mathbf D\phi(s') \bigr\|_{L^2_x} &\lesssim \bigl\| \delta\underline{\mathbf D\phi} \bigr\|_{L^2_x} + \log^{\frac12}\Bigl(\frac{\underline s}{s'}\Bigr)\bigl\| s^{-\frac12}\delta(s^{\frac12}\mathbf D)(s\mathbf D^{(2)})\phi \bigr\|_{L^{2}_{\frac{ds}{s}} L^2_x([s',\underline s])} + \bigl\| \delta\overline F_{12} \bigr\|_{L^2_x}\,. \tag{3.20}
> \end{align*}
> ```

*Lean proof.* [`GeneralMetric/Auxiliary.lean`](GeneralMetric/Auxiliary.lean) and [`TraceMap/Gradient.lean`](TraceMap/Gradient.lean).

- (3.19) `CaloricExt.covD_diff_le`; for smooth representatives, `covD_diff_le`,
- (3.20) `CaloricExt.covD_diff_log`; for smooth representatives, `covD_diff_log`.

The general statements are in [`GeneralMetric/Auxiliary.lean`](GeneralMetric/Auxiliary.lean), the ones for smooth representatives in [`TraceMap/Gradient.lean`](TraceMap/Gradient.lean). The paper also allows $`s' = 0`$. This case follows from (3.19) by letting $`s' \to 0`$, and it is used in this form in the proof of (3.18). ∎

> <a id="st-3-11"></a>**Lemma 3.11 (Almost orthogonality lemma).** Let $`A`$ be a smooth solution of the Yang-Mills heat flow in caloric gauge on $`(0,\underline s)\times\mathbb R^2`$, with $`F_{12} \in L^2_{s,x}`$, $`F_{12}(s) \to \overline F_{12}`$ in $`L^2_{\mathrm{loc}}(\mathbb R^2)`$ and $`\|\overline F_{12}\|_{L^2_x} \le \underline s^{-\frac12}`$. Let $`\mathsf U,\mathsf V`$ be $`C^1`$ on $`(0,\underline s)\times\mathbb R^2`$, let $`0 \le s_1 \le s_2 \le \underline s`$ and let $`j \in \{1,2\}`$. Then
>
> ```math
> \int_{s_1}^{s_2}\int_{s''}^{s_2}\Bigl|\bigl\langle\mathsf U(s'),({s''}^{\frac12}\mathbf D_j)\mathsf V(s'')\bigr\rangle_{L^2_x}\Bigr|\,\frac{ds'}{s'}\frac{ds''}{s''} \lesssim \bigl\| (s^{\frac12}\mathbf D)^{(\le 1)}\mathsf U \bigr\|_{L^{2}_{\frac{ds}{s}} L^2_x([s_1,s_2])}\,\bigl\| \mathsf V \bigr\|_{L^{2}_{\frac{ds}{s}} L^2_x([s_1,s_2])}\,.
> ```

*Lean proof.* [`Orthogonality.lean`](Orthogonality.lean). This is `almost_orthogonality`. The absolute value inside the integral and the subinterval $`[s_1,s_2]`$ are used in the proofs of (3.18) and [Proposition 3.25](#st-3-25). If the pairing in $`x`$ is not absolutely convergent for some $`s',s''`$, then Lean assigns to it the value $`0`$. In all applications it is absolutely convergent. ∎

<a id="sec-weak"></a>

## 5. Weak distance functional

> <a id="st-3-12"></a>**Definition 3.12.** For smooth representatives $`(A,\phi),(A',\phi')`$,
>
> ```math
> \begin{align*}
> \mathrm{dist}_{\mathscr{E}^0([0,\underline s])} ={}& \bigl\| \delta(s^{\frac12}\mathbf D)^{(\le N+1)}(s^{\frac12}\mathbf D)\phi \bigr\|_{L^{2}_{\frac{ds}{s}} L^2_x} + \bigl\| \delta\overline{\boxed{\scriptstyle\mathrm{G}}} \bigr\|_{L^2_x} + \bigl\| \delta\underline{\mathbf D}{}^{(\le M)}\underline{\mathbf D\phi} \bigr\|_{L^2_x}\\
> &+ \bigl\| \delta\underline A \bigr\|_{L^4_x} + \bigl\| \nabla\delta\underline A \bigr\|_{H^M_x} + \bigl\| \delta\underline{\phi} \bigr\|_{L^\infty_x}\,, \qquad N = 2026\,,\ M = 100\,.
> \end{align*}
> ```

*Lean proof.* [`MetricDefs.lean`](MetricDefs.lean). This is `distE0`. The paper takes the square root of the sum of the squares, which is equivalent. As the paper points out, the norm of $`\nabla\delta\underline A`$ in $`H^M_x`$ need not make sense for a general $`\mathfrak E`$-caloric extension, because the curl-free part of $`A`$ is not smoothed. All results that involve $`\mathrm{dist}_{\mathscr{E}^0}`$ are therefore stated for smooth representatives, that is, with $`\chi = 0`$ in [(2.1)](#eq-general-ext). By [Lemma 3.6](#st-3-6) this includes all data in $`\mathfrak E(\underline s)`$ that satisfy the Coulomb gauge. ∎

> <a id="st-3-13"></a>**Lemma 3.13 (Weakness of $`\mathscr{E}^0`$-topology).** Let $`(A,\phi),(A',\phi')`$ be smooth representatives whose data satisfy the Coulomb gauge, and let $`N \ge 1`$. Then
>
> ```math
> \mathrm{dist}_{\mathscr{E}^0([0,\underline s])}\bigl((A,\phi),(A',\phi')\bigr) \lesssim_{\lambda,\underline s,N,M} \mathrm{dist}_{\mathscr{E}^1([0,\underline s])}\bigl((A,\phi),(A',\phi')\bigr)\,.
> ```

*Lean proof.* [`MetricEquivalence.lean`](MetricEquivalence.lean). This is `distE0_le_distE1`. ∎

> <a id="st-3-14"></a>**Lemma 3.14 (Gauss tension field difference bound).** Let $`(A,\phi),(A',\phi')`$ be $`\mathfrak E`$-caloric extensions to $`[0,\underline s]`$. Then
>
> ```math
> \bigl\| \delta\boxed{\scriptstyle\mathrm{G}} \bigr\|_{L^\infty_sL^2_x} + \bigl\| (s^{\frac12}\nabla)\delta\boxed{\scriptstyle\mathrm{G}} \bigr\|_{L^{2}_{\frac{ds}{s}} L^2_x} \lesssim \bigl\| \delta\overline{\boxed{\scriptstyle\mathrm{G}}} \bigr\|_{L^2_x} + \Bigl(\bigl\| \overline{\mathbf D\phi} \bigr\|_{L^2_x} + \bigl\| \overline{\mathbf D\phi}{}' \bigr\|_{L^2_x}\Bigr)\bigl\| \delta(s^{\frac12}\mathbf D)\phi \bigr\|_{L^{2}_{\frac{ds}{s}} L^2_x}\,. \tag{3.21}
> ```

*Lean proof.* [`GeneralMetric/Auxiliary.lean`](GeneralMetric/Auxiliary.lean) and [`GaussDiff.lean`](GaussDiff.lean). This is `CaloricExt.gauss_diff`, in [`GeneralMetric/Auxiliary.lean`](GeneralMetric/Auxiliary.lean). For smooth representatives it is `gauss_diff`, in [`GaussDiff.lean`](GaussDiff.lean). ∎

> <a id="st-3-15"></a>**Lemma 3.15 (Low-high interpolation lemma).** Let $`\mathtt f : (0,\underline s) \to [0,\infty]`$ be measurable, let $`\gamma \gt 0`$ and $`1 \le p \le q \le \infty`$. Then for all $`0 \lt s_* \lt \underline s`$
>
> ```math
> \bigl\| \mathtt f(s) \bigr\|_{L^{p}_{\frac{ds}{s}}} \le C_\gamma\,s_*^\gamma\,\bigl\| s^{-\gamma}\mathtt f(s) \bigr\|_{L^\infty_s([0,s_*])} + \log^{\frac1p-\frac1q}\Bigl(\frac{\underline s}{s_*}\Bigr)\bigl\| \mathtt f(s) \bigr\|_{L^{q}_{\frac{ds}{s}}([s_*,\underline s])}\,.
> ```

*Lean proof.* [`LowHigh.lean`](LowHigh.lean). This is `low_high_interpolation`. The constant $`C_\gamma`$ does not depend on $`p, q`$. ∎

> <a id="st-3-16"></a>**Proposition 3.16.** Let $`(A,\phi),(A',\phi')`$ be $`\mathfrak E`$-caloric extensions to $`[0,\underline s]`$. Then for $`0 \lt s \le \underline s`$
>
> ```math
> \bigl\| \delta\phi(s) \bigr\|_{(L^2+L^\infty)_x} \le \bigl\| \delta\underline{\phi} \bigr\|_{L^\infty_x} + \log^{\frac12}\Bigl(\frac{\underline s}s\Bigr)\bigl\| \delta(s^{\frac12}\mathbf D)^{(2)}\phi \bigr\|_{L^{2}_{\frac{ds}{s}} L^2_x}\,. \tag{3.22}
> ```
>
> Let now $`(A,\phi),(A',\phi')`$ be smooth representatives, $`0 \lt s_* \lt \frac1{1000}\underline s`$ and $`n \in \mathbb N_0`$, and write $`\mathrm{dist}_{\mathscr{E}^0}`$ for $`\mathrm{dist}_{\mathscr{E}^0([0,\underline s])}((A,\phi),(A',\phi'))`$. The constants below depend on $`\lambda,\underline s,N,M`$, and in (3.23) also on $`n`$. Then
>
> ```math
> \begin{align*}
> \bigl\| (s^{\frac12}\nabla)^{(n)}\delta F_{12} \bigr\|_{L^\infty_sL^2_x} + \bigl\| (s^{\frac12}\nabla)^{(n+1)}\delta F_{12} \bigr\|_{L^{2}_{\frac{ds}{s}} L^2_x} &\lesssim \log^{\frac12}\Bigl(\frac{\underline s}{s_*}\Bigr)\bigl(s_*^{\frac12} + \mathrm{dist}_{\mathscr{E}^0}\bigr)\,, \tag{3.23}\\
> \bigl\| s^{\frac18}\delta F_{12} \bigr\|_{L^\infty_sL^2_x} &\lesssim \mathrm{dist}_{\mathscr{E}^0}\,, \tag{3.24}\\
> \bigl\| \delta A_x \bigr\|_{L^\infty_sL^4_x} &\lesssim \mathrm{dist}_{\mathscr{E}^0}\,, \tag{3.25}\\
> \bigl\| \delta A_x \bigr\|_{L^\infty_{s,x}} &\lesssim \log\Bigl(\frac{\underline s}{s_*}\Bigr)\bigl(s_*^{\frac12} + \mathrm{dist}_{\mathscr{E}^0}\bigr) \qquad \text{if } M \ge 1\,. \tag{3.26}
> \end{align*}
> ```
>
> The last two estimates include $`s = 0`$.

*Lean proof.* Five files, named below.

- (3.22) `CaloricExt.phi_diff`, in [`GeneralMetric/Auxiliary.lean`](GeneralMetric/Auxiliary.lean); for smooth representatives, `phi_diff`, in [`TraceMap/Basic.lean`](TraceMap/Basic.lean),
- (3.23) `magField_diff`, in [`MagneticDiff.lean`](MagneticDiff.lean),
- (3.24) `magField_diff_weighted`, in [`MagneticDiff.lean`](MagneticDiff.lean),
- (3.25) `conn_diff_L4`, in [`MagneticPotential.lean`](MagneticPotential.lean),
- (3.26) `conn_diff_Linfty`, in [`MagneticPotential.lean`](MagneticPotential.lean), for $`0 \lt s \le \underline s`$, and `conn_data_diff_Linfty`, in [`MagneticPotential/Data.lean`](MagneticPotential/Data.lean), for $`s = 0`$. ∎

> <a id="st-3-17"></a>**Corollary 3.17.** Let $`(A,\phi),(A',\phi')`$ be smooth representatives and $`0 \lt s_* \lt \frac1{1000}\underline s`$. Then
>
> ```math
> \bigl\| \delta\overline A \bigr\|_{L^4\cap\dot H^1} \lesssim_{\lambda,\underline s,N,M} \log^{\frac12}\Bigl(\frac{\underline s}{s_*}\Bigr)\bigl(s_*^{\frac12} + \mathrm{dist}_{\mathscr{E}^0}\bigr)\,.
> ```
>
> Consequently, if $`(A^{[n]},\phi^{[n]})`$ are smooth representatives with $`\mathrm{dist}_{\mathscr{E}^0([0,\underline s])}((A,\phi),(A^{[n]},\phi^{[n]})) \to 0`$, then
>
> ```math
> \lim_{n\to\infty}\bigl\| \overline A - \overline A{}^{[n]} \bigr\|_{L^4\cap\dot H^1} = 0\,.
> ```

*Lean proof.* [`MagneticPotential.lean`](MagneticPotential.lean). The estimate is `distA_le_distE0` and the convergence is `converge_low`. For the proof see Section [9](#sec-changes), item [8](#it-div). ∎

<a id="sec-envelopes"></a>

## 6. Frequency envelopes

The energy profile of an $`\mathfrak E`$-caloric extension is

```math
\mathtt e^1[A,\phi](s) = \bigl\| s^{-\frac12}(s\nabla^{(2)})e^{s\Delta}\overline{\boxed{\scriptstyle\mathrm{G}}} \bigr\|_{L^2_x}^2 + \bigl\| s^{-\frac12}(s\mathbf D^{(2)})\phi(s) \bigr\|_{L^2_x}^2\,, \qquad \texttt{energyProfile}\,.
```

It is gauge-invariant. The first claim of [Proposition 3.19](#st-3-19) and Propositions [3.21](#st-3-21) and [3.23](#st-3-23) are stated in Lean for smooth representatives, and they apply to every $`\mathfrak E`$-caloric extension through its smooth representative. We write

```math
\mathcal E = \mathcal E_{\mathrm{AH}}[\overline A,\overline{\vphantom{A}\phi}] + \bigl\| \nabla\overline{\boxed{\scriptstyle\mathrm{G}}} \bigr\|_{L^2_x}^2\,, \qquad \texttt{FEConfig.fullEnergy}\,.
```

> <a id="st-3-18"></a>**Definition 3.18.** A function $`\mathtt c : (0,\underline s] \to [0,\infty)`$ is an *envelope* for $`\mathtt f : (0,\underline s] \to [0,\infty]`$ if for all $`s, s' \in (0,\underline s]`$
>
> ```math
> \begin{align*}
> \mathtt c(s) &\le \max\Bigl\{\Bigl(\frac{s'}s\Bigr)^{\frac1{1000}}, \Bigl(\frac s{s'}\Bigr)^{\frac1{1000}}\Bigr\}\,\mathtt c(s')\,, \tag{3.27}\\
> \mathtt f(s) &\le \mathtt c(s)\,. \tag{3.28}
> \end{align*}
> ```
>
> An envelope $`\mathtt c`$ for $`\sqrt{\mathtt e^1[A,\phi]}`$ is an $`\mathfrak E`$-*frequency envelope* for $`(A,\phi)`$ with constant $`K`$ if
>
> ```math
> \begin{align*}
> \sqrt{\mathcal E_{\mathrm{AH}}[\overline A,\overline{\vphantom{A}\phi}]} &\le K\,\mathtt c(\underline s)\,, \qquad \mathtt c(\underline s) \le K\sqrt{\mathcal E}\,, \tag{3.29}\\
> \int_0^{\underline s}|\mathtt c(s)|^2\,\frac{ds}s &\le K\,\mathcal E\,. \tag{3.30}
> \end{align*}
> ```

*Lean proof.* [`Defs.lean`](Defs.lean) and [`MetricDefs.lean`](MetricDefs.lean). Slowly varying functions and envelopes are `SlowlyVarying` and `IsEnvelope`, in [`Defs.lean`](Defs.lean). Frequency envelopes are `IsFreqEnvelope`, in [`MetricDefs.lean`](MetricDefs.lean). ∎

**Bounds that the paper states without a number.** Before Definition 3.18 the paper states that

```math
\sup_{0\lt s\le\underline s}\mathtt e^1[A,\phi](s) + \int_0^{\underline s}\mathtt e^1[A,\phi](s)\,\frac{ds}s \lesssim \bigl\| \nabla\overline{\boxed{\scriptstyle\mathrm{G}}} \bigr\|_{L^2_x}^2 + \bigl\| \overline{\mathbf D\phi} \bigr\|_{L^2_x}^2\,.
```

This is `energyProfile_bounds`. After the definition it states a uniform bound for frequency envelopes. In the form $`\mathtt c(s)^2 \le 2K\,\mathcal E`$ for $`0 \lt s \le \underline s`$, this is `IsFreqEnvelope.le_fullEnergy`. Both are in [`FrequencyEnvelope.lean`](FrequencyEnvelope.lean).

> <a id="st-3-19"></a>**Proposition 3.19 (Construction of a $`\mathfrak E`$-frequency envelope).** There is an absolute constant $`K`$ such that for every $`\mathfrak E`$-caloric extension $`(A,\phi)`$ to $`[0,\underline s]`$ the function
>
> ```math
> \mathtt c(s) = \sup_{0\lt s''\le\underline s}\min\Bigl\{\Bigl(\frac{s''}s\Bigr)^{\frac1{1000}}, \Bigl(\frac s{s''}\Bigr)^{\frac1{1000}}\Bigr\}\sqrt{\mathtt e^1[A,\phi](s'')} + \Bigl(\frac s{\underline s}\Bigr)^{\frac1{1000}}\sqrt{\mathcal E_{\mathrm{AH}}[\overline A,\overline{\vphantom{A}\phi}]}
> ```
>
> is an $`\mathfrak E`$-frequency envelope with constant $`K`$. If $`\mathtt c'`$ is the function constructed in this way from $`(A',\phi')`$, then
>
> ```math
> \begin{align*}
> \bigl\| \delta\mathtt c \bigr\|_{L^{2}_{\frac{ds}{s}}} \lesssim_\lambda{}& \bigl\| \delta\overline F_{12} \bigr\|_{L^2_x} + \bigl\| \delta\tfrac12(1-|\overline{\vphantom{A}\phi}|^2) \bigr\|_{L^2_x} + \bigl\| \delta\overline{\mathbf D\phi} \bigr\|_{L^2_x} + \bigl\| \nabla\delta\overline{\boxed{\scriptstyle\mathrm{G}}} \bigr\|_{L^2_x}\\
> &+ \bigl\| \delta\underline{\mathbf D\phi} \bigr\|_{L^2_x} + \bigl\| s^{-\frac12}\delta(s^{\frac12}\mathbf D)^{(\le 2)}(s\mathbf D^{(2)})\phi \bigr\|_{L^{2}_{\frac{ds}{s}} L^2_x}\,, \tag{3.31}
> \end{align*}
> ```
>
> if $`(A,\phi),(A',\phi')`$ are smooth representatives. For general extensions with $`\|\overline A_k\|_{L^4_x}, \|\overline A{}'_k\|_{L^4_x} \le K'`$,
>
> ```math
> \bigl\| \delta\mathtt c \bigr\|_{L^{2}_{\frac{ds}{s}}} \lesssim_{\lambda,\underline s,K'} \mathrm{dist}_{\mathfrak E}\bigl((\overline A,\overline{\vphantom{A}\phi}),(\overline A{}',\overline{\vphantom{A}\phi}{}')\bigr)\,.
> ```

*Lean proof.* [`FrequencyEnvelope.lean`](FrequencyEnvelope.lean), [`FrequencyEnvelope/Stable.lean`](FrequencyEnvelope/Stable.lean) and [`GeneralMetric.lean`](GeneralMetric.lean).

- (i) The first claim is `isFreqEnvelope_freqEnv`, in [`FrequencyEnvelope.lean`](FrequencyEnvelope.lean); the function $`\mathtt c`$ is `freqEnv`, in [`MetricDefs.lean`](MetricDefs.lean),
- (ii) estimate (3.31) is `freqEnv_stable`, in [`FrequencyEnvelope/Stable.lean`](FrequencyEnvelope/Stable.lean),
- (iii) the last estimate is `CaloricExt.env_lipschitz`, in [`GeneralMetric.lean`](GeneralMetric.lean).

The last estimate is the locally Lipschitz-continuous choice of envelopes stated after the proposition in the paper. ∎

> <a id="st-3-20"></a>**Lemma 3.20 (Abstract $`L^2_{ds/s}`$-envelope bound).** Let $`\mathtt f : (0,\underline s] \to [0,\infty)`$ be continuous, and differentiable on $`(0,\underline s)`$. Set
>
> ```math
> \mathtt c(s) = \sup_{0\lt s''\le\underline s}\min\Bigl\{\Bigl(\frac{s''}s\Bigr)^{\frac1{1000}}, \Bigl(\frac s{s''}\Bigr)^{\frac1{1000}}\Bigr\}\sqrt{\mathtt f(s'')}\,.
> ```
>
> Then
>
> ```math
> \int_0^{\underline s}|\mathtt c(s)|^2\,\frac{ds}s \lesssim \int_0^{\underline s}|\mathtt f(s)|\,\frac{ds}s + \int_0^{\underline s}|(s\partial_s)\mathtt f(s)|\,\frac{ds}s\,.
> ```

*Lean proof.* [`Envelope.lean`](Envelope.lean). This is `maxEnv_L2_bound`. The supremum is `maxEnv`, in [`Defs.lean`](Defs.lean). If $`\mathtt f`$ has any envelope, then $`\sup_{s''}\min\{\cdots\}\,\mathtt f(s'')`$ is the least one (`isEnvelope_maxEnv`). ∎

> <a id="st-3-21"></a>**Proposition 3.21.** Let $`(A,\phi)`$ be an $`\mathfrak E`$-caloric extension to $`[0,\underline s]`$, let $`\mathtt c`$ be an envelope for $`\sqrt{\mathtt e^1[A,\phi]}`$, and let $`n \in \mathbb N_0`$. Then for $`0 \lt s \le \underline s`$
>
> ```math
> \begin{align*}
> \Bigl\|s^{-\frac12}\int_0^se^{(s-s')\Delta}|\mathbf D\phi(s')|^2\,ds'\Bigr\|_{L^2_x} &\lesssim \bigl\| \overline{\mathbf D\phi} \bigr\|_{L^2_x}\,\mathtt c(s)\,, \tag{3.32}\\
> \bigl\| s^{-\frac12}(s^{\frac12}\nabla)^{(n)}(s\nabla^{(2)})F_{12}(s) \bigr\|_{L^2_x} &\lesssim_n \Bigl(1 + \bigl\| \phi(s) \bigr\|_{L^\infty_x} + \bigl\| \overline{\mathbf D\phi} \bigr\|_{L^2_x}\Bigr)\,\mathtt c(s)\,. \tag{3.33}
> \end{align*}
> ```

*Lean proof.* [`DyadicSmoothing/Tools.lean`](DyadicSmoothing/Tools.lean) and [`DyadicSmoothing/Envelope.lean`](DyadicSmoothing/Envelope.lean).

- (3.32) `gauss_envelope`, in [`DyadicSmoothing/Tools.lean`](DyadicSmoothing/Tools.lean),
- (3.33) `magField_envelope`, in [`DyadicSmoothing/Envelope.lean`](DyadicSmoothing/Envelope.lean).

The properties (3.29) and (3.30) of a frequency envelope are not needed. ∎

> <a id="st-3-22"></a>**Lemma 3.22 (Abstract bootstrap argument).** Let $`\mathtt f,\mathtt g : (0,\underline s] \to [0,\infty]`$, and suppose that $`\mathtt f`$ has an envelope and that $`\mathtt g`$ is slowly varying. Let $`K \lt \infty`$ and $`\varepsilon \lt 1`$, and suppose that
>
> ```math
> \mathtt f(s) \le K\,\mathtt g(s) + \varepsilon\,\mathtt c(s) \qquad \text{for all } 0 \lt s \le \underline s \text{ and every envelope } \mathtt c \text{ for } \mathtt f\,. \tag{3.34}
> ```
>
> Then
>
> ```math
> \mathtt f(s) \le \frac K{1-\varepsilon}\,\mathtt g(s) \qquad \text{for all } 0 \lt s \le \underline s\,. \tag{3.35}
> ```

*Lean proof.* [`Envelope.lean`](Envelope.lean). This is `envelope_bootstrap`. The hypothesis that $`\mathtt f`$ has an envelope is missing in the paper, see Section [9](#sec-changes), item [1](#it-finite). ∎

> <a id="st-3-23"></a>**Proposition 3.23 (Dyadic parabolic smoothing).** Let $`(A,\phi)`$ be an $`\mathfrak E`$-caloric extension to $`[0,\underline s]`$, let $`\mathtt c`$ be an envelope for $`\sqrt{\mathtt e^1[A,\phi]}`$, and let $`n \in \mathbb N_0`$. Then for $`0 \lt s \le \underline s`$
>
> ```math
> \bigl\| s^{-\frac12}(s^{\frac12}\nabla)^{(n)}(s\nabla^{(2)})e^{s\Delta}\overline{\boxed{\scriptstyle\mathrm{G}}} \bigr\|_{L^2_x} + \bigl\| s^{-\frac12}(s^{\frac12}\mathbf D)^{(n)}(s\mathbf D^{(2)})\phi(s) \bigr\|_{L^2_x} \lesssim_{\lambda,n} \mathtt c(s)\,. \tag{3.36}
> ```

*Lean proof.* [`DyadicSmoothing.lean`](DyadicSmoothing.lean). This is `dyadic_smoothing`. The proof does not use [Lemma 3.22](#st-3-22), see Section [9](#sec-changes), item [9](#it-dyadic). ∎

<a id="sec-regularise"></a>

## 7. Regularisation of initial data

> <a id="st-3-24"></a>**Definition 3.24.** A finite-energy configuration $`(A,\phi) \in \mathfrak E`$ is a *smooth configuration*, $`(A,\phi) \in \mathfrak E^\infty`$, if for each $`n \in \mathbb N_0`$
>
> ```math
> \bigl\| \mathbf D^{(n)}\mathbf D\phi \bigr\|_{L^2_x} + \bigl\| \nabla^{(n)}F_{12} \bigr\|_{L^2_x} \lt \infty\,.
> ```

*Lean proof.* [`ExtDefs.lean`](ExtDefs.lean). This is `IsSmoothConfig`. The derivatives are taken in the sense of distributions. ∎

> <a id="st-3-25"></a>**Proposition 3.25 (Continuity of the covariant heat flow).** Let $`(A,\phi)`$ be an $`\mathfrak E`$-caloric extension to $`[0,\underline s]`$. For $`0 \lt s \le \underline s`$ the time slice $`(A(s),\phi(s))`$ is a smooth configuration. Moreover,
>
> ```math
> \mathrm{dist}_{\mathfrak E}\bigl((A(s_1),\phi(s_1)),(A(s_2),\phi(s_2))\bigr) \to 0 \qquad \text{as } |s_1-s_2| \to 0\,,
> ```
>
> uniformly in $`s_1,s_2 \in (0,\underline s]`$, and $`\mathrm{dist}_{\mathfrak E}((A(s),\phi(s)),(\overline A,\overline{\vphantom{A}\phi})) \to 0`$ as $`s \to 0^+`$.

*Lean proof.* [`GeneralRegularisation.lean`](GeneralRegularisation.lean).

- (i) The claim about time slices is `CaloricExt.exists_isSlice`,
- (ii) the uniform continuity is `CaloricExt.uniform_continuous`,
- (iii) the convergence to the data is `CaloricExt.tendsto_data`.

For smooth representatives these are `exists_isSlice` and `slice_smooth`, in [`Slices.lean`](Slices.lean), and `flow_uniform_continuous` and `flow_tendsto_data`, in [`Regularisation.lean`](Regularisation.lean). ∎

> <a id="st-3-26"></a>**Corollary 3.26.** Let $`(A,\phi) \in \mathfrak E(\underline s)`$. Then there is a sequence of smooth configurations $`(A^{[n]},\phi^{[n]}) \in \mathfrak E^\infty`$ such that
>
> - (a) (Uniform energy bounds). $`(A^{[n]},\phi^{[n]}) \in \mathfrak E(\underline s)`$ for all $`n`$,
> - (b) (Uniform Gauss tension field bounds). $`\displaystyle\limsup_{n\to\infty}\|\boxed{\scriptstyle\mathrm{G}}^{[n]}\|_{L^\infty_x} \le \|\boxed{\scriptstyle\mathrm{G}}\|_{L^\infty_x}`$,
> - (c) (Convergence in $`\mathfrak E`$). $`\displaystyle\lim_{n\to\infty}\mathrm{dist}_{\mathfrak E}\bigl((A^{[n]},\phi^{[n]}),(A,\phi)\bigr) = 0`$.
>
> If $`(A,\phi)`$ satisfies the Coulomb gauge, then so do all $`(A^{[n]},\phi^{[n]})`$.

*Lean proof.* [`GeneralRegularisation/Approximation.lean`](GeneralRegularisation/Approximation.lean). This is `exists_smooth_config_approx`. The configurations $`(A^{[n]},\phi^{[n]})`$ are time slices of the $`\mathfrak E`$-caloric extension. For the bound in (b) see Section [9](#sec-changes), item [10](#it-gausslimit). ∎

<a id="sec-support"></a>

## 8. Supporting results

The main facts used in the proofs that are not in the paper are the following.

- (a) <a id="sup-gauge"></a> **Gauge transformations.** Every configuration in $`\mathfrak E`$ is the gauge transform of one in Coulomb gauge, by a function $`\chi`$ with $`\nabla\chi \in L^4\cap\dot H^1`$. If $`\chi_n`$ are mollifications of $`\chi`$, then $`(B+\nabla\chi_n, e^{i\chi_n}\psi)`$ are smooth representatives whose data converge in $`\mathrm{dist}_{\mathfrak E}`$ to those of [(2.1)](#eq-general-ext). This reduces the difference estimates for general extensions to smooth ones. [`CoulombGauge.lean`](CoulombGauge.lean): `exists_coulomb_gauge`, `IsGaugeTransform.fields`; [`GeneralMetric/Approx.lean`](GeneralMetric/Approx.lean): `CaloricExt.isSmoothExt_approx`.

- (b) <a id="sup-linear"></a> **Linear covariant heat equation.** Let $`a \in L^4(\mathbb R^2)`$ be divergence-free, let $`A(s) = e^{s\Delta}a`$ and $`A_s = 0`$, and let $`u_0 \in L^p(\mathbb R^2)`$ with $`1 \le p \le \infty`$. Then there is a smooth solution $`\mathsf U`$ of $`(\mathbf D_s - \mathbf D^\ell\mathbf D_\ell)\mathsf U = 0`$ on $`(0,\infty)\times\mathbb R^2`$ such that for every $`\underline s \lt \infty`$

  ```math
  \bigl\| \mathsf U(s) - e^{s\Delta}u_0 \bigr\|_{L^p_x} \lesssim_{\underline s,a,p,u_0} s^{\frac14}\,, \qquad 0 \lt s \lt \underline s\,.
  ```

  [`LinearSolution.lean`](LinearSolution.lean): `exists_linear_solution`; [`PicardStep.lean`](PicardStep.lean): `picard_step`.

- (c) <a id="sup-divcurl"></a> **Div-curl estimate.** If $`a \in L^4(\mathbb R^2\to\mathbb R^2)`$ has weak derivatives in $`L^1_{\mathrm{loc}}`$, then

  ```math
  \|\nabla a\|_{L^2} \lesssim \|\partial_1a_2-\partial_2a_1\|_{L^2} + \|\partial^\ell a_\ell\|_{L^2}\,.
  ```

  [`DivCurl.lean`](DivCurl.lean): `eLpNorm_grad_le_div_curl`.

- (d) <a id="sup-gronwall"></a> **Grönwall inequality.** Let $`k, a \ge 0`$. If $`E \ge 0`$ is bounded on $`(0,\underline s)`$ and $`E(s) \le a + \int_0^skr^{-\frac12}E(r)\,dr`$, then $`E(s) \le 2e^{4k\underline s^{1/2}}a`$ on $`(0,\underline s)`$. [`Gronwall.lean`](Gronwall.lean): `gronwall_sqrt`.

- (e) <a id="sup-schur"></a> **Schur test in heat-time.** For measurable $`I \subseteq (0,\infty)`$ and measurable $`a,b \ge 0`$,

  ```math
  \iint_{r\lt s;\;r,s\in I}\Bigl(\frac rs\Bigr)^{\frac12}a(s)\,b(r)\,\frac{ds}s\frac{dr}r \le 2\,\|a\|_{L^{2}_{\frac{ds}{s}}(I)}\,\|b\|_{L^{2}_{\frac{ds}{s}}(I)}\,.
  ```

  [`Orthogonality/Schur.lean`](Orthogonality/Schur.lean): `schur_near`.

<a id="sec-changes"></a>

## 9. Hidden assumptions and corrections

The items below are the places where the formal statement differs from the printed one, and the places where a proof needs an argument that the paper does not give.

### 9.1. Statements that need a change

1. <a id="it-finite"></a> **A finite envelope in [Lemma 3.22](#st-3-22).** The function $`\mathtt f`$ must have a finite envelope. For $`\mathtt f(s) = s^{-1}`$ there is none, so (3.34) holds trivially and the conclusion fails.
2. <a id="it-lambda"></a> **Constants.** The constants in (3.11) and (3.12) depend on $`\lambda`$, because $`\|1-|\overline{\vphantom{A}\phi}|^2\|_{L^2_x}`$ is controlled by the energy only through the potential term. The same holds for the results that use these bounds. In (3.21), the factor $`\|\overline{\mathbf D\phi}\|_{L^2_x}`$ stands for the norms of both $`\overline{\mathbf D\phi}`$ and $`\overline{\mathbf D\phi}{}'`$.

### 9.2. Hypotheses that the paper leaves implicit

3. <a id="it-solution"></a> **The notion of solution.** The paper does not say in which sense the covariant heat equation is solved. A solution with general data in $`\mathfrak E`$ is not smooth for $`s \gt 0`$, because the curl-free part of $`A`$ is transported. We use the notion in Section [2](#sec-conventions), (a) and (b). Uniqueness holds in this class. It uses that $`F_{12} \in L^2_{s,x}`$ and $`\mathbf D\phi \in L^\infty_sL^2_x`$, and it is not claimed for arbitrary weak solutions.
4. <a id="it-epsilon"></a> **The constant $`\varepsilon`$.** According to a footnote in the paper, $`\varepsilon`$ in the definition of $`\mathfrak E(\underline s)`$ may have to be small depending on the number of derivatives. This is not necessary: all results hold with $`\varepsilon = \frac12`$, and the estimates (3.5)–(3.8) and (3.10) only need $`\|\overline F_{12}\|_{L^2_x} \le \underline s^{-\frac12}`$.
5. <a id="it-regular"></a> **“Sufficiently regular” in [Proposition 3.4](#st-3-4).** We assume that the derivatives on the right-hand side are attained in $`L^2_{\mathrm{loc}}(\mathbb R^2)`$ as $`s \to 0^+`$, together with the integrability conditions stated in the proposition. That these properties propagate from data in $`\mathfrak E^\infty`$ is not proved.
6. <a id="it-orthogonal"></a> **Regularity in [Lemma 3.11](#st-3-11) and [Lemma 3.20](#st-3-20).** In [Lemma 3.11](#st-3-11) the fields $`\mathsf U,\mathsf V`$ are $`C^1`$. In [Lemma 3.20](#st-3-20) the function $`\mathtt f`$ is continuous on $`(0,\underline s]`$ and differentiable on $`(0,\underline s)`$. Nothing is assumed at $`s = 0`$.

### 9.3. Arguments that are not in the paper

7. <a id="it-lwp"></a> **[Lemma 3.6](#st-3-6).** The paper leaves the verification to the reader. For data in Coulomb gauge, $`A(s) = e^{s\Delta}\overline A`$. The scalar field is $`\phi = \mathsf U+\mathsf V`$, where $`\mathsf U,\mathsf V`$ solve the linear covariant heat equation with data in $`L^\infty`$ and $`L^4`$, by a Picard iteration (Section [8](#sec-support), item [(b)](#sup-linear)). General data are reduced to this case by a gauge transformation.

    Well-posedness of the linear equation in $`L^2+L^\infty`$, which is what the paper sketches, does not yet show that $`\mathbf D\phi`$ is bounded in $`L^2_x`$ and attains $`\overline{\mathbf D\phi}`$. This needs two steps. The Duhamel formula for $`\nabla\phi`$, with $`\nabla\overline{\vphantom{A}\phi} = \overline{\mathbf D\phi} + i\overline A\,\overline{\vphantom{A}\phi} \in L^2+L^4`$, shows that $`\mathbf D\phi(s)`$ is bounded in $`L^2+L^4`$ and converges to $`\overline{\mathbf D\phi}`$ in $`L^2_{\mathrm{loc}}(\mathbb R^2)`$. Then $`F_{12}\cdot\mathbf D\phi`$ has $`L^2_x`$-norm $`O(s^{-\frac12})`$, and the parabolic maximum principle for (3.1) gives the bound in $`L^\infty_sL^2_x`$.

8. <a id="it-div"></a> **Proof of [Corollary 3.17](#st-3-17).** The estimates (3.23) and (3.25) bound $`\delta\overline F_{12}`$ and $`\delta\overline A`$, but $`\|\nabla\delta\overline A\|_{L^2_x}`$ also requires a bound for $`\partial^\ell\delta\overline A_\ell`$. In caloric gauge $`\partial^\ell A_\ell`$ does not depend on $`s`$, so $`\partial^\ell\delta\overline A_\ell = \partial^\ell\delta\underline A_\ell`$, which is controlled by $`\mathrm{dist}_{\mathscr{E}^0}`$. The conclusion follows from the div-curl estimate (Section [8](#sec-support), item [(c)](#sup-divcurl)).

9. <a id="it-dyadic"></a> **Proof of [Proposition 3.23](#st-3-23).** The formal proof is by induction on $`n`$ and does not use the bootstrap argument. This avoids having to show that $`\sqrt{\mathtt e^1_n}`$ has a finite envelope, which [Lemma 3.22](#st-3-22) requires.

10. <a id="it-gausslimit"></a> **Proof of [Corollary 3.26](#st-3-26).** The paper only refers to the uniform bound (3.8), which contains the additional term $`\|\overline{\mathbf D\phi}\|_{L^2_x}^2`$ and does not give (b). The formal proof uses

    ```math
    \bigl\| \boxed{\scriptstyle\mathrm{G}}(s) \bigr\|_{L^\infty_x} \le \bigl\| \overline{\boxed{\scriptstyle\mathrm{G}}} \bigr\|_{L^\infty_x} + \int_0^s\bigl\| \mathbf D\phi(r) \bigr\|_{L^\infty_x}^2\,dr\,,
    ```

    where the integral tends to $`0`$ as $`s \to 0^+`$ by (3.6) with $`p = \infty`$. That the time slices belong to $`\mathfrak E`$ also requires $`A(s) \in L^4`$ and $`\nabla A(s) \in L^2`$, which follows from the div-curl estimate.

### 9.4. What is not formalised

We have not formalised the heuristics in the introduction of Section 3 and the remarks. No statement above depends on them. The statement after [Definition 3.24](#st-3-24), that $`\nabla A_x \in H^\infty_x(\mathbb R^2)`$ and $`\phi \in C^\infty_x(\mathbb R^2)`$ for smooth configurations in Coulomb gauge, is proved with Appendix B, in the folder `css_gwp/Configurations`: it is `conn_smooth` in [`../Configurations/ConnSmooth.lean`](../Configurations/ConnSmooth.lean) and `scalar_smooth` in [`../Configurations/ScalarSmooth.lean`](../Configurations/ScalarSmooth.lean).
