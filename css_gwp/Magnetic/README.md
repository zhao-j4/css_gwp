# Section 2 in Lean: a guide to the formalisation

This folder contains a Lean 4 formalisation, with complete proofs, of Section 2 (“Preliminaries”) of *The Cauchy problem for Manton's Chern-Simons-Schrödinger equation*. The present document lists the statements that are proved, in the notation and with the numbering of the paper. In place of a proof, each statement has a link to the Lean file that proves it and the name of the corresponding theorem. The hypotheses that the paper leaves implicit are written out in full, and Section [8](#sec-changes) collects these hypotheses, with the reason for each.

**Contents**

1. [How to use this folder](#sec-1)
2. [Conventions and definitions](#sec-conventions)
3. [Linear theory](#sec-linear)
4. [Covariant identities and inequalities](#sec-identities)
5. [Magnetic Sobolev estimates](#sec-sobolev)
6. [Abstract parabolic theory](#sec-parabolic)
7. [Supporting results](#sec-support)
8. [Hidden assumptions](#sec-changes)

<a id="sec-1"></a>

## 1. How to use this folder

**Files.** All links are relative to the folder `css_gwp/Magnetic`, which contains this document. The definitions are in [`Defs.lean`](Defs.lean), in [`../Basic.lean`](../Basic.lean) (the plane and weak derivatives) and, for Section 2.1 of the paper, in [`LinearDefs.lean`](LinearDefs.lean), and each group of results in the paper has one file.

| In the paper | Subject | Lean file |
| :-- | :-- | :-- |
| Section 2.1 | Helmholtz decomposition | [`HelmholtzLp.lean`](HelmholtzLp.lean) |
|  | formulas with $`\Delta^{-1}`$ | [`HelmholtzPotential.lean`](HelmholtzPotential.lean) |
|  | Biot-Savart law | [`BiotSavart.lean`](BiotSavart.lean) |
|  | linear heat equation | [`HeatEquation.lean`](HeatEquation.lean) |
| Lemma 2.1 | gauge covariance | [`GaugeCovariance.lean`](GaugeCovariance.lean) |
| Lemma 2.2 | covariant identities | [`CovariantIdentities.lean`](CovariantIdentities.lean) |
| Lemma 2.3 | diamagnetic inequality | [`Diamagnetic.lean`](Diamagnetic.lean) |
|  | parabolic Bochner inequality | [`ParabolicBochner.lean`](ParabolicBochner.lean) |
| Corollary 2.4 | parabolic maximum principle | [`MaximumPrinciple.lean`](MaximumPrinciple.lean) |
| Lemma 2.5 | difference identities | [`DifferenceIdentities.lean`](DifferenceIdentities.lean) |
| Lemmas 2.6, 2.7, 2.8 | magnetic Sobolev inequalities | [`MagneticInterpolation.lean`](MagneticInterpolation.lean) |
| Lemma 2.9 | scalar field decomposition | [`ScalarDecomposition.lean`](ScalarDecomposition.lean) |
| Lemma 2.10 | parabolic interpolation | [`ParabolicInterpolation.lean`](ParabolicInterpolation.lean) |
| Lemma 2.11 | bilinear interpolation | [`BilinearInterpolation.lean`](BilinearInterpolation.lean) |
| Lemma 2.12 | Yang-Mills heat flow | [`YangMillsHeatFlow.lean`](YangMillsHeatFlow.lean) |
|  | Helmholtz projections along the flow | [`HelmholtzTransport.lean`](HelmholtzTransport.lean) |
| Lemma 2.13 | linear heat propagator | [`HeatPropagator.lean`](HeatPropagator.lean) |
| Proposition 2.14 | magnetic field smoothing | [`MagneticFieldSmoothing.lean`](MagneticFieldSmoothing.lean) |
| Lemma 2.15 | energy and weighted energy estimates | [`ParabolicEnergy.lean`](ParabolicEnergy.lean) |
|  | commuted equations | [`Parabolic/Commuted.lean`](Parabolic/Commuted.lean) |
|  | smoothing estimates | [`ParabolicSmoothing.lean`](ParabolicSmoothing.lean) |
| Lemma 2.16 | difference estimate | [`ParabolicDifference.lean`](ParabolicDifference.lean) |

**Checking the proofs.** Run `lake build` in the main folder of the repository. This compiles every file of the project; the root of this part is [`css_gwp/Magnetic.lean`](../Magnetic.lean). The versions of Lean and Mathlib are fixed in `lean-toolchain` and `lakefile.toml`. All results of Section 2 live in the namespace `Magnetic`, and the facts about the heat kernel in Section [7](#sec-support) live in `Magnetic.Heat`. No proof uses `sorry`, and the only axioms are the three standard ones of Mathlib (`propext`, `Classical.choice`, `Quot.sound`); to confirm this for a given theorem, write for example `#print axioms Magnetic.magnetic_agmon` in a file that imports `css_gwp.Magnetic`.

<a id="sec-conventions"></a>

## 2. Conventions and definitions

**Connections and derivatives.** A connection $`1`$-form on a real normed space $`E`$ is a map `A : E → E →L[ℝ] ℝ`, and $`A_v(x)`$ is `A x v`. For a direction $`v \in E`$ set

```math
\mathbf D_v \Phi = \partial_v \Phi - i A_v \Phi\,, \qquad F_{vw} = \partial_v A_w - \partial_w A_v\,.
```

These are `covD` and `curv`. The covariant Laplacian $`\mathbf D^j\mathbf D_j`$ is `covLap`, iterated derivatives $`\mathbf D_{j_1}\cdots\mathbf D_{j_n}`$ and $`\partial_{j_1}\cdots\partial_{j_n}`$ are `iterCovD` and `iterD`, and they are indexed by words $`[j_1,\dots,j_n]`$. The definitions are used on $`\mathbb R^2`$ (`Plane`) and on heat-time $`\times`$ space $`\mathbb R\times\mathbb R^2`$ (`HPlane`, coordinates $`(s,x)`$). The indices $`1, 2`$ of the paper are `0, 1` in Lean. The choice $`A = 0`$ gives $`\mathbf D = \nabla`$, so every statement about $`\mathbf D`$ below contains the statement about $`\nabla`$, and the placeholder $`\mathsf D`$ of the paper is covered.

**Norms.** All norms take values in $`[0,\infty]`$ (Mathlib's `eLpNorm`). An estimate with a finite right-hand side therefore *proves* that the left-hand side is finite. As in the paper, the norm of $`\mathbf D^{(n)}\Phi`$ is the sum over all words of length $`n`$ (`jetNorm`, `gradNorm`, `parNorm`). The norm of $`L^q_{ds/s}(I)`$ is `scaleNorm`, and $`L^\infty_s`$ is a genuine supremum over $`s`$ (`supNorm`), not an essential one.

**Weak derivatives.** On $`\mathbb R^2`$, covariant derivatives are taken in the sense of distributions. `HasWeakCovD` says that $`\Phi`$, $`A_v\Phi`$ and $`\Psi + iA_v\Phi`$ are locally integrable and $`\partial_v\Phi = \Psi + iA_v\Phi`$; this is the meaning of $`\Psi = \mathbf D_v\Phi`$. `IsCovJet A N Φ U` says that $`\mathsf U_J = \mathbf D_J\Phi`$ for all words of length at most $`N`$. The spaces of the paper are

```math
\begin{align*}
H^N_A(\mathbb R^2) &: \quad \bigl\| \mathbf D^{(n)}\Phi \bigr\|_{L^2_x} \lt \infty \quad (0 \le n \le N)\,, && \texttt{MemHA}\,,\\
X^N_A(\mathbb R^2) &: \quad \|\Phi\|_{L^\infty_x} + \bigl\| \mathbf D^{(n)}\Phi \bigr\|_{L^2_x} \lt \infty \quad (1 \le n \le N)\,, && \texttt{MemXA}\,.
\end{align*}
```

The connection is only assumed to satisfy $`A \in L^2_{\mathrm{loc}}(\mathbb R^2)`$, which holds for all finite-energy configurations of the paper.

**“Sufficiently regular”.** In Section [6](#sec-parabolic) we write $`\underline s`$ for the final heat-time (`S` in Lean). There, “sufficiently regular” means the following.

- (a) The connection $`A`$ and the fields $`\mathsf U,\mathsf N`$ are smooth on the *open* slab $`(0,\underline s)\times\mathbb R^2`$ (`slab`). Nothing is assumed about derivatives up to $`s = 0`$.

- (b) Initial data at $`s = 0`$ are attained in $`L^2_{\mathrm{loc}}(\mathbb R^2)`$ or $`L^1_{\mathrm{loc}}(\mathbb R^2)`$: $`\mathsf U(s) \to \overline{\mathsf U}`$ in $`L^p(K)`$ as $`s \to 0^+`$ for every compact $`K`$ (`HasTrace`).

- (c) The solution belongs to a class in which the heat equation has a unique solution. For the $`L^2`$-estimates, this is $`\mathsf U \in L^2((0,\underline s)\times\mathbb R^2)`$. For the maximum principle, it is<a id="eq-expgrowth"></a>

  ```math
  \int_0^{\underline s}\int_{\mathbb R^2} e^{-c|x|}\,|\Phi(s,x)|\,dx\,ds \lt \infty \qquad \text{for some } c \in \mathbb R\,, \tag{2.1}
  ```

  which is `ExpGrowth`. It holds for sums of fields in $`L^1_s L^p_x`$ with any $`1 \le p \le \infty`$ ([`ExpGrowth.lean`](ExpGrowth.lean): `expGrowth_of_eLpNorm`, `ExpGrowth.add`).

A smooth solution of the Yang-Mills heat flow $`F_{sj} = \partial^\ell F_{\ell j}`$ is `IsYMHeatFlow`, and the caloric gauge $`A_s = 0`$ is `IsCaloric`. The hypothesis that $`F_{12} \in L^2((0,\underline s)\times\mathbb R^2)`$ and that $`F_{12}(s) \to \overline F_{12}`$ in $`L^2_{\mathrm{loc}}`$ is `HasMagneticData`.

**Constants.** The symbol $`\lesssim_{a,b}`$ means that there is a constant $`C`$ depending only on $`a, b`$; in Lean it is quantified before all other objects.

<a id="sec-linear"></a>

## 3. Linear theory

These are the facts stated without a number in Section 2.1 of the paper. Vector fields on $`\mathbb R^2`$ are real, $`\epsilon_{12} = 1`$, and all equations hold in the sense of distributions.

> <a id="lin-helmholtz"></a>**Section 2.1 (Helmholtz decomposition).** Let $`1 \lt p \lt \infty`$.
>
> - (a) For every $`A \in L^p(\mathbb R^2 \to \mathbb R^2)`$ there are $`\mathbb P^{\mathrm{df}} A, \mathbb P^{\mathrm{cf}} A \in L^p(\mathbb R^2 \to \mathbb R^2)`$ such that
>
>   ```math
>   A = \mathbb P^{\mathrm{df}} A + \mathbb P^{\mathrm{cf}} A\,, \qquad \partial^j\mathbb P^{\mathrm{df}}_jA = 0\,, \qquad \partial_1\mathbb P^{\mathrm{cf}}_2A - \partial_2\mathbb P^{\mathrm{cf}}_1A = 0\,,
>   ```
>
>   and $`\|\mathbb P^{\mathrm{df}} A\|_{L^p} + \|\mathbb P^{\mathrm{cf}} A\|_{L^p} \lesssim_p \|A\|_{L^p}`$. They are unique; uniqueness also holds for $`p = 1`$.
>
> - (b) $`\mathbb P^{\mathrm{df}}`$ and $`\mathbb P^{\mathrm{cf}}`$ are continuous linear projections on $`L^p(\mathbb R^2 \to \mathbb R^2)`$ with $`\mathbb P^{\mathrm{df}}\mathbb P^{\mathrm{cf}} = \mathbb P^{\mathrm{cf}}\mathbb P^{\mathrm{df}} = 0`$. The range of $`\mathbb P^{\mathrm{df}}`$ consists of the divergence-free fields, and the range of $`\mathbb P^{\mathrm{cf}}`$ of the curl-free fields.

*Lean proof.* [`HelmholtzLp.lean`](HelmholtzLp.lean) and [`Helmholtz.lean`](Helmholtz.lean).

- (a) `exists_isHelmholtz`, in [`HelmholtzLp.lean`](HelmholtzLp.lean); uniqueness is `IsHelmholtz.unique`, in [`Helmholtz.lean`](Helmholtz.lean),
- (b) `exists_helmholtz_projections`, in [`HelmholtzLp.lean`](HelmholtzLp.lean).

In Lean the decomposition is the predicate `IsHelmholtz p A B C`, which says that $`B = \mathbb P^{\mathrm{df}} A`$ and $`C = \mathbb P^{\mathrm{cf}} A`$ have the properties in (a). For the proof of the bound see Section [7](#sec-support), item [(i)](#sup-embedding). ∎

> <a id="lin-potential"></a>**Section 2.1 (Formulas with $`\Delta^{-1}`$).** Let $`1 \le p \lt \infty`$ and let $`A = \mathbb P^{\mathrm{df}} A + \mathbb P^{\mathrm{cf}} A`$ in $`L^p(\mathbb R^2 \to \mathbb R^2)`$.
>
> - (a) There are $`\varphi, \psi \in L^1_{\mathrm{loc}}(\mathbb R^2)`$ with $`\Delta\varphi = \partial^\ell A_\ell`$ and $`\Delta\psi = F_{12}`$ such that<a id="eq-potentials"></a>
>
>   ```math
>   \mathbb P^{\mathrm{df}}_jA = -\epsilon_{jk}\,\partial^k\psi\,, \qquad \mathbb P^{\mathrm{cf}}_jA = \partial_j\varphi\,. \tag{3.1}
>   ```
>
> - (b) The formulas [(3.1)](#eq-potentials) hold for all $`\varphi, \psi \in L^1_{\mathrm{loc}}(\mathbb R^2)`$ with $`\Delta\varphi = \partial^\ell A_\ell`$, $`\Delta\psi = F_{12}`$ and $`\nabla\varphi, \nabla\psi \in L^p(\mathbb R^2)`$.
>
> - (c) If $`f \in L^1(\mathbb R^2)`$ and $`\log(1+|x|)\,f \in L^1(\mathbb R^2)`$, then the function
>
>   ```math
>   \Delta^{-1}f(x) = \frac1{2\pi}\int_{\mathbb R^2}\log|x-y|\,f(y)\,dy
>   ```
>
>   is in $`L^1_{\mathrm{loc}}(\mathbb R^2)`$, and $`\Delta\Delta^{-1}f = f`$ and $`\displaystyle \partial_k\Delta^{-1}f(x) = \frac1{2\pi}\int_{\mathbb R^2}\frac{x_k-y_k}{|x-y|^2}\,f(y)\,dy`$.

*Lean proof.* [`HelmholtzPotential.lean`](HelmholtzPotential.lean) and [`BiotSavart/InvLap.lean`](BiotSavart/InvLap.lean).

- (a) `IsHelmholtz.exists_potentials`, in [`HelmholtzPotential.lean`](HelmholtzPotential.lean),
- (b) `IsHelmholtz.df_eq` for $`\mathbb P^{\mathrm{df}} A`$ and `IsHelmholtz.cf_eq` for $`\mathbb P^{\mathrm{cf}} A`$, in [`HelmholtzPotential.lean`](HelmholtzPotential.lean),
- (c) `invLap_spec`, in [`BiotSavart/InvLap.lean`](BiotSavart/InvLap.lean).

Parts (a) and (b) give the meaning of $`\mathbb P^{\mathrm{df}}_jA = -\epsilon_{jk}\partial^k\Delta^{-1}F_{12}`$ and $`\mathbb P^{\mathrm{cf}}_jA = \partial_j\Delta^{-1}\partial^\ell A_\ell`$ when $`F_{12}`$ and $`\partial^\ell A_\ell`$ are only distributions. They apply to every $`A \in L^p`$ with $`1 \lt p \lt \infty`$, and for $`p = 1`$ to every $`A`$ that has a decomposition. The operator $`\Delta^{-1}`$ is determined up to a constant by the condition that its gradient is in $`L^p`$. The equations $`\varphi = \Delta^{-1}\partial^\ell A_\ell`$ and $`\psi = \Delta^{-1}F_{12}`$ are `IsInvLapDiv` and `IsInvLapCurl`, and the operators in (c) are `invLap` and `gradInvLap`. ∎

> <a id="lin-biotsavart"></a>**Section 2.1 (Biot-Savart law).** Let $`1 \le p \lt \infty`$, let $`A = \mathbb P^{\mathrm{df}} A + \mathbb P^{\mathrm{cf}} A`$ in $`L^p(\mathbb R^2 \to \mathbb R^2)`$, and let $`1 \le r \lt 2`$.
>
> - (a) If $`F_{12} = \partial_1A_2 - \partial_2A_1 \in L^r(\mathbb R^2)`$, then for almost every $`x`$
>
>   ```math
>   \mathbb P^{\mathrm{df}}_jA(x) = -\frac{\epsilon_{jk}}{2\pi}\int_{\mathbb R^2}\frac{x^k-y^k}{|x-y|^2}\,F_{12}(y)\,dy\,.
>   ```
>
> - (b) If $`\partial^\ell A_\ell \in L^r(\mathbb R^2)`$, then for almost every $`x`$
>
>   ```math
>   \mathbb P^{\mathrm{cf}}_jA(x) = \frac1{2\pi}\int_{\mathbb R^2}\frac{x_j-y_j}{|x-y|^2}\,\partial^\ell A_\ell(y)\,dy\,.
>   ```
>
> Both integrals converge absolutely for almost every $`x`$.

*Lean proof.* [`BiotSavart.lean`](BiotSavart.lean).

- (a) `biot_savart`,
- (b) `helmholtz_cf_eq_gradInvLap`.

The convergence of the integrals is `integrable_newtonGrad_mul`. For the restriction $`r \lt 2`$ see Section [8](#sec-changes), item [4](#it-biotsavart). ∎

> <a id="lin-heat"></a>**Section 2.1 (Linear heat equation).** Let $`0 \lt \underline s \lt \infty`$. We say that $`\Phi`$ solves $`(\partial_s - \Delta)\Phi = \mathsf N`$ on $`[0,\underline s)\times\mathbb R^2`$ with $`\Phi_{|s=0} = \Phi_0`$ if $`\Phi_0 \in L^1_{\mathrm{loc}}(\mathbb R^2)`$, if $`\Phi`$ and $`\mathsf N`$ are integrable on $`(0,T)\times K`$ for all $`T \lt \underline s`$ and compact $`K`$, and if
>
> ```math
> \int_0^{\underline s}\!\!\int_{\mathbb R^2}\Phi\,(-\partial_s-\Delta)\eta\,dx\,ds = \int_{\mathbb R^2}\Phi_0\,\eta(0)\,dx + \int_0^{\underline s}\!\!\int_{\mathbb R^2}\mathsf N\,\eta\,dx\,ds \qquad \text{for all } \eta \in C^\infty_c((-\infty,\underline s)\times\mathbb R^2)\,.
> ```
>
> - (a) (Uniqueness). Two solutions with the same $`\Phi_0`$ and $`\mathsf N`$ agree almost everywhere, if each of them satisfies<a id="eq-gaussgrowth"></a>
>
>   ```math
>   \int_0^{\underline s}\!\!\int_{\mathbb R^2}e^{-c|x|^2}\,|\Phi(s,x)|\,dx\,ds \lt \infty \qquad \text{for some } c \in \mathbb R\,. \tag{3.2}
>   ```
>
> - (b) (Heat propagator). Let $`4c\underline s \lt 1`$ and $`e^{-c|x|^2}\Phi_0 \in L^1(\mathbb R^2)`$. Then $`\Phi(s) = e^{s\Delta}\Phi_0`$ solves the equation with $`\mathsf N = 0`$ and data $`\Phi_0`$. It satisfies [(3.2)](#eq-gaussgrowth), and $`e^{s\Delta}\Phi_0 \to \Phi_0`$ in $`L^1_{\mathrm{loc}}(\mathbb R^2)`$ as $`s \to 0^+`$.
>
> - (c) (Duhamel integral). Let $`4c\underline s \lt 1`$ and $`e^{-c|x|^2}\mathsf N \in L^1((0,\underline s)\times\mathbb R^2)`$. Then $`\Phi(s) = \int_0^se^{(s-s')\Delta}\mathsf N(s')\,ds'`$ solves the equation with data $`0`$. It satisfies [(3.2)](#eq-gaussgrowth), and $`\Phi(s) \to 0`$ in $`L^1_{\mathrm{loc}}(\mathbb R^2)`$ as $`s \to 0^+`$.
>
> - (d) If $`\Phi_0`$ and $`\mathsf N`$ are as in (b) and (c), then every solution with [(3.2)](#eq-gaussgrowth) is
>
>   ```math
>   \Phi(s) = e^{s\Delta}\Phi_0 + \int_0^se^{(s-s')\Delta}\mathsf N(s')\,ds'\,.
>   ```
>
> - (e) Let $`\Phi_0 \in L^1_{\mathrm{loc}}(\mathbb R^2)`$, let $`\mathsf N`$ be integrable on $`(0,T)\times K`$ for all $`T \lt \underline s`$ and compact $`K`$, and let $`\Phi \in L^1_{\mathrm{loc}}((0,\underline s)\times\mathbb R^2)`$. If $`(\partial_s-\Delta)\Phi = \mathsf N`$ in the sense of distributions on $`(0,\underline s)\times\mathbb R^2`$ and $`\Phi(s) \to \Phi_0`$ in $`L^1_{\mathrm{loc}}(\mathbb R^2)`$ as $`s \to 0^+`$, then $`\Phi`$ is a solution in the above sense.

*Lean proof.* [`HeatEquation.lean`](HeatEquation.lean) and the folder `HeatEquation`.

- (a) `IsHeatSolution.unique`, in [`HeatEquation/Unique.lean`](HeatEquation/Unique.lean),
- (b) `isHeatSolution_heat`, in [`HeatEquation/Homogeneous.lean`](HeatEquation/Homogeneous.lean),
- (c) `isHeatSolution_duhamel`, in [`HeatEquation/Duhamel.lean`](HeatEquation/Duhamel.lean),
- (d) `IsHeatSolution.eq_heat_add_duhamel`, in [`HeatEquation.lean`](HeatEquation.lean),
- (e) `isHeatSolution_of_hasTrace`, in [`HeatEquation/Trace.lean`](HeatEquation/Trace.lean).

The definition is `IsHeatSolution`, and [(3.2)](#eq-gaussgrowth) is `GaussGrowth`; it follows from [(2.1)](#eq-expgrowth) by `ExpGrowth.gaussGrowth`. If $`\Phi_0 \in L^q(\mathbb R^2)`$ for some $`1 \le q \le \infty`$, then (b) applies with every $`c \gt 0`$, so $`e^{s\Delta}\Phi_0`$ is the solution for all $`s \gt 0`$. For the need of [(3.2)](#eq-gaussgrowth) see Section [8](#sec-changes), item [3](#it-heat). ∎

<a id="sec-identities"></a>

## 4. Covariant identities and inequalities

In this section $`A, A'`$ are connection $`1`$-forms on a real normed space, $`\mathbf D, \mathbf D'`$ are the covariant derivatives, and $`\mathbf a,\mathbf b,\mathbf c`$ are arbitrary directions. The identities hold at a point, under the differentiability used in the formula.

> <a id="st-2-1"></a>**Lemma 2.1 (Gauge covariance).** Let $`\widetilde\Phi = e^{i\chi}\Phi`$ and $`\widetilde A = A + d\chi`$. Then
>
> - (a) $`F_{\mathbf a\mathbf b} = \widetilde F_{\mathbf a\mathbf b}`$, if $`A`$ is differentiable and $`\chi`$ is $`C^2`$ at the point,
> - (b) $`\mathbf D_{\mathbf a}\Phi = e^{-i\chi}\,\widetilde{\mathbf D}_{\mathbf a}\widetilde\Phi`$, if $`\Phi`$ and $`\chi`$ are differentiable at the point.

*Lean proof.* [`GaugeCovariance.lean`](GaugeCovariance.lean).

- (a) `curv_gaugeA`,
- (b) `covD_gauge`. ∎

> <a id="st-2-2"></a>**Lemma 2.2 (Covariant identities).** The following identities hold.
>
> - (a) $`[\mathbf D_{\mathbf a},\mathbf D_{\mathbf b}]\Phi = -iF_{\mathbf a\mathbf b}\Phi`$, for $`A`$ differentiable and $`\Phi \in C^2`$.
> - (b) $`\partial_{\mathbf a} F_{\mathbf b\mathbf c} = \partial_{\mathbf b} F_{\mathbf a\mathbf c} - \partial_{\mathbf c} F_{\mathbf a\mathbf b}`$, for $`A \in C^2`$.
> - (c) $`[\mathbf D_{\mathbf a},\mathbf D^j\mathbf D_j]\Phi = -2iF{}_{\mathbf a}{}^{j}\mathbf D_j\Phi - i\,\partial^jF_{\mathbf a j}\,\Phi`$, for $`A \in C^2`$ and $`\Phi \in C^3`$.
> - (d) $`\partial_{\mathbf a}(\overline\Phi\Psi) = \overline{\mathbf D_{\mathbf a}\Phi}\,\Psi + \overline\Phi\,\mathbf D_{\mathbf a}\Psi`$, for $`\Phi,\Psi`$ differentiable.

*Lean proof.* [`CovariantIdentities.lean`](CovariantIdentities.lean).

- (a) `covD_commutator`,
- (b) `bianchi`,
- (c) `covLap_commutator`, where the sum over $`j`$ runs over any finite family of directions,
- (d) `covD_product_rule`. ∎

> <a id="st-2-3"></a>**Lemma 2.3 (Diamagnetic and parabolic Bochner inequalities).**
>
> - (a) Let $`\Omega`$ be an open subset of a finite-dimensional space, let $`\mathbf a`$ be a direction, and let $`\mathbf D_{\mathbf a}\Phi`$ exist in the sense of distributions on $`\Omega`$, with $`\Phi, A_{\mathbf a}\Phi, \mathbf D_{\mathbf a}\Phi \in L^1_{\mathrm{loc}}(\Omega)`$. Then, in the sense of distributions on $`\Omega`$,
>
>   ```math
>   \partial_{\mathbf a}|\Phi| = \frac{\mathrm{Re}\bigl(\overline\Phi\,\mathbf D_{\mathbf a}\Phi\bigr)}{|\Phi|}\,, \qquad \bigl|\partial_{\mathbf a}|\Phi|\bigr| \le |\mathbf D_{\mathbf a}\Phi|\,,
>   ```
>
>   where the quotient is $`0`$ at the zeros of $`\Phi`$.
>
> - (b) Let $`\Omega \subseteq \mathbb R\times\mathbb R^2`$ be open, $`A \in C^1(\Omega)`$ and $`\Phi \in C^2(\Omega)`$. Then $`(\partial_s - \Delta)|\Phi| \le |(\mathbf D_s - \mathbf D^j\mathbf D_j)\Phi|`$ in the sense of distributions: for every $`0 \le \eta \in C^\infty_c(\Omega)`$,
>
>   ```math
>   \int |\Phi|\,(-\partial_s\eta - \Delta\eta)\,dx\,ds \le \int \bigl|(\mathbf D_s - \mathbf D^j\mathbf D_j)\Phi\bigr|\,\eta\,dx\,ds\,.
>   ```

*Lean proof.* [`Diamagnetic.lean`](Diamagnetic.lean) and [`ParabolicBochner.lean`](ParabolicBochner.lean).

- (a) `diamagnetic`, in [`Diamagnetic.lean`](Diamagnetic.lean),
- (b) `parabolic_bochner`, in [`ParabolicBochner.lean`](ParabolicBochner.lean).

The regularisation $`\sqrt{|\Phi|^2+\epsilon^2}`$ mentioned in the remark of the paper is carried out in full. ∎

> <a id="st-2-4"></a>**Corollary 2.4 (Parabolic maximum principle).** Let $`A \in C^1`$ and $`\Phi \in C^2`$ on $`(0,\underline s)\times\mathbb R^2`$. Suppose that $`\Phi`$ satisfies the growth condition [(2.1)](#eq-expgrowth) and that $`\Phi(s) \to \overline\Phi`$ in $`L^1_{\mathrm{loc}}(\mathbb R^2)`$ as $`s \to 0^+`$. Then for every $`0 \lt s \lt \underline s`$ and every $`x \in \mathbb R^2`$,
>
> ```math
> |\Phi(s,x)| \le \bigl(e^{s\Delta}|\overline\Phi|\bigr)(x) + \int_0^s \Bigl(e^{(s-s')\Delta}\bigl|(\mathbf D_s - \mathbf D^j\mathbf D_j)\Phi(s')\bigr|\Bigr)(x)\,ds'\,.
> ```
>
> The same inequality holds at $`s = \underline s`$ if $`\Phi`$ extends continuously to the point $`(\underline s,x)`$.

*Lean proof.* [`MaximumPrinciple.lean`](MaximumPrinciple.lean).

- (i) `parabolic_maximum_principle` for $`0 \lt s \lt \underline s`$,
- (ii) `parabolic_maximum_principle_endpoint` for $`s = \underline s`$.

The right-hand side may be infinite. For the growth condition see Section [8](#sec-changes), item [1](#it-growth). ∎

> <a id="st-2-5"></a>**Lemma 2.5 (Difference identities).** Write $`\delta A = A - A'`$, $`\delta\Phi = \Phi - \Phi'`$ and $`\delta(\mathbf D_{\mathbf a}\Phi) = \mathbf D_{\mathbf a}\Phi - \mathbf D'_{\mathbf a}\Phi'`$. The schematic identities of the paper hold in the following exact form.
>
> - (a) $`\delta(\mathbf D_{\mathbf a}\Phi) - \mathbf D_{\mathbf a}\delta\Phi = -i\,\delta A_{\mathbf a}\,\Phi'`$.
> - (b) $`\delta(\mathbf D^\ell\mathbf D_\ell\Phi) - \mathbf D^\ell\mathbf D_\ell\,\delta\Phi = -2i\,\delta A^\ell\,\mathbf D'_\ell\Phi' - i\,(\partial^\ell\delta A_\ell)\,\Phi' - \delta A^\ell\,\delta A_\ell\,\Phi'`$.
> - (c) $`\delta(\mathbf D_{\mathbf a}\Phi) = \partial_{\mathbf a}\delta\Phi - i\,\delta A_{\mathbf a}\,\Phi' - iA_{\mathbf a}\,\delta\Phi`$.
>
> Moreover, the symmetrised formula of the remark after this lemma reads
>
> ```math
> \begin{align*}
> & \mathbf D^\ell\mathbf D_\ell\Phi - {\mathbf D'}^\ell\mathbf D'_\ell\Phi' = \tfrac12\bigl(\mathbf D^\ell\mathbf D_\ell + {\mathbf D'}^\ell\mathbf D'_\ell\bigr)(\Phi - \Phi')\\
> &\qquad - \tfrac12i\,(A - A')^\ell(\mathbf D + \mathbf D')_\ell(\Phi + \Phi') - \tfrac12i\,\partial^\ell(A - A')_\ell\,(\Phi + \Phi')\,.
> \end{align*}
> ```

*Lean proof.* [`DifferenceIdentities.lean`](DifferenceIdentities.lean).

- (a) `diff_covD_commutator`,
- (b) `diff_covLap_commutator`,
- (c) `diff_covD`.

The symmetrised formula is `diff_covLap_symm`. Here $`A, A'`$ are differentiable, and $`\Phi,\Phi'`$ are $`C^1`$ in (a) and (c) and $`C^2`$ in (b) and the symmetrised formula. ∎

<a id="sec-sobolev"></a>

## 5. Magnetic Sobolev estimates

Throughout this section $`A \in L^2_{\mathrm{loc}}(\mathbb R^2)`$, and covariant derivatives are weak. All constants are independent of $`A`$.

> <a id="st-2-6"></a>**Lemma 2.6 (Magnetic Bethuel-Smets and Agmon inequalities).**
>
> - (a) If $`\Phi \in X^2_A(\mathbb R^2)`$, then $`\|\mathbf D\Phi\|_{L^4_x} \lesssim \|\Phi\|_{L^\infty_x}^{\frac12}\,\bigl\| \mathbf D^{(2)}\Phi \bigr\|_{L^2_x}^{\frac12}`$.
> - (b) If $`\Phi \in H^2_A(\mathbb R^2)`$, then $`\|\Phi\|_{L^\infty_x} \lesssim \|\Phi\|_{L^2_x}^{\frac12}\,\bigl\| \mathbf D^{(2)}\Phi \bigr\|_{L^2_x}^{\frac12}`$.

*Lean proof.* [`MagneticInterpolation.lean`](MagneticInterpolation.lean).

- (a) `magnetic_bethuel_smets`,
- (b) `magnetic_agmon`. ∎

> <a id="st-2-7"></a>**Lemma 2.7 (Magnetic Gagliardo-Nirenberg interpolation inequalities).**
>
> - (a) Let $`0 \le j \le n`$ and $`\Phi \in H^n_A(\mathbb R^2)`$. Then
>
>   ```math
>   \bigl\| \mathbf D^{(j)}\Phi \bigr\|_{L^2_x} \le 2^j\,\|\Phi\|_{L^2_x}^{1-\frac jn}\,\bigl\| \mathbf D^{(n)}\Phi \bigr\|_{L^2_x}^{\frac jn}\,.
>   ```
>
>   The constant $`2^j`$ can be replaced by $`1`$ if $`\|\mathbf D^{(m)}\Phi\|_{L^2_x}`$ denotes the *maximum*, instead of the sum, over all words of length $`m`$.
>
> - (b) Let $`1 \le j \le n`$, and let $`\mathbf D\Phi \in H^{n-1}_A(\mathbb R^2)`$. Then
>
>   ```math
>   \bigl\| \mathbf D^{(j)}\Phi \bigr\|_{L^{2n/j}_x} \lesssim_{n,j} \|\mathbf D\Phi\|_{L^2_x}^{1-\frac jn}\,\bigl\| \mathbf D^{(n)}\Phi \bigr\|_{L^2_x}^{\frac jn}\,.
>   ```
>
> - (c) Let $`n \ge 0`$, $`2 \le p \le \infty`$, and let $`\mathbf D^{(m)}\Phi \in L^2(\mathbb R^2)`$ for $`m = n, n+1, n+2`$. Then
>
>   ```math
>   \bigl\| \mathbf D^{(n)}\Phi \bigr\|_{L^p_x} \lesssim \bigl\| \mathbf D^{(n)}\Phi \bigr\|_{L^2_x}^{\frac12+\frac1p}\,\bigl\| \mathbf D^{(n+2)}\Phi \bigr\|_{L^2_x}^{\frac12-\frac1p}\,.
>   ```

*Lean proof.* [`MagneticInterpolation.lean`](MagneticInterpolation.lean).

- (a) `magnetic_L2_interpolation`, and `magnetic_L2_interpolation_sup` for the maximum over words,
- (b) `magnetic_gagliardo_nirenberg`,
- (c) `magnetic_Lp_interpolation`.

Part (c) is not stated in the paper; it is the inequality at fixed heat-time behind [Lemma 2.10](#st-2-10). When $`n = j = 0`$, the exponent $`\frac jn`$ is read as $`0`$. ∎

> <a id="st-2-8"></a>**Lemma 2.8 (Sobolev-type inequality).** Suppose that $`\mathbf D\Phi, \mathbf D^{(2)}\Phi \in L^2(\mathbb R^2)`$ and $`1 - |\Phi|^2 \in L^2(\mathbb R^2)`$. Then $`\Phi`$ is bounded, and
>
> ```math
> \|\Phi\|_{L^\infty_x} \lesssim 1 + \bigl\| 1 - |\Phi|^2 \bigr\|_{L^2_x}^{\frac13}\,\bigl\| \mathbf D^{(2)}\Phi \bigr\|_{L^2_x}^{\frac13}\,.
> ```

*Lean proof.* [`MagneticInterpolation.lean`](MagneticInterpolation.lean). `magnetic_sobolev_Linfty`. The paper assumes $`\Phi \in X^2_A(\mathbb R^2)`$. In Lean, boundedness is a conclusion and not a hypothesis, so the lemma applies directly to finite-energy fields with $`\mathbf D^{(2)}\Phi \in L^2`$. ∎

> <a id="st-2-9"></a>**Lemma 2.9 (Scalar field decomposition).** Let $`\Phi \in L^1_{\mathrm{loc}}(\mathbb R^2)`$ satisfy $`1 - |\Phi|^2 \in L^2(\mathbb R^2)`$. Then there exist $`f`$ and $`g`$ with $`\Phi = f + g`$ and
>
> ```math
> \|f\|_{L^\infty_x} \le 3\,, \qquad \|g\|_{L^2_x} \le \bigl\| 1 - |\Phi|^2 \bigr\|_{L^2_x}\,.
> ```
>
> Furthermore, for *every* connection $`A`$ such that $`\mathbf D\Phi \in L^2(\mathbb R^2)`$, the same $`f`$ and $`g`$ satisfy
>
> ```math
> \|f\|_{X^1_A} \lesssim 1 + \|\mathbf D\Phi\|_{L^2_x}\,, \qquad \|g\|_{H^1_A} \lesssim \bigl\| 1 - |\Phi|^2 \bigr\|_{L^2_x} + \|\mathbf D\Phi\|_{L^2_x}\,.
> ```

*Lean proof.* [`ScalarDecomposition.lean`](ScalarDecomposition.lean). `scalar_field_decomposition`. No local integrability of $`A`$ itself is needed here, only that of $`A\Phi`$. ∎

<a id="sec-parabolic"></a>

## 6. Abstract parabolic theory

The standing conventions are those of Section [2](#sec-conventions): fields are smooth on the open slab $`(0,\underline s)\times\mathbb R^2`$, norms in $`s`$ are taken over $`(0,\underline s)`$, and overlines denote initial data at $`s = 0`$.

> <a id="st-2-10"></a>**Lemma 2.10 (Parabolic interpolation lemma).** Let $`0 \le \mathcal K \le \infty`$, $`2 \le p, q \le \infty`$ and $`n \in \mathbb N_0`$. If
>
> ```math
> \bigl\| (s^{\frac12}\mathbf D)^{(m)}\mathsf U \bigr\|_{L^{q}_{\frac{ds}{s}} L^2_x} \le \mathcal K \quad \text{for } m \le n+2\,, \qquad\text{then}\qquad \bigl\| s^{\frac12-\frac1p}(s^{\frac12}\mathbf D)^{(n)}\mathsf U \bigr\|_{L^{q}_{\frac{ds}{s}} L^p_x} \lesssim \mathcal K\,.
> ```
>
> The same holds with the supremum norm $`L^\infty_s`$ in place of $`L^{q}_{\frac{ds}{s}}`$ on both sides.

*Lean proof.* [`ParabolicInterpolation.lean`](ParabolicInterpolation.lean).

- (i) `parabolic_interpolation` for the norms $`L^{q}_{\frac{ds}{s}}`$,
- (ii) `parabolic_interpolation_sup` for the supremum norm $`L^\infty_s`$.

The implicit constant is universal, and only the orders $`m \le n+2`$ enter. ∎

> <a id="st-2-11"></a>**Lemma 2.11 (Abstract bilinear interpolation).** Let $`s \gt 0`$ and $`\mathsf U,\mathsf V \in L^2(\mathbb R^2)`$, and let $`\mathsf D`$, $`\widetilde{\mathsf D}`$ be covariant derivatives with respect to two arbitrary connections. Then
>
> ```math
> \bigl\| s^{\frac12}\cdot\mathsf U\cdot\mathsf V \bigr\|_{L^2_x} \lesssim \bigl\| (s^{\frac12}\mathsf D)\mathsf U \bigr\|_{L^2_x}\,\|\mathsf V\|_{L^2_x} + \|\mathsf U\|_{L^2_x}\,\bigl\| (s^{\frac12}\widetilde{\mathsf D})\mathsf V \bigr\|_{L^2_x}\,.
> ```

*Lean proof.* [`BilinearInterpolation.lean`](BilinearInterpolation.lean). `bilinear_interpolation`. The two connections are independent, so mixed products such as $`\mathbf D\phi\cdot\nabla F_{12}`$ are covered. For the hypothesis $`\mathsf U,\mathsf V \in L^2`$ see Section [8](#sec-changes), item [5](#it-bilinear). ∎

> <a id="st-2-12"></a>**Lemma 2.12 (Yang-Mills heat flow).** Let $`A`$ be a smooth solution of $`F_{sj} = \partial^\ell F_{\ell j}`$ on $`(0,\underline s)\times\mathbb R^2`$, and let $`1 \le p \lt \infty`$.
>
> - (a) $`(\partial_s - \Delta)F_{12} = 0`$. If $`A_x(s) = \mathbb P^{\mathrm{df}} A_x(s) + \mathbb P^{\mathrm{cf}} A_x(s)`$ in $`L^p(\mathbb R^2)`$ for each $`s`$, with $`\mathbb P^{\mathrm{df}} A_x`$ measurable in $`(s,x)`$ and $`\mathbb P^{\mathrm{df}} A_x \in L^1_{\mathrm{loc}}((0,\underline s);L^p)`$, then $`(\partial_s - \Delta)\mathbb P^{\mathrm{df}} A_x = 0`$ in the sense of distributions on $`(0,\underline s)\times\mathbb R^2`$.
> - (b) $`\partial^jF_{sj} = 0`$. If in addition $`A_s = 0`$ and $`A_x(s) = \mathbb P^{\mathrm{df}} A_x(s) + \mathbb P^{\mathrm{cf}} A_x(s)`$ in $`L^p(\mathbb R^2)`$ for each $`s`$, then $`\mathbb P^{\mathrm{cf}} A_x(s) = \mathbb P^{\mathrm{cf}} A_x(s')`$ almost everywhere for all $`s,s' \in (0,\underline s)`$. If moreover $`A_x(s) \to \overline A_x`$ in $`L^1_{\mathrm{loc}}`$ as $`s \to 0^+`$ and $`\overline A_x = \mathbb P^{\mathrm{df}}\overline A_x + \mathbb P^{\mathrm{cf}}\overline A_x`$ in $`L^p(\mathbb R^2)`$, then $`\mathbb P^{\mathrm{cf}} A_x(s) = \mathbb P^{\mathrm{cf}}\overline A_x`$ for all $`s \in (0,\underline s)`$.
> - (c) $`[\mathbf D_j, \mathbf D_s - \mathbf D^\ell\mathbf D_\ell]\,\mathsf U = 2iF{}_{j}{}^{\ell}\mathbf D_\ell\mathsf U`$.

*Lean proof.* [`YangMillsHeatFlow.lean`](YangMillsHeatFlow.lean), [`HelmholtzTransport.lean`](HelmholtzTransport.lean) and [`HelmholtzTransport/DivFree.lean`](HelmholtzTransport/DivFree.lean).

- (a) `magField_heat`; for $`\mathbb P^{\mathrm{df}} A_x`$, `helmholtz_df_heat`, in [`HelmholtzTransport/DivFree.lean`](HelmholtzTransport/DivFree.lean),
- (b) `curv_es_div_free`; for $`\mathbb P^{\mathrm{cf}} A_x`$, `helmholtz_cf_transport` and `helmholtz_cf_transport_zero`, in [`HelmholtzTransport.lean`](HelmholtzTransport.lean),
- (c) `parOp_commutator`.

The theorems about $`F`$ and $`\mathsf U`$ are in [`YangMillsHeatFlow.lean`](YangMillsHeatFlow.lean). No gauge condition is used in (a) and (c). For the projections see the next paragraph. ∎

**The projections.** The decomposition in (a) and (b) is the one of Section [3](#sec-linear). For $`1 \lt p \lt \infty`$ it exists whenever $`A_x(s) \in L^p(\mathbb R^2)`$, by the [Helmholtz decomposition](#lin-helmholtz).

> <a id="st-2-13"></a>**Lemma 2.13 (Properties of the linear heat propagator).**
>
> - (a) For $`1 \le q \le p \le \infty`$, $`n \in \mathbb N_0`$, $`u_0 \in L^q(\mathbb R^2)`$ and $`s \gt 0`$, $`\bigl\| s^{\frac1q-\frac1p}(s^{\frac12}\nabla)^{(n)}e^{s\Delta}u_0 \bigr\|_{L^p_x} \lesssim_n \|u_0\|_{L^q_x}`$.
> - (b) For $`2 \le p \le \infty`$, $`n \in \mathbb N_0`$ with $`(p,n) \ne (2,0)`$ and $`u_0 \in L^2(\mathbb R^2)`$, with $`s`$ ranging over $`(0,\infty)`$, $`\bigl\| s^{\frac12-\frac1p}(s^{\frac12}\nabla)^{(n)}e^{s\Delta}u_0 \bigr\|_{L^{2}_{\frac{ds}{s}} L^p_x} \lesssim_{n,p} \|u_0\|_{L^2_x}`$.

*Lean proof.* [`HeatPropagator.lean`](HeatPropagator.lean).

- (a) `heat_smoothing`, with a constant that does not depend on $`p, q`$,
- (b) `heat_strichartz`. ∎

> <a id="st-2-14"></a>**Proposition 2.14 (Magnetic field smoothing).** Let $`A`$ be a smooth solution of the Yang-Mills heat flow on $`(0,\underline s)\times\mathbb R^2`$ with $`F_{12} \in L^2((0,\underline s)\times\mathbb R^2)`$ and $`F_{12}(s) \to \overline F_{12}`$ in $`L^2_{\mathrm{loc}}(\mathbb R^2)`$ as $`s \to 0^+`$. Let $`2 \le p \le \infty`$ and $`n \in \mathbb N_0`$. Then
>
> ```math
> \begin{align*}
> \bigl\| s^{\frac12-\frac1p}(s^{\frac12}\nabla)^{(n)}F_{12} \bigr\|_{L^\infty_sL^p_x} &\lesssim_n \bigl\| \overline F_{12} \bigr\|_{L^2_x}\,,\\
> \bigl\| s^{\frac12-\frac1p}(s^{\frac12}\nabla)^{(n)}F_{12} \bigr\|_{L^{2}_{\frac{ds}{s}} L^p_x} &\lesssim_{p,n} \bigl\| \overline F_{12} \bigr\|_{L^2_x}\,, \qquad (p,n) \ne (2,0)\,.
> \end{align*}
> ```
>
> Moreover, if $`\overline F_{12} \in L^2(\mathbb R^2)`$, then $`F_{12}(s) = e^{s\Delta}\overline F_{12}`$ for all $`s \in (0,\underline s)`$.

*Lean proof.* [`MagneticFieldSmoothing.lean`](MagneticFieldSmoothing.lean).

- (i) `magField_smoothing` for the first estimate,
- (ii) `magField_strichartz` for the second estimate,
- (iii) `magField_eq_heat` for the last claim.

The constants do not depend on $`\underline s`$, so the estimates on $`(0,\infty)`$ follow by letting $`\underline s \to \infty`$. ∎

> <a id="st-2-15"></a>**Lemma 2.15 (Energy and smoothing estimates).** Let $`\mathsf U`$ be smooth on $`(0,\underline s)\times\mathbb R^2`$ and set $`\mathsf N = (\mathbf D_s - \mathbf D^\ell\mathbf D_\ell)\mathsf U`$.
>
> - (a) (Energy estimate). Let $`A`$ be any smooth connection. If $`\mathsf U \in L^2((0,\underline s)\times\mathbb R^2)`$ and $`\mathsf U(s) \to \overline{\mathsf U}`$ in $`L^2_{\mathrm{loc}}`$, then
>
>   ```math
>   \bigl\| \mathsf U \bigr\|_{L^\infty_sL^2_x} + \bigl\| (s^{\frac12}\mathbf D)\mathsf U \bigr\|_{L^{2}_{\frac{ds}{s}} L^2_x} \lesssim \bigl\| \overline{\mathsf U} \bigr\|_{L^2_x} + \bigl\| s\,\mathsf N \bigr\|_{L^{1}_{\frac{ds}{s}} L^2_x}\,.
>   ```
>
> - (b) (Weighted energy estimate). Let $`A`$ be any smooth connection, and let $`\gamma \gt 0`$. Then
>
>   ```math
>   \bigl\| s^\gamma\mathsf U \bigr\|_{L^\infty_sL^2_x} + \bigl\| s^\gamma(s^{\frac12}\mathbf D)\mathsf U \bigr\|_{L^{2}_{\frac{ds}{s}} L^2_x} \lesssim \gamma^{\frac12}\bigl\| s^\gamma\mathsf U \bigr\|_{L^{2}_{\frac{ds}{s}} L^2_x} + \bigl\| s^{\gamma+1}\mathsf N \bigr\|_{L^{1}_{\frac{ds}{s}} L^2_x}\,,
>   ```
>
>   with a constant independent of $`\gamma`$.
>
> Suppose from now on that $`A`$ solves the Yang-Mills heat flow, with $`F_{12}`$ as in [Proposition 2.14](#st-2-14) and $`\|\overline F_{12}\|_{L^2_x} \le \underline s^{-\frac12}`$.
>
> - (c) (Commuted equation). For every word $`J`$ of length $`n`$ there are coefficients $`c_{a,b} \in \mathbb C`$, depending only on $`J`$ and vanishing unless $`|a| + |b| = n`$ and $`|b| \ne 0`$, such that
>
>   ```math
>   (\mathbf D_s - \mathbf D^\ell\mathbf D_\ell)\mathbf D_J\mathsf U = \sum_{a,b}c_{a,b}\,\partial_aF_{12}\,\mathbf D_b\mathsf U + \mathbf D_J\mathsf N\,.
>   ```
>
>   This does not use the smallness of $`\overline F_{12}`$.
>
> - (d) (Smoothing estimate). Let $`n \in \mathbb N_0`$. If $`\mathsf U \in L^2((0,\underline s)\times\mathbb R^2)`$ and $`\mathsf U(s) \to \overline{\mathsf U}`$ in $`L^2_{\mathrm{loc}}`$, then
>
>   ```math
>   \bigl\| (s^{\frac12}\mathbf D)^{(n)}\mathsf U \bigr\|_{L^\infty_sL^2_x} + \bigl\| (s^{\frac12}\mathbf D)^{(n+1)}\mathsf U \bigr\|_{L^{2}_{\frac{ds}{s}} L^2_x} \lesssim_n \bigl\| \overline{\mathsf U} \bigr\|_{L^2_x} + \bigl\| s(s^{\frac12}\mathbf D)^{(\le n)}\mathsf N \bigr\|_{L^{1}_{\frac{ds}{s}} L^2_x}\,.
>   ```
>
> - (e) (Dyadic smoothing estimate). Let $`n \in \mathbb N_0`$, $`\gamma \in \mathbb R`$ and $`0 \lt s' \lt \underline s`$. If $`\mathsf U \in L^2((\frac12s',s')\times\mathbb R^2)`$, then
>
>   ```math
>   \bigl\| {s'}^\gamma({s'}^{\frac12}\mathbf D)^{(n)}\mathsf U(s') \bigr\|_{L^2_x} \lesssim_{n,\gamma} \bigl\| {s'}^\gamma\mathsf U(\tfrac12s') \bigr\|_{L^2_x} + \bigl\| s^{1+\gamma}(s^{\frac12}\mathbf D)^{(\le n)}\mathsf N \bigr\|_{L^{2}_{\frac{ds}{s}} L^2_x([\frac12s',s'])}\,.
>   ```

*Lean proof.* [`ParabolicEnergy.lean`](ParabolicEnergy.lean), [`Parabolic/Commuted.lean`](Parabolic/Commuted.lean) and [`ParabolicSmoothing.lean`](ParabolicSmoothing.lean).

- (a) `parabolic_energy`, in [`ParabolicEnergy.lean`](ParabolicEnergy.lean),
- (b) `parabolic_weighted_energy`, in [`ParabolicEnergy.lean`](ParabolicEnergy.lean),
- (c) `parOp_iterCovD`, in [`Parabolic/Commuted.lean`](Parabolic/Commuted.lean),
- (d) `parabolic_smoothing`, in [`ParabolicSmoothing.lean`](ParabolicSmoothing.lean),
- (e) `parabolic_dyadic_smoothing`, in [`ParabolicSmoothing.lean`](ParabolicSmoothing.lean).

In (a) and (b) neither the Yang-Mills heat flow nor smallness of $`\overline F_{12}`$ is needed. ∎

> <a id="st-2-16"></a>**Lemma 2.16 (Abstract parabolic difference estimate).** Let $`A, A'`$ be solutions of the Yang-Mills heat flow in caloric gauge, with $`F_{12}, F'_{12}`$ as in [Proposition 2.14](#st-2-14) and $`\|\overline F_{12}\|_{L^2_x}, \|\overline F{}'_{12}\|_{L^2_x} \le \underline s^{-\frac12}`$. Suppose that $`A_x(s) \to \overline A_x`$ and $`A'_x(s) \to \overline A{}'_x`$ in $`L^1_{\mathrm{loc}}(\mathbb R^2)`$, and that $`\delta\overline A = \overline A - \overline A{}'`$ has weak derivatives $`\nabla\delta\overline A`$. Let $`\mathsf N = (\mathbf D_s - \mathbf D^\ell\mathbf D_\ell)\mathsf U`$ and $`\mathsf N' = (\mathbf D'_s - {\mathbf D'}^\ell\mathbf D'_\ell)\mathsf U'`$.
>
> - (a) (Commuted difference equation). For every word $`J`$ of length $`n`$ there are coefficients $`c_{a,b} \in \mathbb C`$ as in [Lemma 2.15](#st-2-15) (c), depending only on $`J`$ and vanishing unless $`|a| + |b| = n`$ and $`|b| \ne 0`$, such that
>
>   ```math
>   \begin{align*}
>   (\mathbf D_s - \mathbf D^\ell\mathbf D_\ell)\,\delta\mathbf D_J\mathsf U ={}& -2i\,\delta A^\ell\,\mathbf D'_\ell\mathbf D'_J\mathsf U' - i\,(\partial^\ell\delta A_\ell)\,\mathbf D'_J\mathsf U' - \delta A^\ell\,\delta A_\ell\,\mathbf D'_J\mathsf U'\\
>   &+ \sum_{a,b}c_{a,b}\,\partial_a\delta F_{12}\,\mathbf D'_b\mathsf U' + \sum_{a,b}c_{a,b}\,\partial_aF_{12}\,\delta\mathbf D_b\mathsf U + \delta\mathbf D_J\mathsf N\,.
>   \end{align*}
>   ```
>
> - (b) (Difference estimate). Let $`n \in \mathbb N_0`$ and $`0 \lt \mathcal K \lt \infty`$, let $`\mathsf U(s) \to \overline{\mathsf U}`$ and $`\mathsf U'(s) \to \overline{\mathsf U}{}'`$ in $`L^2_{\mathrm{loc}}(\mathbb R^2)`$, and suppose that
>
>   ```math
>   \bigl\| s^{\frac18}(s^{\frac12}\mathbf D)^{(m)}\mathsf U \bigr\|_{L^\infty_sL^2_x} + \bigl\| s^{\frac18}(s^{\frac12}\mathbf D')^{(m)}\mathsf U' \bigr\|_{L^\infty_sL^2_x} \le \mathcal K \qquad \text{for } m \le n+2\,.
>   ```
>
>   Then
>
>   ```math
>   \begin{align*}
>   \bigl\| \delta(s^{\frac12}\mathbf D)^{(n)}\mathsf U \bigr\|_{L^\infty_sL^2_x} &+ \bigl\| \delta(s^{\frac12}\mathbf D)^{(n+1)}\mathsf U \bigr\|_{L^{2}_{\frac{ds}{s}} L^2_x}\\
>   &\lesssim_n \bigl\| \delta\overline{\mathsf U} \bigr\|_{L^2_x} + \bigl\| s\,\delta(s^{\frac12}\mathbf D)^{(\le n)}\mathsf N \bigr\|_{L^{1}_{\frac{ds}{s}} L^2_x}\\
>   &\quad + \underline s^{\frac18}\cdot\mathcal K\cdot\Bigl(\bigl\| \delta\overline A \bigr\|_{L^4_x} + \underline s^{\frac14}\bigl(\bigl\| \overline A \bigr\|_{L^4_x} + \bigl\| \overline A{}' \bigr\|_{L^4_x}\bigr)\bigl\| \delta\overline A \bigr\|_{L^4_x} + \underline s^{\frac14}\bigl\| \nabla\delta\overline A \bigr\|_{L^2_x}\Bigr)\,.
>   \end{align*}
>   ```

*Lean proof.* [`Parabolic/Commuted.lean`](Parabolic/Commuted.lean) and [`ParabolicDifference.lean`](ParabolicDifference.lean).

- (a) `parOp_iterCovD_diff`, in [`Parabolic/Commuted.lean`](Parabolic/Commuted.lean),
- (b) `parabolic_difference`, in [`ParabolicDifference.lean`](ParabolicDifference.lean).

For the role of $`\overline A{}'`$, the constant and the bound on $`\delta A(s)`$ see Section [8](#sec-changes), item [7](#it-difference). ∎

<a id="sec-support"></a>

## 7. Supporting results

The proofs above rest on some standard facts that Mathlib does not contain in the form needed. They are proved in the subfolders of `css_gwp/Magnetic`, and the main ones are the following. Derivatives are weak unless the contrary is said.

- (a) **Product rule.** Let $`B`$ be a bilinear map on finite dimensional spaces, and let $`\partial_vf = f'`$ and $`\partial_vg = g'`$ on an open set $`\Omega`$. If $`|f||g|`$, $`|f'||g|`$ and $`|f||g'|`$ are in $`L^1_{\mathrm{loc}}(\Omega)`$, then $`\partial_vB(f,g) = B(f',g) + B(f,g')`$ on $`\Omega`$. [`Analysis/WeakDeriv/Product.lean`](Analysis/WeakDeriv/Product.lean): `HasWeakDeriv.bilin`.

- (b) **Chain rule.** If $`\partial_v\Phi = \Psi`$ on $`\Omega`$ and $`T`$ is a $`C^1`$ map with bounded derivative, then $`\partial_vT(\Phi) = DT(\Phi)[\Psi]`$ on $`\Omega`$. [`Analysis/WeakDeriv/Approx.lean`](Analysis/WeakDeriv/Approx.lean): `HasWeakDeriv.comp_smooth`.

- (c) **Classical and weak covariant derivatives agree** for smooth $`A`$ and $`\Phi`$. [`Analysis/CovJet.lean`](Analysis/CovJet.lean): `isCovJet_of_contDiff`.

- (d) **Density.** $`C^\infty_c(\mathbb R^2)`$ is dense in $`H^1(\mathbb R^2)`$. [`Analysis/H1Density.lean`](Analysis/H1Density.lean): `h1_density`.

- (e) **Scalar Sobolev inequalities.** For real-valued $`u`$,

  ```math
  \begin{align*}
  \|u\|_{L^p} &\lesssim_p \|u\|_{L^2}^{\frac2p}\,\|\nabla u\|_{L^2}^{1-\frac2p} && \text{for } 2 \le p \lt \infty \text{ and } u \in H^1(\mathbb R^2)\,,\\
  \|u\|_{L^\infty} &\lesssim \|u\|_{L^4}^{\frac12}\,\|\nabla u\|_{L^4}^{\frac12} && \text{for } u, \nabla u \in L^4(\mathbb R^2)\,,\\
  \|u\|_{L^2} &\lesssim \|\nabla u\|_{L^1} && \text{for } u, \nabla u \in L^1(\mathbb R^2)\,.
  \end{align*}
  ```

  [`Analysis/SobolevScalar.lean`](Analysis/SobolevScalar.lean): `gn_scalar`, `sobolev_scalar_Linfty`, `sobolev_scalar_W11`.

- (f) **Covariant integration by parts.** If $`A \in L^2_{\mathrm{loc}}(\mathbb R^2)`$, and $`W, \mathbf D_\ell W, \mathbf D_\ell\mathbf D_kW \in L^2(\mathbb R^2)`$ for $`\ell = 1,2`$, then $`\|\mathbf D_kW\|_{L^2}^2 \le \|W\|_{L^2}\,\|\mathbf D_k\mathbf D_kW\|_{L^2}`$. [`Analysis/MagneticJet.lean`](Analysis/MagneticJet.lean): `eLpNorm_covD_sq_le`.

- (g) **Liouville theorem.** If $`h \in L^p(\mathbb R^2)`$ with $`1 \le p \lt \infty`$ and $`\Delta h = 0`$ in the sense of distributions, then $`h = 0`$ almost everywhere. [`Analysis/Liouville.lean`](Analysis/Liouville.lean): `ae_eq_zero_of_weakly_harmonic`.

- (h) **The heat propagator.** For $`f \in L^q(\mathbb R^2)`$, $`1 \le q \le \infty`$, the function $`e^{s\Delta}f`$ is smooth in $`(s,x)`$ for $`s \gt 0`$, solves the heat equation, and satisfies $`e^{s\Delta}e^{s'\Delta}f = e^{(s+s')\Delta}f`$. For $`f \in L^2(\mathbb R^2)`$, $`e^{s\Delta}f \to f`$ in $`L^2(\mathbb R^2)`$ as $`s \to 0^+`$. [`Heat/HeatOp.lean`](Heat/HeatOp.lean): `contDiffOn_heat`, `hasDerivAt_heat_time`, `heat_heat`; [`Heat/Initial.lean`](Heat/Initial.lean): `tendsto_eLpNorm_heat_sub`.

- (i) <a id="sup-embedding"></a> **Bilinear estimate for the heat flow.** For $`1 \lt p \lt \infty`$, $`\frac1p + \frac1q = 1`$ and $`j,k \in \{1,2\}`$,

  ```math
  \int_0^\infty\!\!\int_{\mathbb R^2}\bigl|\partial_je^{t\Delta}f\bigr|\,\bigl|\partial_ke^{t\Delta}g\bigr|\,dx\,dt \lesssim_p \|f\|_{L^p}\,\|g\|_{L^q}\,.
  ```

  This replaces the Calderón-Zygmund theory in the $`L^p`$-bound for the Helmholtz projections, because for $`A \in L^2(\mathbb R^2 \to \mathbb R^2)`$ and $`g \in L^1 \cap L^2(\mathbb R^2)`$

  ```math
  \Bigl|\int_{\mathbb R^2}\mathbb P^{\mathrm{cf}}_jA\;g\,dx\Bigr| \le 2\sum_k\int_0^\infty\!\!\int_{\mathbb R^2}\bigl|\partial_ke^{t\Delta}A_k\bigr|\,\bigl|\partial_je^{t\Delta}g\bigr|\,dx\,dt\,.
  ```

  The first estimate follows from the heat equation for $`Q(e^{t\Delta}f,e^{t\Delta}g)`$, where $`Q`$ is an explicit Bellman function: for $`p \ge 2`$ it is a smooth regularisation of $`K(|u|^p+|v|^q) + u^2(|u|^p+|v|^q)^{1-\frac2p}`$. [`LpTheory/HeatEmbedding.lean`](LpTheory/HeatEmbedding.lean): `bilinear_heat_embedding`; [`LpTheory/HeatPairing.lean`](LpTheory/HeatPairing.lean): `IsHelmholtz.enorm_integral_cf_mul_le`.

- (j) **Weak Poincaré lemma.** Every curl-free vector field in $`L^1_{\mathrm{loc}}(\mathbb R^2)`$ is the weak gradient of a function in $`L^1_{\mathrm{loc}}(\mathbb R^2)`$. [`Analysis/WeakPoincare.lean`](Analysis/WeakPoincare.lean): `exists_hasWeakDeriv_of_curl_free`.

- (k) **Localised energy estimate.** This is the energy estimate of [Lemma 2.15](#st-2-15) with a spatial cutoff and an explicit error. Parts (a) and (b) of that lemma follow by removing the cutoff. [`Parabolic/EnergyLimit.lean`](Parabolic/EnergyLimit.lean): `cutoff_energy_norm`.

- (l) **Bounds for $`\delta A(s)`$ in caloric gauge**, as in Section [8](#sec-changes), item [7](#it-difference). [`Parabolic/DiffConnection.lean`](Parabolic/DiffConnection.lean): `diff_connection_bounds`.

<a id="sec-changes"></a>

## 8. Hidden assumptions

The items below are the hypotheses and conventions that the formal statements make explicit, with the reason for each.

### 8.1. Hypotheses that the paper leaves implicit

1. <a id="it-growth"></a> **Growth at spatial infinity.** [Corollary 2.4](#st-2-4), [Proposition 2.14](#st-2-14) and the estimates of [Lemma 2.15](#st-2-15) involving initial data are false for arbitrary smooth solutions. Tychonoff's non-zero smooth solution $`f`$ of the heat equation with zero initial data contradicts [Corollary 2.4](#st-2-4) and the energy estimate for $`A = 0`$. The connection with $`A_s = 0`$ and $`A_j(s) = \int_0^s\partial^\ell F_{\ell j}\,ds'`$, $`F_{12} = f`$, contradicts [Proposition 2.14](#st-2-14). We assume [(2.1)](#eq-expgrowth) for the maximum principle and square integrability on the slab for the $`L^2`$-estimates. We found no application in the paper where these conditions fail. The weighted energy estimate needs no such hypothesis, because its right-hand side already contains $`\|s^\gamma\mathsf U\|_{L^{2}_{\frac{ds}{s}} L^2_x}`$.

2. <a id="it-trace"></a> **Initial data.** The paper does not say in which sense the data at $`s = 0`$ are attained. Convergence in $`L^2_{\mathrm{loc}}(\mathbb R^2)`$ suffices for the $`L^2`$-estimates, and convergence in $`L^1_{\mathrm{loc}}(\mathbb R^2)`$ suffices for the maximum principle and for the connection. In particular, no smoothness up to $`s = 0`$ is needed.

3. <a id="it-heat"></a> **The heat equation in Section 2.1.** For $`\Phi_0 \in L^1_{\mathrm{loc}}(\mathbb R^2)`$ the convolution with the heat kernel may diverge, for example for $`\Phi_0 = e^{|x|^3}`$, and by item [1](#it-growth) solutions are not unique without a growth condition. We assume [(3.2)](#eq-gaussgrowth), and that the data and the forcing are integrable against $`e^{-c|x|^2}`$ with $`4c\underline s \lt 1`$. The last condition cannot be relaxed to $`4c\underline s \gt 1`$: for $`\Phi_0 = e^{c'|x|^2}`$ with $`\frac1{4\underline s} \lt c' \lt c`$, the integral defining $`e^{s\Delta}\Phi_0`$ diverges for $`\frac1{4c'} \le s \lt \underline s`$. All data in $`L^q(\mathbb R^2)`$, $`1 \le q \le \infty`$, are covered for every $`\underline s`$.

4. <a id="it-biotsavart"></a> **The Biot-Savart law in Section 2.1.** For $`A \in L^p(\mathbb R^2)`$ the magnetic field $`F_{12}`$ is in general only a distribution, so $`\Delta^{-1}F_{12}`$ needs a definition; see the [formulas](#lin-potential) with $`\Delta^{-1}`$. The integral formula needs decay of $`F_{12}`$. We assume $`F_{12} \in L^r(\mathbb R^2)`$ with $`1 \le r \lt 2`$. For $`r = 2`$ the integral need not converge absolutely for any $`x`$: take $`A_1 = 0`$ and $`A_2`$ smooth with $`A_2 = \frac{\sin x_1}{|x|\log|x|}`$ for $`|x| \ge 2`$, so that $`A, F_{12} \in L^2(\mathbb R^2)`$. This covers the modified Biot-Savart law of the paper, where the law is applied to the vorticity, which is in $`L^1(\mathbb R^2)`$. When $`F_{12}`$ is only in $`L^2(\mathbb R^2)`$, the formulas with $`\Delta^{-1}`$ apply.

5. <a id="it-bilinear"></a> **Integrability in [Lemma 2.11](#st-2-11).** Smoothness alone is not enough: for $`\mathsf U = \mathsf V = 1`$ and $`\mathsf D = \nabla`$ the left-hand side is infinite and the derivatives on the right vanish. We assume $`\mathsf U, \mathsf V \in L^2(\mathbb R^2)`$, which holds in all applications.

6. <a id="it-helmholtz"></a> **Helmholtz projections in [Lemma 2.12](#st-2-12).** The two statements about $`\mathbb P^{\mathrm{df}} A_x`$ and $`\mathbb P^{\mathrm{cf}} A_x`$ need a function space in which the projections are defined. We take $`L^p(\mathbb R^2)`$ with $`1 \le p \lt \infty`$. For $`1 \lt p \lt \infty`$ this only requires $`A_x(s) \in L^p(\mathbb R^2)`$, and in (a) that $`\mathbb P^{\mathrm{df}} A_x`$ is measurable in $`(s,x)`$ and locally integrable in $`s`$ with values in $`L^p`$.

7. <a id="it-difference"></a> **[Lemma 2.16](#st-2-16).** The implicit constant depends on $`n`$, and only the bounds of order $`m \le n+2`$ are used. The factor $`\|\overline A\|_{L^4_x}`$ stands for the norms of both $`\overline A`$ and $`\overline A{}'`$. The proof in the paper uses $`\|\delta A(s)\|_{L^4_x} \lesssim \|\delta\overline A\|_{L^4_x}`$ for $`s \gt 0`$, which rests on the boundedness of $`\mathbb P^{\mathrm{df}}`$ on $`L^4(\mathbb R^2)`$. The formal proof does not need this: in caloric gauge $`\delta A_j(s) - \delta\overline A_j = \int_0^s\partial^\ell\delta F_{\ell j}\,ds'`$, and [Proposition 2.14](#st-2-14) yields

    ```math
    \|\delta A(s)\|_{L^4_x} \lesssim \bigl\| \delta\overline A \bigr\|_{L^4_x} + s^{\frac14}\bigl\| \delta\overline F_{12} \bigr\|_{L^2_x}\,,
    ```

    which is enough, since $`\|\delta\overline F_{12}\|_{L^2_x} \le \|\nabla\delta\overline A\|_{L^2_x}`$ and since the quadratic term in [Lemma 2.5](#st-2-5) (b) is exactly $`|\delta A|^2`$.

### 8.2. What is not formalised

The remark after [Lemma 2.16](#st-2-16) about replacing $`\nabla\delta A`$ by a weaker quantity. No statement above depends on it.
