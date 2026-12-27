# Section 11 in Lean: a guide to the formalisation

This folder contains a Lean 4 formalisation of Section 11 of *The Cauchy problem for Manton's Chern-Simons-Schrödinger equation*: existence, unconditional uniqueness and continuous dependence for finite-energy solutions, in caloric-temporal gauge and in DeTurck gauge (Theorem 11.1), and the transformation between the two gauges (Proposition 11.2). Solutions are defined in the sense of distributions in both gauges. Together with Section 10 this proves Theorem 1.2, global well-posedness in the energy class. Every statement has a complete proof. The proofs follow the paper, with some changes that are listed in Section [7](#sec-differences).

**Contents**

1. [How to use this folder](#sec-1)
2. [Setting](#sec-setting)
3. [Finite-energy solutions](#sec-rough)
4. [Unconditional uniqueness in caloric-temporal gauge](#sec-uniqueness)
5. [The data-to-solution map in caloric-temporal gauge](#sec-ct)
6. [From caloric-temporal gauge to DeTurck gauge](#sec-dt)
7. [Differences from the paper](#sec-differences)

<a id="sec-1"></a>

## 1. How to use this folder

**Files.** All links are relative to the folder `css_gwp/Conclusion`, which contains this document. The other parts of the paper have their own folders and guides: Section 1 is in [`../Introduction/README.md`](../Introduction/README.md), Section 2 in [`../Magnetic/README.md`](../Magnetic/README.md), Section 3 in [`../Caloric/README.md`](../Caloric/README.md), Section 4 in [`../Continuation/README.md`](../Continuation/README.md), Section 5 in [`../Paradifferential/README.md`](../Paradifferential/README.md), Section 6 in [`../Tension/README.md`](../Tension/README.md), Section 7 in [`../Gauge/README.md`](../Gauge/README.md), Section 8 in [`../Strichartz/README.md`](../Strichartz/README.md), Section 9 in [`../Energy/README.md`](../Energy/README.md), Section 10 in [`../Difference/README.md`](../Difference/README.md), Appendix A in [`../Conservation/README.md`](../Conservation/README.md), Appendix B in [`../Configurations/README.md`](../Configurations/README.md) and Appendix C in [`../Picard/README.md`](../Picard/README.md).

| In the paper | Subject | Lean file |
| :-- | :-- | :-- |
| notation | solutions in caloric-temporal gauge | [`Distributional/Defs.lean`](Distributional/Defs.lean), [`Defs.lean`](Defs.lean) |
| Theorem 11.1 | caloric-temporal gauge | [`Distributional/Solutions.lean`](Distributional/Solutions.lean) |
| its proof | unconditional uniqueness | [`Distributional/Uniqueness.lean`](Distributional/Uniqueness.lean) |
| Theorem 11.1 | DeTurck gauge | [`DeTurck.lean`](DeTurck.lean) |
| (11.1) | envelopes | [`Envelopes.lean`](Envelopes.lean) |
| (11.2), (11.3) | weak and strong convergence | [`Weak.lean`](Weak.lean), [`Strong.lean`](Strong.lean) |
| Proposition 11.2 | from caloric-temporal to DeTurck gauge | [`Smooth.lean`](Smooth.lean), [`Distributional/Solutions.lean`](Distributional/Solutions.lean) |
| its proof | $`\delta\overline{\vphantom{A}\phi}`$, $`\delta\overline F_{tx}`$ | [`Scalar.lean`](Scalar.lean), [`Elec.lean`](Elec.lean) |
|  | $`\delta\overline A_t`$, $`\delta\chi`$ | [`ElecPotential.lean`](ElecPotential.lean), [`GaugeCauchy.lean`](GaugeCauchy.lean) |
| Lemma 11.3 | gauge transformations in $`H^2`$ | [`GaugeDiff.lean`](GaugeDiff.lean) |
| Lemma 11.4 | energy estimate for the heat equation | [`Heat.lean`](Heat.lean) |
| Theorem 1.2 | global well-posedness | [`Main.lean`](Main.lean) |

Primed numbers mark statements that are not numbered in the paper or are not in it.

**Checking the proofs.** Run `lake build` in the main folder of the repository. This compiles every file of the project; the root of this part is [`css_gwp/Conclusion.lean`](../Conclusion.lean). The versions of Lean and Mathlib are fixed in `lean-toolchain` and `lakefile.toml`. All results of this folder live in the namespace `Magnetic`. The files contain no `sorry`, and the only axioms are the three standard ones of Mathlib (`propext`, `Classical.choice`, `Quot.sound`); to confirm this for a given theorem, write for example `#print axioms css_gwp_solution.global_wellposedness` in a file that imports `Solution`.

<a id="sec-setting"></a>

## 2. Setting

Throughout $`\lambda\gt 0`$ and $`T,\underline s\gt 0`$. A bar denotes the value at $`s=0`$, an underline the value at $`s=\underline s`$, and $`\delta`$ the difference of the quantities for two solutions. The space $`\mathfrak E`$ and its metric $`\mathrm{dist}_{\mathfrak E}`$ are as in Section 1. We recall that the topology of $`\mathfrak E`$ is that of $`\mathrm{dist}_{\mathfrak E}+\|\delta\boxed{\scriptstyle\mathrm{G}}\|_{L^\infty}`$, and that equality in $`\mathfrak E`$ is equality almost everywhere. The set $`\mathfrak E(\underline s)`$ consists of the $`X\in\mathfrak E`$ with $`1+\mathcal E_{\mathrm{AH}}[X]+\|\nabla\boxed{\scriptstyle\mathrm{G}}\|_{L^2}^2\lt \varepsilon\,\underline s^{-1}`$ (`MemE`, in [`../Caloric/Defs.lean`](../Caloric/Defs.lean)); here $`\varepsilon=\frac12`$.

> <a id="st-11-0ap"></a>**Definition 11.0(a)′ (Smooth solutions in caloric-temporal gauge).** A *smooth solution in caloric-temporal gauge* is a smooth solution of (dP-CSS) on $`[0,T]\times\mathbb R^2\times[0,\underline s]`$ in the sense of Definition 5.1, in caloric-temporal gauge, with $`\partial^j\underline{A}_j(0)=0`$. The last condition says that the data are in Coulomb gauge, since $`\partial^jA_j(0,s)`$ does not depend on $`s`$.

*Lean proof.* [`Defs.lean`](Defs.lean). `IsSmoothCT`. That the data at $`s=0`$ are in Coulomb gauge is `IsSmoothCT.isCoulomb`, in [`Smooth/Coulomb.lean`](Smooth/Coulomb.lean). ∎

A finite-energy solution in caloric-temporal gauge is a distributional solution of (dP-CSS) for which $`(A_x,\phi)`$ is a continuous path in the space $`\mathscr{E}^1([0,\underline s])`$ of caloric extensions from Section 3. The heat equations $`(\mathbf D_s-\mathbf D^\ell\mathbf D_\ell)\phi=0`$ and $`F_{sj}=\partial^\ell F_{\ell j}`$ are then part of the space, and the remaining equations involve $`A_t`$.

> <a id="st-11-0bp"></a>**Definition 11.0(b)′ (Finite-energy solutions in caloric-temporal gauge).** Let $`I`$ be an interval. A *finite-energy solution in caloric-temporal gauge* on $`I\times\mathbb R^2\times[0,\underline s]`$ consists of a path $`(A_x,\phi)\in C_t(I\to\mathscr{E}^1([0,\underline s]))`$ in caloric gauge $`A_s=0`$, and a potential $`A_t`$ with $`A_t(t,s)\in L^2(\mathbb R^2)`$ for all $`(t,s)\in I\times[0,\underline s]`$, continuous in $`(t,s)`$ for the weak topology of $`L^2`$, such that, in the sense of distributions,
>
> ```math
> \begin{align*}
> A_t&=0 && \text{at } s=\underline s\,,\\
> \partial_sA_t&=\Delta A_t-\partial_t\partial^\ell A_\ell && \text{for } 0\lt s\lt \underline s\,,\\
> (i\mathbf D_t+\mathbf D^j\mathbf D_j)\phi+\tfrac\lambda2(1-|\phi|^2)\phi&=0 && \text{at } s=0\,,\\
> \partial_tA_j-\partial_jA_t&=-\varepsilon_{jk}\bigl(\Im(\phi^*\mathbf D^k\phi)+\partial^\ell F_\ell{}^k\bigr) && \text{at } s=0\,.
> \end{align*}
> ```
>
> Here $`\phi^*`$ is the complex conjugate of $`\phi`$. The second equation is $`F_{st}=\partial^\ell F_{\ell t}`$ in caloric gauge.

*Lean proof.* [`Distributional/Defs.lean`](Distributional/Defs.lean). `IsSolutionCT`. The path $`E`$ has values in `CaloricExt` (see [`../Caloric/README.md`](../Caloric/README.md), with the topology of Definition 3.5), and its continuity, for $`\mathrm{dist}_{\mathscr{E}^1}`$ and for $`\|\delta\boxed{\scriptstyle\mathrm{G}}\|_{L^\infty}`$, is `CaloricExt.ContinuousE1`. The second equation is tested against the functions $`a(t)b(s)\psi(x)`$, and the last two against functions $`\psi(x)`$, for every $`t`$ in the interior of $`I`$; since their right sides are continuous in $`t`$, this is the same as testing against functions of $`(t,x)`$. For smooth solutions the definition holds, by `IsSmoothCT.isReducedCT`, in [`Distributional/Smooth.lean`](Distributional/Smooth.lean), and `IsReducedCT.isSolutionCT`, in [`Distributional/Reduced.lean`](Distributional/Reduced.lean). ∎

*Remark.* The condition on $`A_t`$ cannot be dropped altogether. By the second equation, the difference of two potentials for the same $`(A_x,\phi)`$ solves the heat equation, and the last equation shows that it is constant in $`x`$ at $`s=0`$. Without a condition at infinity such a solution need not vanish. The condition $`A_t\in L^2`$ is satisfied by the potentials in the paper, see (7.9).

The existence proof uses the following notion, which is the way in which the paper constructs solutions.

> <a id="st-11-0cp"></a>**Definition 11.0(c)′ (Limits of smooth solutions).** A path $`X:[0,T]\to\mathfrak E`$ is a *limit of smooth solutions* if there are smooth solutions $`(A^{[n]},\phi^{[n]})`$ in caloric-temporal gauge with $`\sup_n\|\overline{\boxed{\scriptstyle\mathrm{G}}}^{[n]}\|_{L^\infty}\lt \infty`$ and
>
> ```math
> \lim_{n\to\infty}\sup_{t\in[0,T]}\mathrm{dist}_{\mathfrak E}\bigl((\overline A^{[n]},\overline{\vphantom{A}\phi}^{[n]})(t),X(t)\bigr)=0\,.
> ```

*Lean proof.* [`Defs.lean`](Defs.lean). `IsLimitCT`. ∎

In DeTurck gauge, solutions are defined in the sense of distributions, as in Section 1 (`IsSolutionDT`, in [`../Basic.lean`](../Basic.lean)).

<a id="sec-rough"></a>

## 3. Finite-energy solutions

> <a id="st-11-1"></a>**Theorem 11.1 (in caloric-temporal gauge).**
>
> - (1) For every $`X^{\mathrm{in}}\in\mathfrak E_{\mathrm{df}}\cap\mathfrak E(\underline s)`$ there is a finite-energy solution in caloric-temporal gauge on $`[0,\infty)`$ with data $`X^{\mathrm{in}}`$. There is one sequence of smooth solutions, the $`n`$-th on $`[0,n+1]`$, which converges to it in $`\mathrm{dist}_{\mathfrak E}`$ uniformly on $`[0,T]`$ for every $`T\gt 0`$.
> - (2) Let $`(A,\phi)`$ and $`(A',\phi')`$ be finite-energy solutions in caloric-temporal gauge on $`[0,T]`$ with $`(\overline A_x,\overline{\vphantom{A}\phi})(0)=(\overline A_x',\overline{\vphantom{A}\phi}')(0)`$. Then $`(A_x,\phi)=(A_x',\phi')`$ and $`A_t=A_t'`$ on $`[0,T]\times\mathbb R^2\times[0,\underline s]`$.
> - (3) The data-to-solution map $`\mathfrak E_{\mathrm{df}}\to C_t([0,T]\to\mathfrak E)`$ is continuous at every point of $`\mathfrak E_{\mathrm{df}}\cap\mathfrak E(\underline s)`$.

*Lean proof.* [`Distributional/Solutions.lean`](Distributional/Solutions.lean).

- (1) `exists_solutionCT`,
- (2) `solutionCT_unique`, and `solutionCT_unique_global` on $`[0,\infty)`$,
- (3) `solutionCT_continuous`.

The uniqueness in (2) is unconditional: the two solutions need not be limits of smooth solutions, and the data need not be in Coulomb gauge. The proof is in Section [4](#sec-uniqueness). Together with (1) it shows that every solution with data in $`\mathfrak E_{\mathrm{df}}`$ is a limit of smooth solutions (`IsSolutionCT.isLimitCT`), and (3) follows from the same statement for limits, `limitCT_continuous`, in [`CaloricTemporal.lean`](CaloricTemporal.lean). For (1), the limit is constructed in `exists_limitCT`, in the same file, from [Proposition 11.1(d)′](#st-11-1dp) and the completeness of $`\mathfrak E`$ (`exists_distE_limit`, in [`Limit.lean`](Limit.lean)); that it is a solution in the sense of distributions is `IsLimitCT.isReducedCT`, in [`Distributional/Limit.lean`](Distributional/Limit.lean). ∎

Every $`X^{\mathrm{in}}\in\mathfrak E`$ belongs to $`\mathfrak E(\underline s)`$ for small $`\underline s`$ (`FEConfig.exists_memE`, in [`../Caloric/Energy.lean`](../Caloric/Energy.lean)), so that (1) covers all data in $`\mathfrak E_{\mathrm{df}}`$.

> <a id="st-11-1b"></a>**Theorem 11.1 (in DeTurck gauge).**
>
> - (1) For every $`X^{\mathrm{in}}\in\mathfrak E_{\mathrm{df}}`$ there is a solution $`X\in C_t([0,\infty)\to\mathfrak E)`$ of (CSS-DT) with $`X(0)=X^{\mathrm{in}}`$, and there are smooth solutions $`X^{[n]}`$ on $`[0,\infty)\times\mathbb R^2`$ in DeTurck gauge, with data in Coulomb gauge, such that $`\sup_{[0,T]}\mathrm{dist}_{\mathfrak E}(X^{[n]},X)\to0`$ for every $`T\gt 0`$.
> - (2) Let $`X^{[n]},X\in C_t([0,T]\to\mathfrak E)`$ be solutions of (CSS-DT) with data in $`\mathfrak E_{\mathrm{df}}`$. If $`X^{[n]}(0)\to X(0)`$ in $`\mathfrak E`$, then $`X^{[n]}\to X`$ in $`\mathfrak E`$, uniformly on $`[0,T]`$.

*Lean proof.* [`DeTurck.lean`](DeTurck.lean).

- (1) `exists_solutionDT`. That limits of solutions are solutions in the sense of distributions is `IsSolutionDT.of_tendsto`, in [`LimitSolution.lean`](LimitSolution.lean).
- (2) `solutionDT_continuous`.

The solution in (1) is unique by Theorem 10.8, which is `unconditional_uniqueness_global`, in [`../Difference/Uniqueness.lean`](../Difference/Uniqueness.lean). This is also what makes (2) possible: every solution in $`C_t([0,T]\to\mathfrak E)`$ is a limit of smooth ones (`IsSolutionDT.exists_smooth_near`, in [`DeTurck.lean`](DeTurck.lean)). ∎

> <a id="st-11-1ap"></a>**Corollary 11.1(a)′ (Conservation laws).** The solutions in [Theorem 11.1](#st-11-1), in both gauges, are continuous in time with values in $`\mathfrak E`$, and $`\mathcal E_{\mathrm{AH}}[X(t)]=\mathcal E_{\mathrm{AH}}[X(0)]`$, $`\deg[X(t)]=\deg[X(0)]`$ and $`\boxed{\scriptstyle\mathrm{G}}(t)=\boxed{\scriptstyle\mathrm{G}}(0)`$.

*Lean proof.* [`Distributional/Solutions.lean`](Distributional/Solutions.lean) and [`DeTurck.lean`](DeTurck.lean). `solutionCT_conserved` for caloric-temporal gauge and `solutionDT_conserved` for DeTurck gauge. For DeTurck gauge, continuity is part of the definition of a solution, and $`\boxed{\scriptstyle\mathrm{G}}(t)=\boxed{\scriptstyle\mathrm{G}}(0)`$ is `IsSolutionDT.gauss_eq`, in [`../Difference/GaussTransport.lean`](../Difference/GaussTransport.lean). The convergence in $`\mathrm{dist}_{\mathfrak E}`$ does not control $`\|\delta\boxed{\scriptstyle\mathrm{G}}\|_{L^\infty}`$; continuity in $`\mathfrak E`$ is recovered from $`\boxed{\scriptstyle\mathrm{G}}(t)=\boxed{\scriptstyle\mathrm{G}}(0)`$ (`continuousOn_of_distE_limit`, in [`Limit.lean`](Limit.lean)). ∎

> <a id="st-1-2"></a>**Theorem 1.2 (Global well-posedness).** Existence, unconditional uniqueness, continuity of the data-to-solution map $`\mathfrak E_{\mathrm{df}}\to C_t([0,T]\to\mathfrak E)`$ and the conservation of energy and degree for (CSS-DT), for all $`\lambda\gt 0`$ and all data in $`\mathfrak E_{\mathrm{df}}`$.

*Lean proof.* [`Main.lean`](Main.lean). `global_wellposedness_main`. The full statement is explained in [`../Introduction/README.md`](../Introduction/README.md); it is `global_wellposedness`, in [`../../Solution.lean`](../../Solution.lean). ∎

<a id="sec-uniqueness"></a>

## 4. Unconditional uniqueness in caloric-temporal gauge

The proof has three steps. The potential $`A_t`$ is determined by $`(\overline A_x,\overline{\vphantom{A}\phi})`$, so that the equations become a system at $`s=0`$. A gauge transformation in $`H^2`$ takes the solution to DeTurck gauge, where Theorem 10.8 applies. Then the two solutions are gauge equivalent at every time, and the equation for $`A_x`$ shows that they are equal.

For $`X=(A,\phi)\in\mathfrak E`$ write

```math
\mathcal F_j[X]=-\varepsilon_{jk}\Im(\phi^*\mathbf D^k\phi)+\Re(\phi^*\mathbf D_j\phi)+\partial_j\boxed{\scriptstyle\mathrm{G}}\,,\qquad
\mathcal A_t[X](s)=\int_s^{\underline s}\partial^je^{r\Delta}\mathcal F_j[X]\,dr
```

(`FEConfig.elecField` and `FEConfig.elecPot`, in [`Distributional/Defs.lean`](Distributional/Defs.lean)). By $`\boxed{\scriptstyle\mathrm{G}}=\frac12(1-|\phi|^2)-F_{12}`$ the first is the right side of the equation for $`F_{tj}`$ at $`s=0`$ (`FEConfig.amperePair_eq`, in [`Distributional/Ampere.lean`](Distributional/Ampere.lean)).

> <a id="st-11-1ep"></a>**Lemma 11.1(e)′ (The electric potential).**
>
> - (1) $`\mathcal F_j[X]\in L^2+L^{6/5}`$ and $`\mathcal A_t[X](s)\in L^2`$ depend continuously on $`X\in\mathfrak E`$, uniformly in $`s\in[0,\underline s]`$.
> - (2) If $`(A,\phi)`$ is a finite-energy solution in caloric-temporal gauge on $`[0,T]`$, then $`A_t(t,s)=\mathcal A_t[X(t)](s)`$ for all $`(t,s)\in[0,T]\times[0,\underline s]`$, where $`X(t)=(\overline A_x,\overline{\vphantom{A}\phi})(t)`$.
> - (3) Conversely, let $`X\in C_t([0,T]\to\mathfrak E)`$ have values in $`\mathfrak E(\underline s)`$ and solve, in the sense of distributions, the last two equations of [Definition 11.0(b)′](#st-11-0bp) with $`A_t=\mathcal A_t[X(t)](0)`$. Then the caloric extensions of $`X(t)`$, with $`\mathcal A_t[X(t)]`$, are a finite-energy solution in caloric-temporal gauge.

*Lean proof.* Files in the folder [`Distributional`](Distributional).

- (1) `tendsto_distE_elecField`, in [`Distributional/ElecField.lean`](Distributional/ElecField.lean), and `heatDivPot_sub_le`, in [`Distributional/HeatDivPot.lean`](Distributional/HeatDivPot.lean).
- (2) `IsSolutionCT.elecPot_ae`, in [`Distributional/Potential.lean`](Distributional/Potential.lean). Since $`\partial^\ell A_\ell`$ does not depend on $`s`$, the difference $`d=A_t-\mathcal A_t[X]`$ satisfies $`\partial_sd(s)=\Delta(d(s)-d(0))`$, so $`d(s)-d(0)`$ solves the heat equation with zero data. Hence $`d(s)=d(0)`$, and $`d(\underline s)=0`$.
- (3) `IsReducedCT.isSolutionCT`, in [`Distributional/Reduced.lean`](Distributional/Reduced.lean). The system at $`s=0`$ is `IsReducedCT`. ∎

> <a id="st-11-1fp"></a>**Proposition 11.1(f)′ (Transformation of distributional solutions).** Let $`X`$ be as in [Lemma 11.1(e)′](#st-11-1ep)(3). There is $`\chi\in C([0,T];H^2(\mathbb R^2))`$ with
>
> ```math
> (\partial_t-\Delta)\chi=\partial^jA_j-\mathcal A_t[X](0) \quad\text{in } L^2\,,\qquad \chi(0)=0\,,
> ```
>
> and $`(A+\nabla\chi,e^{i\chi}\phi)\in C_t([0,T]\to\mathfrak E)`$ is a solution of (CSS-DT) in the sense of distributions.

*Lean proof.* Files in the folder [`Distributional`](Distributional). `IsReducedCT.exists_isHeatGauge`, in [`Distributional/GaugeEquation.lean`](Distributional/GaugeEquation.lean), and `IsReducedCT.exists_solutionDT`, in [`Distributional/GaugeTransform.lean`](Distributional/GaugeTransform.lean). The function $`\chi`$ is a Duhamel integral (`exists_isHeatGauge`, in [`Distributional/HeatGauge.lean`](Distributional/HeatGauge.lean)). It is in $`H^2`$ although $`\partial^jA_j`$ is only in $`L^2`$, because $`\partial^jA_j(t)-\partial^jA_j(0)=\int_0^t\partial^je^{\underline s\Delta}\mathcal F_j[X(t')]\,dt'`$ is smooth in $`x`$. ∎

> <a id="st-11-1gp"></a>**Theorem 11.1(g)′ (Uniqueness for the system at $`s=0`$).** Two solutions $`X,X'`$ as in [Lemma 11.1(e)′](#st-11-1ep)(3) with $`X(0)=X'(0)`$ are equal on $`[0,T]`$.

*Lean proof.* [`Distributional/Uniqueness.lean`](Distributional/Uniqueness.lean). `IsReducedCT.unique`. The transformed solutions agree by Theorem 10.8 (`unconditional_uniqueness`, in [`../Difference/Uniqueness.lean`](../Difference/Uniqueness.lean)), so $`X(t)`$ and $`X'(t)`$ are gauge equivalent by a function $`\theta(t)\in H^2`$. Since $`\mathcal F_j`$ and $`\mathcal A_t`$ are gauge invariant, $`\partial_tA_j=\mathcal F_j[X]+\partial_j\mathcal A_t[X](0)=\partial_tA'_j`$. Hence $`A=A'`$, so $`\nabla\theta=0`$, and $`\theta=0`$ because $`\theta\in L^2`$. ∎

<a id="sec-ct"></a>

## 5. The data-to-solution map in caloric-temporal gauge

In this section $`(A^{[n]},\phi^{[n]})`$ are smooth solutions in caloric-temporal gauge on $`[0,T]`$ whose data converge in $`\mathrm{dist}_{\mathfrak E}`$ to some $`X^{\mathrm{in}}\in\mathfrak E`$, with $`\sup_n\|\overline{\boxed{\scriptstyle\mathrm{G}}}^{[n]}\|_{L^\infty}\lt \infty`$ (`IsSmoothCTSeq`, in [`Defs.lean`](Defs.lean)). Steps (i) and (ii) of the paper are the following statement.

> <a id="st-11-1apb"></a>**Proposition 11.1(a)′ (Smooth solutions).** Let $`X^{\mathrm{in}}\in\mathfrak E_{\mathrm{df}}\cap\mathfrak E(\underline s)`$ be smooth. For every $`T\gt 0`$ there is a smooth solution in caloric-temporal gauge on $`[0,T]`$ with $`(\overline A_x,\overline{\vphantom{A}\phi})(0)=X^{\mathrm{in}}`$.

*Lean proof.* [`Smooth.lean`](Smooth.lean). `exists_smooth_ct`. It combines the global smooth solution in DeTurck gauge, its caloric extension (Proposition 5.2) and the transformation to caloric-temporal gauge (Proposition 7.2). The regularised data are in [`Approximation.lean`](Approximation.lean) (`exists_smooth_near`). ∎

> <a id="st-11-1bp"></a>**Proposition 11.1(b)′ (Envelopes).** There are $`\mathfrak E`$-frequency envelopes $`\mathtt c^{[n]}(s)`$ for the data, with a common constant and a common bound, such that
>
> ```math
> \lim_{r\to0}\,\sup_n\,\|\mathtt c^{[n]}(s)\|_{L^{2}_{\frac{ds}{s}}([0,r])}=0\,. \tag{11.1$'$}
> ```

*Lean proof.* [`Envelopes.lean`](Envelopes.lean). `ct_envelopes`. The estimate for the difference of two envelopes, which gives (11.1), is `CaloricExt.env_lipschitz`, in [`../Caloric/GeneralMetric.lean`](../Caloric/GeneralMetric.lean). Only its consequence (11.1′) is needed. ∎

> <a id="st-11-1cp"></a>**Proposition 11.1(c)′ (Weak convergence).** For $`1\le M\le N`$ and $`N\ge2`$, with $`N`$ and $`M`$ derivatives in the distance as in Section 10,
>
> ```math
> \lim_{m,n\to\infty}\sup_{t\in[0,T]}\mathrm{dist}_{\mathscr{E}^0([0,\underline s])}\bigl((A^{[m]},\phi^{[m]}),(A^{[n]},\phi^{[n]})\bigr)=0\,. \tag{11.2}
> ```

*Lean proof.* [`Weak.lean`](Weak.lean). `ct_weak_cauchy`, from Theorem 10.1. At $`t=0`$ the data are in Coulomb gauge, and $`\mathrm{dist}_{\mathfrak E}`$ controls $`\mathrm{dist}_{\mathscr{E}^0}`$. ∎

> <a id="st-11-1dp"></a>**Proposition 11.1(d)′ (Strong convergence).** The sequence is Cauchy in $`C_t([0,T]\to\mathfrak E)`$:
>
> ```math
> \lim_{m,n\to\infty}\sup_{t\in[0,T]}\mathrm{dist}_{\mathfrak E}\bigl((\overline A^{[m]},\overline{\vphantom{A}\phi}^{[m]}),(\overline A^{[n]},\overline{\vphantom{A}\phi}^{[n]})\bigr)=0\,, \tag{11.3}
> ```
>
> and for every $`N`$ the differences of $`s^{-\frac12}(s^{\frac12}\mathbf D)^{(\le N)}(s\mathbf D^{(2)})\phi`$ converge to zero in $`L^\infty_tL^{2}_{\frac{ds}{s}}L^2_x`$.

*Lean proof.* [`Strong.lean`](Strong.lean). `ct_energy_cauchy` and `ct_high_cauchy`. This is the splitting of the paper at the heat-time $`s_*`$: for $`s\le s_*`$ the envelope bounds of Section 9 and (11.1′), for $`s\ge s_*`$ the weak distance. ∎

<a id="sec-dt"></a>

## 6. From caloric-temporal gauge to DeTurck gauge

> <a id="st-11-2"></a>**Proposition 11.2 (Transformation from caloric-temporal to DeTurck gauge).**
>
> - (1) Let $`(A,\phi)`$ be a smooth solution in caloric-temporal gauge on $`[0,T]`$. There is $`\chi\in C^\infty_tH^\infty_x`$ with
>
>   ```math
>   (\partial_t-\Delta)\chi=\partial^j\overline A_j-\overline A_t\,, \qquad \chi(0)=0\,,
>   ```
>
>   and $`(\overline A_x+\nabla\chi,e^{i\chi}\overline{\vphantom{A}\phi})`$, with $`\overline A_t+\partial_t\chi`$, is a smooth solution of (CSS) in DeTurck gauge with the same data.
>
> - (2) Let $`(A,\phi)`$ be a finite-energy solution in caloric-temporal gauge on $`[0,T]`$. There is $`\chi\in C([0,T];H^2(\mathbb R^2))`$ which solves the same equation in $`L^2`$, with $`\chi(0)=0`$, and $`(\overline A_x+\nabla\chi,e^{i\chi}\overline{\vphantom{A}\phi})\in C_t([0,T]\to\mathfrak E)`$ is a solution of (CSS-DT) with the same data.
>
> - (3) If finite-energy solutions in caloric-temporal gauge with data in $`\mathfrak E_{\mathrm{df}}`$ converge in $`C_t([0,T]\to\mathfrak E)`$ to such a solution, then the solutions of (CSS-DT) with the same data converge in $`C_t([0,T]\to\mathfrak E)`$.

*Lean proof.* [`Smooth.lean`](Smooth.lean) and [`Distributional/Solutions.lean`](Distributional/Solutions.lean).

- (1) `ctc_to_dt`, in [`Smooth.lean`](Smooth.lean). The conditions on $`\chi`$ are `IsGaugeToDT`, in [`Defs.lean`](Defs.lean).
- (2) `IsSolutionCT.to_dt`, in [`Distributional/Solutions.lean`](Distributional/Solutions.lean). The equation for $`\chi`$ is `IsHeatGauge`, in [`Distributional/HeatGauge/Defs.lean`](Distributional/HeatGauge/Defs.lean).
- (3) `solutionCT_to_dt_continuous`, in [`Distributional/Solutions.lean`](Distributional/Solutions.lean). It follows from `ctc_to_dt_continuous`, in [`Transformation.lean`](Transformation.lean). ∎

> <a id="st-11-3"></a>**Lemma 11.3 (Stability of $`\mathrm{dist}_{\mathfrak E}`$ under gauge transformations in $`H^2`$).** Let $`X,X'\in\mathfrak E`$ and $`\chi,\chi'\in H^2(\mathbb R^2)`$, and let $`\widetilde X,\widetilde X'\in\mathfrak E`$ be the transformed configurations. Then, with a constant depending only on $`\lambda`$,
>
> ```math
> \mathrm{dist}_{\mathfrak E}(\widetilde X,\widetilde X') \lesssim \mathrm{dist}_{\mathfrak E}(X,X') + \bigl(1+\mathcal E_{\mathrm{AH}}[X]+\mathcal E_{\mathrm{AH}}[X']\bigr)^{\frac12}\|\delta\chi\|_{H^2}\,.
> ```

*Lean proof.* [`GaugeDiff.lean`](GaugeDiff.lean). `gauge_diff`. The formula for the scalar field is $`\delta\widetilde\phi=e^{i\chi}\bigl(\delta\phi+(1-e^{-i\delta\chi})\phi'\bigr)`$, and similarly for $`\mathbf D\phi`$. The paper writes $`\phi`$ for $`\phi'`$, which does not affect the estimate. ∎

> <a id="st-11-4"></a>**Lemma 11.4 (Energy estimate for the heat equation).** Let $`\mathsf N\in C^\infty_tH^\infty_x([0,T]\times\mathbb R^2)`$ be complex valued. If $`w_j\in C^\infty_tH^\infty_x`$ solves $`(\partial_t-\Delta)w_j=\partial_j\mathsf N`$ with $`w_j(0)=0`$, then, with an absolute constant,
>
> ```math
> \|w\|_{L^\infty_tL^2_x}+\|\nabla w\|_{L^2_{t,x}}\lesssim\|\mathsf N\|_{L^2_{t,x}}\,. \tag{11.4}
> ```

*Lean proof.* [`Heat.lean`](Heat.lean). `heat_energy_grad`. ∎

For the difference of the gauge transformations the following consequence is used.

> <a id="st-11-4ap"></a>**Lemma 11.4(a)′.** If $`(\partial_t-\Delta)\chi=f`$ with $`\chi(0)=0`$ and $`\chi,f\in C^\infty_tH^\infty_x`$ are real valued, then $`\|\chi\|_{L^\infty_tH^2_x}^2\lesssim e^T\|f\|_{L^2_tH^1_x}^2`$.

*Lean proof.* [`Heat.lean`](Heat.lean). `heat_hTwo`. ∎

The proof of (3) in [Proposition 11.2](#st-11-2) rests on the convergence of $`\chi`$. Let $`(A^{[n]},\phi^{[n]})`$ be as in Section [5](#sec-ct), and let $`\chi^{[n]}`$ be the functions of [Proposition 11.2](#st-11-2)(1).

> <a id="st-11-2ap"></a>**Proposition 11.2(a)′ (Convergence of the gauge transformations).** The following sequences are Cauchy.
>
> - (1) $`\overline{\vphantom{A}\phi}^{[n]}`$ in $`L^2_tL^\infty_x`$, on $`[0,T]`$. The norms are also uniformly bounded.
> - (2) $`\overline F{}^{[n]}_{tx}`$ in $`L^2_{t,x}`$.
> - (3) $`\overline A{}^{[n]}_t`$ in $`L^2_tH^1_x`$.
> - (4) $`\chi^{[n]}`$ in $`C_t([0,T]\to H^2)`$.

*Lean proof.* [`Scalar.lean`](Scalar.lean), [`Elec.lean`](Elec.lean), [`ElecPotential.lean`](ElecPotential.lean) and [`GaugeCauchy.lean`](GaugeCauchy.lean).

- (1) `ct_scalar_cauchy` and `ct_scalar_bound`, in [`Scalar.lean`](Scalar.lean). Heat-time is split at a small $`r`$. For $`s\le r`$ the Strichartz estimates of Section 9 bound each solution separately, and the bound is small with $`r`$. At $`s=r`$ the difference is small in $`L^2+L^\infty`$ by (11.2), hence in $`L^\infty`$, as the functions are uniformly Lipschitz.

- (2) `ct_elec_cauchy`, in [`Elec.lean`](Elec.lean), from Ampère's law at $`s=0`$ (`IsSmoothDP.elec_zero_ae`, in [`Elec/Ampere.lean`](Elec/Ampere.lean)).

- (3) `at_le_elec`, in [`ElecPotential.lean`](ElecPotential.lean): at each time $`\|\delta\overline A_t\|_{H^1}\lesssim_{\underline s}\|\delta\overline F_{tx}\|_{L^2}`$. In caloric-temporal gauge

  ```math
  \Delta\overline A_t=\partial^j\bigl(\underline F_{tj}-\overline F_{tj}\bigr)\,,
  ```

  and $`F_{tj}`$ solves the linear heat equation in $`s`$. This gives the bound for $`\nabla\delta\overline A_t`$ without almost orthogonality.

- (4) `ct_gauge_cauchy`, in [`GaugeCauchy.lean`](GaugeCauchy.lean), by [Lemma 11.4(a)′](#st-11-4ap). The function $`\partial^j\overline A_j`$ is estimated by its value at $`s=\underline s`$, that is, by the weak distance. ∎

With [Lemma 11.3](#st-11-3) it follows that smooth solutions in DeTurck gauge whose data converge are Cauchy in $`C_t([0,T]\to\mathfrak E)`$. This is `dt_smooth_cauchy`, in [`SmoothDeTurck.lean`](SmoothDeTurck.lean), and it gives [Theorem 11.1](#st-11-1) in DeTurck gauge.

<a id="sec-differences"></a>

## 7. Differences from the paper

- (a) The paper states uniqueness in both gauges, and proves it in DeTurck gauge, in Theorem 10.8. The definition of solutions in caloric-temporal gauge and the proof of uniqueness for them, in Section [4](#sec-uniqueness), are not written out in the paper.
- (b) In caloric-temporal gauge the heat-time $`\underline s`$ is part of the gauge condition. The results are for data in $`\mathfrak E(\underline s)`$ with $`\underline s`$ fixed. The paper does not mention $`\underline s`$ in Theorem 11.1.
- (c) The convergence (11.1) of the envelopes is replaced by (11.1′). The convergences (11.2) and (11.3) are stated as Cauchy conditions, so that no caloric extension of the limit is needed.
- (d) Proposition 11.2 is divided into a statement for smooth solutions, one for finite-energy solutions, and the continuity of the map. The solution in (3) is determined by its data, by Theorem 10.8.
- (e) The constant in Lemma 11.3 depends on $`\lambda`$, through $`\mathcal E_{\mathrm{AH}}`$.
- (f) The estimates for $`\delta\overline A_t`$ and $`\delta\overline{\vphantom{A}\phi}`$ are different from the ones in the paper, as explained after [Proposition 11.2(a)′](#st-11-2ap). The bound for $`\delta\overline A_t`$ itself in $`L^2_{t,x}`$, which the paper states together with the one for $`\nabla\delta\overline A_t`$, is proved separately.
- (g) The two remarks at the end of the section, on Lipschitz continuity and on $`\chi\in L^\infty_tH^{5/2-}_x`$, are not formalised.
