# Section 10 in Lean: a guide to the formalisation

This folder contains a Lean 4 formalisation of Section 10 of *The Cauchy problem for Manton's Chern-Simons-Schrödinger equation*: the very weak Hölder continuity of the data-to-solution map in caloric-temporal gauge (Theorem 10.1), with the non-linear Gronwall inequality and the difference estimates behind it, and the unconditional uniqueness of finite-energy solutions in DeTurck gauge (Theorem 10.8). The latter is the uniqueness part of Theorem 1.2. Every statement has a complete proof. The proof of Theorem 10.8 is not the one sketched in the paper; see Section [6](#sec-unique). The differences from the paper are listed in Section [7](#sec-differences).

**Contents**

1. [How to use this folder](#sec-1)
2. [Setting](#sec-setting)
3. [The non-linear Gronwall inequality](#sec-gronwall)
4. [Difference estimates in caloric-temporal gauge](#sec-diff)
5. [Weak continuity of the data-to-solution map](#sec-weak)
6. [Unconditional uniqueness of finite-energy solutions](#sec-unique)
7. [Differences from the paper](#sec-differences)

<a id="sec-1"></a>

## 1. How to use this folder

**Files.** All links are relative to the folder `css_gwp/Difference`, which contains this document. The other parts of the paper have their own folders and guides: Section 1 is in [`../Introduction/README.md`](../Introduction/README.md), Section 2 in [`../Magnetic/README.md`](../Magnetic/README.md), Section 3 in [`../Caloric/README.md`](../Caloric/README.md), Section 4 in [`../Continuation/README.md`](../Continuation/README.md), Section 5 in [`../Paradifferential/README.md`](../Paradifferential/README.md), Section 6 in [`../Tension/README.md`](../Tension/README.md), Section 7 in [`../Gauge/README.md`](../Gauge/README.md), Section 8 in [`../Strichartz/README.md`](../Strichartz/README.md), Section 9 in [`../Energy/README.md`](../Energy/README.md), Appendix A in [`../Conservation/README.md`](../Conservation/README.md), Appendix B in [`../Configurations/README.md`](../Configurations/README.md) and Appendix C in [`../Picard/README.md`](../Picard/README.md).

| In the paper | Subject | Lean file |
| :-- | :-- | :-- |
| notation | the distance, differences | [`Defs.lean`](Defs.lean) |
| Theorem 10.1 | weak continuity of the data-to-solution map | [`Main.lean`](Main.lean) |
| (10.4) | inequality for the distance | [`Main/Full.lean`](Main/Full.lean) |
| Lemma 10.2 | non-linear Gronwall inequality | [`Gronwall.lean`](Gronwall.lean) |
| Lemma 10.3 | difference equations, I | [`Equations.lean`](Equations.lean) |
| Proposition 10.4 | differences of $`\mathbf D^{(n)}\phi`$ | [`Main/HighLow.lean`](Main/HighLow.lean) |
| its proof | commutator, other source terms | [`Commutator.lean`](Commutator.lean), [`Source.lean`](Source.lean) |
| Lemma 10.5 | difference equations, II | [`Transport.lean`](Transport.lean) |
| Proposition 10.6 | $`\delta\underline{\phi}`$ in $`L^\infty`$ | [`Scalar.lean`](Scalar.lean) |
| Theorem 10.8 | unconditional uniqueness | [`Uniqueness.lean`](Uniqueness.lean) |

Primed numbers mark statements that are not numbered in the paper or are not in it.

**Checking the proofs.** Run `lake build` in the main folder of the repository. This compiles every file of the project; the root of this part is [`css_gwp/Difference.lean`](../Difference.lean). The versions of Lean and Mathlib are fixed in `lean-toolchain` and `lakefile.toml`. All results of this folder live in the namespace `Magnetic`. The files contain no `sorry`, and the only axioms are the three standard ones of Mathlib (`propext`, `Classical.choice`, `Quot.sound`); to confirm this for a given theorem, write for example `#print axioms Magnetic.weak_continuity` in a file that imports `css_gwp.Difference`.

<a id="sec-setting"></a>

## 2. Setting

In Sections [2](#sec-setting) to [5](#sec-weak), $`\lambda\gt 0`$, $`T,\underline s\gt 0`$, and $`(A,\phi)`$, $`(A',\phi')`$ are smooth solutions of (dP-CSS) on $`[0,T]\times\mathbb R^2\times[0,\underline s]`$ in the sense of Definition 5.1 (`IsSmoothDP`, in [`../Paradifferential/Defs.lean`](../Paradifferential/Defs.lean)), in caloric-temporal gauge (`IsCaloricTemporal`, in [`../Gauge/Defs.lean`](../Gauge/Defs.lean)) and with $`\partial^j\underline{A}_j(0)=\partial^j\underline{A}'_j(0)=0`$. We refer to this as *the assumptions of Theorem 10.1*. A bar denotes the value at $`s=0`$, an underline the value at $`s=\underline s`$, and $`\delta`$ the difference of the quantities for the two solutions. The numbers $`2026`$ and $`100`$ of derivatives in the paper are replaced by $`N`$ and $`M`$, with $`1\le M\le N`$ and $`N\ge2`$. Constants depend only on $`\lambda,\underline s,N,M`$, unless something else is said.

> <a id="st-10-0ap"></a>**Definition 10.0(a)′ (The weak distance).**
>
> ```math
> \begin{align*}
> \mathcal D(t)^2 &= \sum_{n=1}^{N+2}\int_0^{\underline s}s^{n}\|\delta\mathbf D^{(n)}\phi(t,s)\|_{L^2_x}^2\,\frac{ds}s + \|\delta\overline{\boxed{\scriptstyle\mathrm{G}}}(t)\|_{L^2_x}^2 + \sum_{n=1}^{M+1}\|\delta\underline{\mathbf D}^{(n)}\underline{\phi}(t)\|_{L^2_x}^2\\
> &\qquad + \|\delta\underline{A}(t)\|_{L^4_x}^2 + \|\nabla\delta\underline{A}(t)\|_{H^M_x}^2 + \|\delta\underline{\phi}(t)\|_{L^\infty_x}^2\,.
> \end{align*}
> ```

*Lean proof.* [`Defs.lean`](Defs.lean). `sqDistE0`. This is $`|\mathrm{dist}_{\mathscr{E}^0}(t)|^2`$ as in Section 3. In Sections 6 and 7 the sum of the norms is used in place of the root of the sum of the squares; the two are equivalent (`distPathE0_sq_le`, in [`Distance.lean`](Distance.lean)). In (10.1) an equivalent distance would not do, since there is no constant in front of the right-hand side. ∎

<a id="sec-gronwall"></a>

## 3. The non-linear Gronwall inequality

> <a id="st-10-2"></a>**Lemma 10.2 (Non-linear Gronwall inequality).** Let $`f:[0,T]\to[0,\infty)`$ be continuous and $`\mathcal K:[0,T]\to[0,\infty)`$ integrable, with
>
> ```math
> f(t)\le f(0)+\int_0^t\mathcal K(t')\log\Bigl(\frac1{f(t')}\Bigr)f(t')\,dt'\,, \qquad t\in[0,T]\,. \tag{10.2}
> ```
>
> If $`f(0)\le\frac1{9000}`$, and $`\int_0^T\mathcal K\,dt\le\log\log(1/f(0))`$ in case $`f(0)\gt 0`$, then for all $`t\in[0,T]`$
>
> ```math
> f(t)\le f(0)^{\exp(-\int_0^t\mathcal K(t')\,dt')}\,. \tag{10.3}
> ```

*Lean proof.* [`Gronwall.lean`](Gronwall.lean). `nonlinear_gronwall`. Here $`f\log(1/f)=0`$ where $`f=0`$. For the application one needs a local version, `nonlinear_gronwall_local`: the inequality (10.2) is only assumed at those $`t`$ for which $`f\le e^{-1}`$ on $`[0,t]`$. Then the condition on $`\int_0^T\mathcal K\,dt`$ has to be strict; with equality the conclusion is false. ∎

<a id="sec-diff"></a>

## 4. Difference estimates in caloric-temporal gauge

Let $`\mathsf P=i\mathbf D_t+\mathbf D^j\mathbf D_j`$ and let $`\mathsf P'`$ be the same operator for $`A'`$.

> <a id="st-10-3"></a>**Lemma 10.3 (Difference equations of motion, I).** Let $`J`$ be a word of length $`n\ge1`$. For $`t\in(0,T)`$ and $`s\in[0,\underline s]`$
>
> ```math
> \mathsf P\,\delta\mathbf D_J\phi = -(\mathsf P-\mathsf P')\mathbf D'_J\phi' + \delta\bigl(\mathsf P\mathbf D_J\phi\bigr)\,, \tag{10.5}
> ```
>
> where $`\mathsf P\mathbf D_J\phi`$ is written as
>
> ```math
> \sum_{a+b=n-1}\nabla^{(a)}F_{tx}\cdot\mathbf D^{(b)}\phi + \sum_{a+b=n}\nabla^{(a)}F_{12}\cdot\mathbf D^{(b)}\phi + \mathbf D_J\boxed{\scriptstyle\mathrm{SCH}} - \tfrac\lambda2\mathbf D_J\bigl((1-|\phi|^2)\phi\bigr)\,.
> ```
>
> The coefficients in the sums depend only on $`J`$. No gauge condition is needed.

*Lean proof.* [`Equations.lean`](Equations.lean). `covDiff_schrodinger`. The coefficients come from (8.4). The last expression is `wordSource`, in [`Defs.lean`](Defs.lean). Since $`[\delta,\mathsf P]\mathbf D_J\phi=(\mathsf P-\mathsf P')\mathbf D'_J\phi'`$, the paper has the wrong sign in front of the commutator. This does not affect the estimates. The commutator is computed in `IsSmoothDP.paraOp_sub`, in [`Equations/ParaOp.lean`](Equations/ParaOp.lean). ∎

> <a id="st-10-4"></a>**Proposition 10.4 (Propagation of $`\delta\mathbf D^{(n)}\phi`$).** Under the assumptions of Theorem 10.1, let $`H(t)`$ and $`L(t)`$ be the first and the third term of $`\mathcal D(t)^2`$. For every function $`\sigma:(0,T)\to(0,\frac1{1000}\underline s)`$ and all $`t_1,t_2\in[0,T]`$
>
> ```math
> \begin{align*}
> H(t_2) &\le H(t_1) + C\,\Bigl|\int_{t_1}^{t_2}\bigl(\|\overline{\boxed{\scriptstyle\mathrm{G}}}\|_{L^\infty_x}+\|\overline{\boxed{\scriptstyle\mathrm{G}}}'\|_{L^\infty_x}+1+t\bigr)\log\Bigl(\frac{\underline s}{\sigma}\Bigr)\bigl(\sigma+\mathcal D^2\bigr)\,dt\Bigr|\,, \tag{10.6}\\
> L(t_2) &\le L(t_1) + C\,\Bigl|\int_{t_1}^{t_2}(1+t)\log\Bigl(\frac{\underline s}{\sigma}\Bigr)\bigl(\sigma+\mathcal D^2\bigr)\,dt\Bigr|\,. \tag{10.7}
> \end{align*}
> ```

*Lean proof.* [`Main/HighLow.lean`](Main/HighLow.lean). `high_diff` and `low_diff`. The integral is a lower integral, so $`\sigma`$ need not be measurable. This is the form in which the inequality is used, with $`\sigma`$ depending on the distance; for constant $`\sigma`$ it is the integrated form of the inequality in the paper. The proof uses the energy inequality for (10.5) at each $`s`$, integrated in $`s`$ (`IsSmoothDP.covDiff_energy`, in [`Equations.lean`](Equations.lean)), and the following two bounds.

- (a) The commutator is bounded in $`L^2_{ds/s}L^2_x`$ by $`C(1+t)\log(\underline s/s_*)\,(s_*^{1/2}+\mathcal D)`$. This is `commutator_diff`, in [`Commutator.lean`](Commutator.lean). As in the paper, the main term is $`\delta A_x\cdot\mathbf D^{(n+1)}\phi`$ with $`\delta A_x`$ in $`L^\infty`$, which needs $`M\ge1`$.
- (b) The difference of the other terms satisfies (10.8) and (10.9). These are combined in `wordSource_diff`, and in `wordSource_diff_end` for $`s=\underline s`$, in [`Source.lean`](Source.lean). ∎

> <a id="st-10-5"></a>**Lemma 10.5 (Difference equations of motion, II).** If the solutions are in caloric-temporal gauge, then for $`t\in(0,T)`$
>
> ```math
> \begin{gather*}
> \partial_t\,\delta\underline{A}_k = \delta\underline F_{tk}\,, \tag{10.10}\\
> \partial_t\,\delta\underline{\phi} = i\,\delta\Bigl(\underline{\mathbf D}^j\underline{\mathbf D}_j\underline{\phi} + \tfrac\lambda2(1-|\underline{\phi}|^2)\underline{\phi} - \underline{\boxed{\scriptstyle\mathrm{SCH}}}\Bigr)\,. \tag{10.11}
> \end{gather*}
> ```

*Lean proof.* [`Transport.lean`](Transport.lean). `conn_transport` and `scalar_transport`. ∎

> <a id="st-10-6"></a>**Proposition 10.6 (Propagation of $`\delta\underline{\phi}`$ in $`L^\infty`$).** Under the assumptions of Theorem 10.1, for $`0\lt s_*\lt \frac1{1000}\underline s`$, $`t\in(0,T)`$ and $`x\in\mathbb R^2`$
>
> ```math
> \Bigl|\frac d{dt}|\delta\underline{\phi}(t,x)|^2\Bigr| \lesssim (1+t)\log\Bigl(\frac{\underline s}{s_*}\Bigr)\bigl(s_*+\mathcal D(t)^2\bigr)\,. \tag{10.12}
> ```

*Lean proof.* [`Scalar.lean`](Scalar.lean). `scalar_diff`. The proof is that of the paper, with one addition. It needs $`\delta\underline{\mathbf D}^{(n)}\underline{\phi}`$ in $`L^2_x`$ for $`n\le4`$. If $`M`$ is small, $`\mathcal D`$ controls these only in the norm $`L^2_{ds/s}`$, and one passes to $`s=\underline s`$ by parabolic smoothing of differences between the heat-times $`\frac14\underline s`$ and $`\underline s`$ ([`Scalar/Shift.lean`](Scalar/Shift.lean)). ∎

<a id="sec-weak"></a>

## 5. Weak continuity of the data-to-solution map

> <a id="st-10-4ap"></a>**Proposition 10.4(a)′ (Differential inequality for the distance).** Under the assumptions of Theorem 10.1, for $`\sigma`$ and $`t_1,t_2`$ as in [Proposition 10.4](#st-10-4)
>
> ```math
> \mathcal D(t_2)^2 \le \mathcal D(t_1)^2 + C\,\Bigl|\int_{t_1}^{t_2}\bigl(\|\overline{\boxed{\scriptstyle\mathrm{G}}}\|_{L^\infty_x}+\|\overline{\boxed{\scriptstyle\mathrm{G}}}'\|_{L^\infty_x}+1+t\bigr)\log\Bigl(\frac{\underline s}{\sigma}\Bigr)\bigl(\sigma+\mathcal D^2\bigr)\,dt\Bigr|\,. \tag{10.4}
> ```

*Lean proof.* [`Main/Full.lean`](Main/Full.lean). `sqDistE0_ineq`. It is the sum of [Proposition 10.4](#st-10-4), the bounds (7.13) and (7.14) for $`\delta\underline{A}`$, [Proposition 10.6](#st-10-6) and the conservation of $`\overline{\boxed{\scriptstyle\mathrm{G}}}`$. The supremum in $`x`$ of $`|\delta\underline{\phi}|^2`$ is taken after the integration in time, as the footnote in the paper indicates. ∎

> <a id="st-10-1"></a>**Theorem 10.1 (Very weak Hölder continuity of data-to-solution).** Let $`\Gamma\in\mathbb R`$. There are $`\kappa\gt 0`$ and a function $`T_*(d)`$, depending only on $`\lambda,\underline s,N,M,\Gamma`$, with $`T_*(d)\gt 0`$ for $`0\lt d^2\le\frac1{9000}`$ and $`T_*(d)\to\infty`$ as $`d\to0`$, such that the following holds. Under the assumptions stated in Section [2](#sec-setting), let $`\|\overline{\boxed{\scriptstyle\mathrm{G}}}(0)\|_{L^\infty_x},\|\overline{\boxed{\scriptstyle\mathrm{G}}}'(0)\|_{L^\infty_x}\le\Gamma`$ and $`\mathcal D(0)^2\le\frac1{9000}`$. If $`\mathcal D(0)=0`$ or $`T\le T_*(\mathcal D(0))`$, then
>
> ```math
> \mathcal D(t)\le\mathcal D(0)^{\exp(-\kappa(1+t^2))}\,, \qquad t\in[0,T]\,. \tag{10.1}
> ```

*Lean proof.* [`Main.lean`](Main.lean). `weak_continuity`. As in the paper, [Lemma 10.2](#st-10-2) is applied to $`f=\mathcal D^2+\varepsilon`$, and then $`\varepsilon\to0`$.

- (a) The distance is bounded on $`[0,T]`$ (`exists_sqDistE0_le`, in [`Distance.lean`](Distance.lean)). Hence (10.4) with constant $`\sigma`$, for $`t_1\lt t_2`$ and for $`t_1\gt t_2`$, shows that it is continuous in time.
- (b) The cut-off is $`\sigma=\underline s\min\bigl(f,\frac1{2000}\bigr)`$, so that no smallness of $`\mathcal D`$ at later times has to be assumed beyond $`f\le e^{-1}`$. ∎

<a id="sec-unique"></a>

## 6. Unconditional uniqueness of finite-energy solutions

> <a id="st-10-8"></a>**Theorem 10.8 (Unconditional uniqueness in $`\mathfrak E`$).** Let $`\lambda\in\mathbb R`$, and let $`(A,\phi),(A',\phi')\in C_t([0,T]\to\mathfrak E)`$ solve (CSS-DT), the Chern-Simons-Schrödinger equation in DeTurck gauge, in the sense of distributions. If $`(A,\phi)(0)=(A',\phi')(0)`$, then $`(A,\phi)(t)=(A',\phi')(t)`$ for all $`t\in[0,T]`$. The same holds on $`[0,\infty)`$.

*Lean proof.* [`Uniqueness.lean`](Uniqueness.lean). `unconditional_uniqueness` and `unconditional_uniqueness_global`. Solutions are defined in Section 1 (`IsSolutionDT`, in [`../Basic.lean`](../Basic.lean)), and equality is equality almost everywhere in $`x`$. ∎

The data need not be in Coulomb gauge. The paper sketches a different proof: extend both solutions in heat-time, change to caloric-temporal gauge and apply Theorem 10.1. That argument needs the continuity in time of $`\mathrm{dist}_{\mathscr{E}^0}`$ for solutions which are only in $`C_t\mathfrak E`$, and the regularity of the gauge transformations. The proof here stays in DeTurck gauge and at $`s=0`$. It has the same structure, an energy estimate with a logarithmic loss followed by [Lemma 10.2](#st-10-2), but it does not use caloric extensions or the estimates for them. With $`w=\phi-\phi'`$ and $`B=A-A'`$, its steps are the following.

> <a id="st-10-8ap"></a>**Lemma 10.8(a)′ (Energy identity for weak solutions).** Let $`\partial_tu=\partial_jf_j+g`$ in the sense of distributions, with $`u,\nabla u,f_j,g`$ continuous in time at $`t`$ with values in $`L^4_{\mathrm{loc}}`$, $`L^2_{\mathrm{loc}}`$, $`L^2_{\mathrm{loc}}`$, $`L^{4/3}_{\mathrm{loc}}`$. Then for $`\eta\in C^\infty_c(\mathbb R^2)`$
>
> ```math
> \frac d{dt}\int\eta|u|^2\,dx = 2\,\mathrm{Re}\int -\partial_j(\eta\overline u)f_j+\eta\overline ug\,dx\,.
> ```

*Lean proof.* [`WeakEnergy.lean`](WeakEnergy.lean). `hasDerivAt_weak_sq`, by mollification in $`x`$. ∎

> <a id="st-10-8bp"></a>**Lemma 10.8(b)′.** If $`(A,\phi)\in C_t([0,T]\to\mathfrak E)`$ solves (CSS-DT), then $`\boxed{\scriptstyle\mathrm{G}}(t)=\boxed{\scriptstyle\mathrm{G}}(0)`$ for all $`t\in[0,T]`$.

*Lean proof.* [`GaussTransport.lean`](GaussTransport.lean). `IsSolutionDT.gauss_eq`. The previous lemma gives the equation for $`|\phi|^2`$, and the equation for $`F_{12}`$ is the curl of the equation for $`A`$. ∎

> <a id="st-10-8cp"></a>**Proposition 10.8(c)′ (Energy inequality for the difference).** Let the two solutions have the same Gauss tension field, let $`0\le\eta\in C^\infty_c(\mathbb R^2)`$, $`\rho=1+|\phi|+|\phi'|`$ and $`y(t)=\int\eta^2(|w|^2+|B|^2)\,dx`$. With a constant depending only on $`\lambda`$
>
> ```math
> \begin{align*}
> \frac{dy}{dt} + \|\eta\nabla B\|_{L^2_x}^2 &\lesssim \int\eta^2\bigl(|w||B|(|\mathbf D\phi|+|\mathbf D'\phi'|)+|w||B|^2\rho+(|w|+|B|)^2\rho^2\bigr)\,dx\\
> &\qquad + \int\eta|\nabla\eta|\bigl(|w||\mathbf D\phi-\mathbf D'\phi'|+|w||B|\rho+|B||\nabla B|\bigr)\,dx\,.
> \end{align*}
> ```

*Lean proof.* [`RoughDifference.lean`](RoughDifference.lean). `cutSq_deriv`. The function $`y`$ is `cutSq`, in [`Defs.lean`](Defs.lean). Products of $`B`$ with $`\delta(\overline\phi\,\mathbf D\phi)`$ are integrated by parts, so that no derivative of $`w`$ remains except in the terms with $`\nabla\eta`$. Since the Gauss tension fields agree, $`\mathrm{curl}\,B=-\frac12(|\phi|^2-|\phi'|^2)`$. ∎

> <a id="st-10-8dp"></a>**Proposition 10.8(d)′ (Logarithmic estimate).** Let $`0\le\eta\le1`$ with $`|\nabla\eta|\le\delta\le1`$ and $`\eta(x)=0`$ for $`|x|\ge4/\delta`$, and let $`y\le1`$. For every $`K\ge0`$, $`K`$ times the right-hand side of the previous inequality is at most
>
> ```math
> \tfrac12\|\eta\nabla B\|_{L^2_x}^2 + C(1+K)^2\bigl(1+|\log(y+\delta)|\bigr)(y+\delta)\,,
> ```
>
> where $`C`$ depends only on a bound for the norms of the two configurations in the energy class.

*Lean proof.* [`RoughEstimate.lean`](RoughEstimate.lean). `cutSq_source_le`. The terms with three factors are estimated by a product inequality with a logarithmic loss, of the type of the Brezis–Gallouët inequality ([`RoughEstimate/Product.lean`](RoughEstimate/Product.lean)). ∎

Now $`f=c\,(y+\delta)`$ satisfies (10.2) with a constant $`\mathcal K`$ as long as $`y\le1`$, and $`f(0)=c\,\delta`$. The local form of [Lemma 10.2](#st-10-2) gives $`y(t)\lesssim\delta^{\exp(-\mathcal Kt)}`$, and $`\delta\to0`$ with $`\eta\to1`$ gives $`w=B=0`$.

<a id="sec-differences"></a>

## 7. Differences from the paper

- (a) The inequalities (10.4), (10.6) and (10.7) are stated in integrated form, for increasing and decreasing time and with a cut-off that may depend on $`t`$. The paper differentiates the norms in time.
- (b) In (10.5) the commutator has the opposite sign.
- (c) Theorem 10.1 has $`N`$ and $`M`$ derivatives in place of $`2026`$ and $`100`$, with $`1\le M\le N`$ and $`N\ge2`$. The constant $`\kappa`$ and the time $`T_*`$ depend on $`\overline{\boxed{\scriptstyle\mathrm{G}}}`$ through a bound for $`\|\overline{\boxed{\scriptstyle\mathrm{G}}}(0)\|_{L^\infty_x}`$ and $`\|\overline{\boxed{\scriptstyle\mathrm{G}}}'(0)\|_{L^\infty_x}`$, and also on $`\lambda`$. If the initial distance is zero, there is no restriction on $`T`$.
- (d) In Lemma 10.2 the condition on $`\int\mathcal K`$ is empty if $`f(0)=0`$, as $`\log\log(1/0)=\infty`$.
- (e) Theorem 10.8 is proved directly in DeTurck gauge, for data in any gauge.
- (f) The remarks of the section are not formalised.
