# Section 7 in Lean: a guide to the formalisation

This folder contains a Lean 4 formalisation of Section 7 of *The Cauchy problem for Manton's Chern-Simons-Schrödinger equation*: the existence of the caloric-temporal-Coulomb gauge (Proposition 7.2), the equations for the potentials in this gauge (Proposition 7.3), the bounds for the potentials (Propositions 7.4 and 7.5), and the difference bounds (Proposition 7.6). Every statement has a complete proof. Definition 7.1 is stated in an equivalent form; see Section [3](#sec-regular). The differences from the paper are listed in Section [8](#sec-differences).

**Contents**

1. [How to use this folder](#sec-1)
2. [Setting](#sec-setting)
3. [Regular gauge transformations](#sec-regular)
4. [The equations for the potentials](#sec-equations)
5. [Bounds for the potentials](#sec-bounds)
6. [Differences of two solutions](#sec-diff)
7. [Structure of the proofs](#sec-structure)
8. [Differences from the paper](#sec-differences)

<a id="sec-1"></a>

## 1. How to use this folder

**Files.** All links are relative to the folder `css_gwp/Gauge`, which contains this document. The other parts of the paper have their own folders and guides: Section 1 is in [`../Introduction/README.md`](../Introduction/README.md), Section 2 in [`../Magnetic/README.md`](../Magnetic/README.md), Section 3 in [`../Caloric/README.md`](../Caloric/README.md), Section 4 in [`../Continuation/README.md`](../Continuation/README.md), Section 5 in [`../Paradifferential/README.md`](../Paradifferential/README.md), Section 6 in [`../Tension/README.md`](../Tension/README.md), Appendix A in [`../Conservation/README.md`](../Conservation/README.md), Appendix B in [`../Configurations/README.md`](../Configurations/README.md) and Appendix C in [`../Picard/README.md`](../Picard/README.md).

| In the paper | Subject | Lean file |
| :-- | :-- | :-- |
| Definition 7.1, notation | regular gauge transformations, (C-T), norms | [`Defs.lean`](Defs.lean) |
| after Definition 7.1 | invariance of (dP-CSS) | [`GaugeTransform.lean`](GaugeTransform.lean) |
| Proposition 7.2 | existence of the gauge | [`Existence.lean`](Existence.lean) |
| (7.1)–(7.4) | transport equations | [`Potentials.lean`](Potentials.lean) |
| (7.5) | modified Biot–Savart law | [`BiotSavart.lean`](BiotSavart.lean) |
| Proposition 7.4 | uniform bounds | [`Bounds.lean`](Bounds.lean) |
| Proposition 7.5 | bounds for caloric extensions | [`CaloricBound.lean`](CaloricBound.lean) |
| Proposition 7.6 | difference bounds | [`Differences.lean`](Differences.lean) |

Primed numbers mark statements that are not numbered in the paper or are not in it.

**Checking the proofs.** Run `lake build` in the main folder of the repository. This compiles every file of the project; the root of this part is [`css_gwp/Gauge.lean`](../Gauge.lean). The versions of Lean and Mathlib are fixed in `lean-toolchain` and `lakefile.toml`. All results live in the namespace `Magnetic`. The files of this folder contain no `sorry`, and the only axioms are the three standard ones of Mathlib (`propext`, `Classical.choice`, `Quot.sound`); to confirm this for a given theorem, write for example `#print axioms Magnetic.exists_ctc` in a file that imports `css_gwp.Gauge`.

<a id="sec-setting"></a>

## 2. Setting

Throughout, $`\lambda\gt 0`$, $`T,\underline s\gt 0`$, and $`(A,\phi)`$ is a smooth solution of (dP-CSS) on $`[0,T]\times\mathbb R^2\times[0,\underline s]`$ in the sense of Definition 5.1 (`IsSmoothDP`, in [`../Paradifferential/Defs.lean`](../Paradifferential/Defs.lean)). Underlined quantities are taken at $`s=\underline s`$. The potential $`A`$ is a one-form in the variables $`(s,t,x)`$, with components $`A_s`$, $`A_t`$ and $`A_x=(A_1,A_2)`$. As in Section 2 of the paper,

```math
(\partial_s)^{-1}f(s) = \int_s^{\underline s}f(s')\,ds'\,, \qquad (\partial_t)^{-1}f(t) = \int_0^tf(t')\,dt'\,,
```

so that $`\partial_s(\partial_s)^{-1}f = -f`$.

> <a id="st-7-0p"></a>**Definition 7.0′ (Gauge conditions).**
>
> - (a) $`A`$ is in *caloric gauge* if $`A_s = 0`$ on $`[0,T]\times\mathbb R^2\times[0,\underline s]`$.
> - (b) $`A`$ is in *caloric-temporal gauge* (C-T) if in addition $`\underline A_t = 0`$ on $`[0,T]\times\mathbb R^2`$.
> - (c) The initial data are in *Coulomb gauge* if $`\partial^j\underline A_j = 0`$ at $`t=0`$. ($`\underline{\mathrm{Coul}}`$)

*Lean proof.* [`Defs.lean`](Defs.lean).

- (a) The first condition of `IsCaloricTemporal`. The results that only need it have the hypothesis `∀ z ∈ dboxClosed T S, A z ds = 0`.
- (b) `IsCaloricTemporal`.
- (c) `∀ x, A.divX 0 S x = 0`, where `DConn.divX` is the divergence of $`A_x(t,s)`$. ∎

> <a id="st-7-0pp"></a>**Definition 7.0′′ (The two parts of the magnetic potential).** $`\mathbb P^{\mathrm{df}} A_x`$ and $`\mathbb P^{\mathrm{cf}} A_x`$ denote smooth functions on $`[0,T]\times\mathbb R^2\times[0,\underline s]`$ such that, for all $`t`$ and $`s`$, they are the divergence-free and the curl-free part of $`A_x(t,s)\in L^4_x`$ in the Helmholtz decomposition of Section 2.

*Lean proof.* [`Defs.lean`](Defs.lean). `IsPotentialDecomp`, with `B` for $`\mathbb P^{\mathrm{df}} A_x`$ and `C` for $`\mathbb P^{\mathrm{cf}} A_x`$. The decomposition at fixed $`t`$ and $`s`$ is `IsHelmholtz`, in [`../Magnetic/Defs.lean`](../Magnetic/Defs.lean). ∎

> <a id="st-7-0ppp"></a>**Lemma 7.0′′′.** In caloric gauge, $`\mathbb P^{\mathrm{df}} A_x`$ and $`\mathbb P^{\mathrm{cf}} A_x`$ exist and are smooth.

*Lean proof.* [`Potentials/Decomp.lean`](Potentials/Decomp.lean). `IsSmoothDP.exists_potentialDecomp`. ∎

> <a id="st-7-0pppp"></a>**Definition 7.0′′′′ (Fractional Sobolev norms).** For $`f:\mathbb R^2\to\mathbb R`$,
>
> ```math
> \begin{align*}
> \|f\|_{H^{1/2}_x} &= \|f\|_{L^2_x} + \Bigl(\iint\frac{|f(x)-f(y)|^2}{|x-y|^3}\,dx\,dy\Bigr)^{\frac12}\,,\\
> \|f\|_{H^{3/2}_x} &= \|f\|_{L^2_x} + \|\nabla f\|_{H^{1/2}_x}\,.
> \end{align*}
> ```

*Lean proof.* [`Defs.lean`](Defs.lean). `halfNorm` and `threeHalvesNorm`. ∎

<a id="sec-regular"></a>

## 3. Regular gauge transformations

> <a id="st-7-1"></a>**Definition 7.1.** A function $`\chi:[0,T]\times\mathbb R^2\times[0,\underline s]\to\mathbb R`$ is a *regular gauge transformation* if it is smooth and
>
> - (a) $`\partial_t\chi,\ \partial_s\chi,\ \nabla^{(2)}\chi\in C^\infty_{t,s}H^\infty_x([0,T]\times\mathbb R^2\times[0,\underline s])`$,
> - (b) $`\nabla\chi(t,s)\in L^4_x`$ for all $`t\in[0,T]`$ and $`s\in[0,\underline s]`$.

*Lean proof.* [`Defs.lean`](Defs.lean). `IsRegularGauge`. ∎

The paper asks for $`\nabla\chi\in C^\infty_{t,s}L^4_x`$ in place of (b). The two definitions are equivalent: by (a), the derivatives $`\partial_t\nabla\chi`$ and $`\partial_s\nabla\chi`$ are in $`C^\infty_{t,s}H^\infty_x`$, hence in $`C^\infty_{t,s}L^4_x`$, and so it suffices that $`\nabla\chi(t,s)\in L^4_x`$ for one $`(t,s)`$.

The condition on $`\nabla\chi`$ is in $`L^4_x`$ and not in $`L^2_x`$ because of Proposition 7.2. There, $`\chi`$ contains the term $`\theta = \Delta^{-1}\partial^\ell\underline{\widetilde A}_\ell{}_{|t=0}`$, and

```math
\nabla\theta = \mathbb P^{\mathrm{cf}}\underline{\widetilde A}_x{}_{|t=0}\,.
```

The potentials of finite-energy configurations are in $`L^4_x`$, but in general not in $`L^2_x`$, and the same holds for $`\nabla\theta`$. Its derivatives are in $`H^\infty_x`$. The following two results show that the class is suitable.

> <a id="st-7-1p"></a>**Lemma 7.1′.** Let $`\chi`$ be smooth on $`[0,T]\times\mathbb R^2\times[0,\underline s]`$.
>
> - (a) If $`\nabla_{t,x,s}\chi\in C^\infty_{t,s}H^\infty_x`$, then $`\chi`$ is a regular gauge transformation.
> - (b) If $`\chi`$ is a regular gauge transformation and $`(A,\phi)`$ is a smooth solution of (dP-CSS), then $`(A+d\chi,e^{i\chi}\phi)`$ is a smooth solution of (dP-CSS).

*Lean proof.* [`GaugeTransform.lean`](GaugeTransform.lean).

- (a) `IsRegularGauge.of_hinf`, in [`GaugeTransform/Regular.lean`](GaugeTransform/Regular.lean).
- (b) `IsSmoothDP.gauge`. The potential $`A+d\chi`$ is `DConn.gaugeBox`, in [`Defs.lean`](Defs.lean). ∎

> <a id="st-7-2"></a>**Proposition 7.2.** Let $`(\widetilde A,\widetilde\phi)`$ be a smooth solution of (dP-CSS) on $`[0,T]\times\mathbb R^2\times[0,\underline s]`$. There is a smooth function $`\theta`$ on $`\mathbb R^2`$ with $`\Delta\theta = \partial^\ell\underline{\widetilde A}_\ell{}_{|t=0}`$ and $`\nabla\theta\in L^4_x`$ such that
>
> ```math
> \chi := (\partial_s)^{-1}\widetilde A_s - (\partial_t)^{-1}\underline{\widetilde A}_t - \theta
> ```
>
> is a regular gauge transformation, and
>
> ```math
> A := \widetilde A + d\chi\,, \qquad \phi := e^{i\chi}\widetilde\phi
> ```
>
> is a smooth solution of (dP-CSS) in caloric-temporal gauge (C-T) with initial data in Coulomb gauge ($`\underline{\mathrm{Coul}}`$).

*Lean proof.* [`Existence.lean`](Existence.lean). `exists_ctc`. The function $`\chi`$ is `ctcGauge`, in [`Defs.lean`](Defs.lean). ∎

The function $`\theta`$ is the one that the paper writes as $`\Delta^{-1}\partial^\ell\underline{\widetilde A}_\ell{}_{|t=0}`$. It is unique up to a constant, by Liouville's theorem.

<a id="sec-equations"></a>

## 4. The equations for the potentials

> <a id="st-7-2p"></a>**Lemma 7.2′.** In caloric gauge, $`\partial^jA_j(t,s) = \partial^j\underline A_j(t)`$ for all $`t\in[0,T]`$ and $`s\in[0,\underline s]`$. In particular, the Coulomb conditions at $`s=0`$ and at $`s=\underline s`$ are equivalent.

*Lean proof.* [`Potentials/DivX.lean`](Potentials/DivX.lean). `IsSmoothDP.divX_eq`. ∎

> <a id="st-7-3"></a>**Proposition 7.3.** Let $`(A,\phi)`$ be a smooth solution of (dP-CSS) in caloric-temporal gauge (C-T) with initial data in Coulomb gauge ($`\underline{\mathrm{Coul}}`$).
>
> - (a) The electric potential obeys
>
>   ```math
>   \partial_sA_t = \partial^\ell F_{\ell t}\,, \qquad \underline A_t = 0\,. \tag{7.1}
>   ```
>
> - (b) The curl-free part of the magnetic potential does not depend on $`s`$:
>
>   ```math
>   \partial_s\mathbb P^{\mathrm{cf}} A_x = 0\,, \qquad \mathbb P^{\mathrm{cf}} A_x(t,s) = \mathbb P^{\mathrm{cf}}\underline A_x(t)\,. \tag{7.2}
>   ```
>
> - (c) At $`s=\underline s`$, for $`t\in(0,T)`$,
>
>   ```math
>   \partial_t\mathbb P^{\mathrm{cf}}\underline A_x = \mathbb P^{\mathrm{cf}}\underline F_{tx}\,, \qquad \mathbb P^{\mathrm{cf}}\underline A_x{}_{|t=0} = 0\,. \tag{7.3}
>   ```
>
> - (d) The divergence-free part of the magnetic potential obeys
>
>   ```math
>   \partial_s\mathbb P^{\mathrm{df}} A_k = \partial^\ell F_{\ell k}\,. \tag{7.4}
>   ```
>
> - (e) For $`t\in[0,T]`$ and $`s\in(0,\underline s]`$,
>
>   ```math
>   \mathbb P^{\mathrm{df}} A_x = \nabla^\perp\Delta^{-1}\Bigl((1-|\phi|^2)F_{12} + 2\Im\bigl(\overline{\mathbf D_1\phi}\,\mathbf D_2\phi\bigr)\Bigr) - \mathbb P^{\mathrm{df}}\Im\bigl(\overline{\vphantom{A}\phi}\,\mathbf D_x\phi\bigr)\,, \tag{7.5}
>   ```
>
>   where $`\nabla^\perp = (-\partial_2,\partial_1)`$.

*Lean proof.* Folder `Potentials` and [`BiotSavart.lean`](BiotSavart.lean).

- (a) `IsSmoothDP.at_transport`, in [`Potentials/AtTransport.lean`](Potentials/AtTransport.lean).
- (b) `IsPotentialDecomp.cf_transport`, in [`Potentials/CfTransport.lean`](Potentials/CfTransport.lean).
- (c) `IsPotentialDecomp.cf_transport_time`, in [`Potentials/CfTime.lean`](Potentials/CfTime.lean).
- (d) `IsPotentialDecomp.df_transport`, in [`Potentials/DfTransport.lean`](Potentials/DfTransport.lean).
- (e) `IsPotentialDecomp.modified_biot_savart`, in [`BiotSavart.lean`](BiotSavart.lean). It is Lemma A.3 at fixed $`t`$ and $`s`$; see [`../Conservation/README.md`](../Conservation/README.md). ∎

Parts (b) and (d) only need the caloric gauge, part (a) does not need the Coulomb condition, and part (e) holds in every gauge.

<a id="sec-bounds"></a>

## 5. Bounds for the potentials

> <a id="st-7-4"></a>**Proposition 7.4.** Let $`(A,\phi)`$ be a smooth solution of (dP-CSS) in caloric-temporal gauge (C-T) with initial data in Coulomb gauge ($`\underline{\mathrm{Coul}}`$), and let $`N\in\mathbb N_0`$. The implicit constants depend on $`\underline s`$, $`\lambda`$ and, in (7.6), on $`N`$, and not on $`T`$ and the solution.
>
> - (a) (Curl-free part)
>
>   ```math
>   \bigl\| \mathbb P^{\mathrm{cf}} A_x \bigr\|_{L^\infty_{t,s}H^N_x} \lesssim T\,, \tag{7.6}
>   ```
>
> - (b) (Divergence-free part)
>
>   ```math
>   \bigl\| \mathbb P^{\mathrm{df}} A_x \bigr\|_{L^\infty_{t,s}L^4_x} + \bigl\| \nabla\mathbb P^{\mathrm{df}} A_x \bigr\|_{L^\infty_{t,s}H^{1/2}_x} \lesssim 1\,, \tag{7.7}
>   ```
>
> - (c) (Uniform bound for the magnetic potential)
>
>   ```math
>   \bigl\| A_x \bigr\|_{L^\infty_{t,x,s}} + \bigl\| \partial^jA_j \bigr\|_{L^\infty_{t,x,s}} \lesssim 1+T\,, \tag{7.8}
>   ```
>
> - (d) (Uniform bound for the electric potential) for $`s\in(0,\underline s]`$,
>
>   ```math
>   \bigl\| A_t(s) \bigr\|_{L^\infty_{t,x}} \lesssim 1+\log^2\Bigl(\frac{\underline s}s\Bigr)\,. \tag{7.9}
>   ```

*Lean proof.* [`Bounds.lean`](Bounds.lean).

- (a) `cf_bound`, in [`Bounds/CfBound.lean`](Bounds/CfBound.lean).
- (b) `df_bound`, in [`Bounds/DfBound.lean`](Bounds/DfBound.lean).
- (c) `conn_uniform`, in [`Bounds/ConnUniform.lean`](Bounds/ConnUniform.lean).
- (d) `at_uniform`, in [`Bounds/AtUniform.lean`](Bounds/AtUniform.lean). ∎

Part (b) only needs the caloric gauge, and part (d) does not need the Coulomb condition.

> <a id="st-7-5"></a>**Proposition 7.5.** Let $`(A,\phi)\in\mathscr E^1([0,\underline s])`$ be a caloric extension on $`\mathbb R^2\times[0,\underline s]`$, and let $`N\in\mathbb N_0`$. The curl-free part $`\mathbb P^{\mathrm{cf}} A_x`$ does not depend on $`s`$, and the smooth representative of $`\mathbb P^{\mathrm{df}} A_x`$ obeys the following bounds. The implicit constants depend on $`\underline s`$, $`\lambda`$ and $`N`$.
>
> - (a) (High-frequency part)
>
>   ```math
>   \bigl\| \mathbb P^{\mathrm{df}} A_x - \mathbb P^{\mathrm{df}}\underline A_x \bigr\|_{L^\infty_sH^{3/2}_x} \lesssim 1\,, \tag{7.10}
>   ```
>
> - (b) (Low-frequency part)
>
>   ```math
>   \bigl\| \mathbb P^{\mathrm{df}}\underline A_x \bigr\|_{L^4_x} + \bigl\| \nabla\mathbb P^{\mathrm{df}}\underline A_x \bigr\|_{H^N_x} \lesssim 1\,, \tag{7.11}
>   ```
>
> - (c) (Magnetic potential)
>
>   ```math
>   \bigl\| \mathbb P^{\mathrm{df}} A_x \bigr\|_{L^\infty_sL^4_x} + \bigl\| \nabla\mathbb P^{\mathrm{df}} A_x \bigr\|_{L^\infty_sH^{1/2}_x} \lesssim 1\,. \tag{7.12}
>   ```

*Lean proof.* [`CaloricBound.lean`](CaloricBound.lean). `CaloricExt.df_bound`. The three bounds are the second, third and fourth part of the conclusion. Here $`L^\infty_s`$ is the supremum over $`s\in(0,\underline s]`$. ∎

> <a id="st-7-5p"></a>**Corollary 7.5′.** Every configuration $`(A,\phi)\in\mathfrak E(\underline s)`$ on $`\mathbb R^2`$ in Coulomb gauge obeys $`\|A\|_{L^4_x} \lesssim_{\underline s,\lambda} 1`$.

*Lean proof.* [`CaloricBound.lean`](CaloricBound.lean). `coulomb_L4_bound`. This is the remark after Proposition 7.5. ∎

<a id="sec-diff"></a>

## 6. Differences of two solutions

> <a id="st-7-6"></a>**Proposition 7.6.** Let $`(A,\phi)`$, $`(A',\phi')`$ be smooth solutions of (dP-CSS) on $`[0,T]\times\mathbb R^2\times[0,\underline s]`$ in caloric-temporal gauge (C-T). Let $`t\in(0,T)`$, $`0\lt s_*\lt \frac1{1000}\underline s`$ and $`N,M\in\mathbb N_0`$. The implicit constants depend on $`\underline s`$, $`\lambda`$, $`N`$ and $`M`$, and not on $`T`$, $`s_*`$, $`t`$ and the solutions.
>
> - (a) (Magnetic potential) The two norms on the left are differentiable in $`t`$, and
>
>   ```math
>   \begin{align*}
>   \Bigl|\frac d{dt}\bigl\| \nabla\delta\underline A_x \bigr\|_{H^M_x}^2\Bigr| &\lesssim \log^{\frac12}\Bigl(\frac{\underline s}{s_*}\Bigr)\bigl(|s_*| + |\mathrm{dist}_{\mathscr{E}^0}|^2\bigr)\,, \tag{7.13}\\
>   \Bigl|\frac d{dt}\bigl\| \delta\underline A_x \bigr\|_{L^4_x}^2\Bigr| &\lesssim \log^{\frac12}\Bigl(\frac{\underline s}{s_*}\Bigr)\bigl(|s_*| + |\mathrm{dist}_{\mathscr{E}^0}|^2\bigr)\,. \tag{7.14}
>   \end{align*}
>   ```
>
> - (b) (Electric potential) For $`s\in[0,\underline s]`$,
>
>   ```math
>   \bigl\| \delta A_t(s) \bigr\|_{L^2_x} \lesssim \log^{\frac12}\Bigl(\frac{\underline s}{s_*}\Bigr)\bigl(|s_*|^{\frac12} + \mathrm{dist}_{\mathscr{E}^0}\bigr)\,. \tag{7.15}
>   ```

*Lean proof.* [`Differences.lean`](Differences.lean).

- (a) `connEnergy_deriv`, in [`Differences/ConnEnergy.lean`](Differences/ConnEnergy.lean), for (7.13), and `connFour_deriv`, in [`Differences/ConnFour.lean`](Differences/ConnFour.lean), for (7.14). The squares of the norms are `connEnergy` and `connFour`, in [`Defs.lean`](Defs.lean).
- (b) `at_diff`, in [`Differences/AtDiff.lean`](Differences/AtDiff.lean). ∎

The distance $`\mathrm{dist}_{\mathscr{E}^0}`$ is the one of the guide to Section 6, with $`N`$ and $`M`$ in place of $`2026`$ and $`100`$; see [`../Tension/README.md`](../Tension/README.md).

<a id="sec-structure"></a>

## 7. Structure of the proofs

- (a) *Tools.* These files do not depend on the equation.

  - [`Helmholtz.lean`](Helmholtz.lean) contains the Helmholtz decomposition with smooth representatives, for vector fields in $`H^\infty_x`$, for vector fields in $`L^4_x`$ with derivatives in $`H^\infty_x`$, and for divergence-free vector fields in $`L^4_x`$ with curl in $`H^\infty_x`$.
  - [`Primitive.lean`](Primitive.lean) contains the regularity of $`\int_s^{\underline s}f`$ and $`\int_0^tf`$ up to the boundary.
  - [`HalfNorm.lean`](HalfNorm.lean) contains the properties of $`H^{1/2}_x`$ that are needed: the triangle inequality, the interpolation between $`L^2_x`$ and $`H^1_x`$, Minkowski's inequality, and Fatou's lemma.
  - [`NewtonL4.lean`](NewtonL4.lean) contains the bound $`\bigl\| \nabla\Delta^{-1}f \bigr\|_{L^4_x} \lesssim \|f\|_{L^1_x} + \|f\|_{L^2_x}`$.

- (b) *Existence of the gauge.* By Appendix C and the Helmholtz decomposition, $`\nabla\theta = \mathbb P^{\mathrm{cf}}\underline{\widetilde A}_x{}_{|t=0}`$ has a smooth potential $`\theta`$ with derivatives in the right spaces. The other two terms of $`\chi`$ are primitives of functions in $`C^\infty_{t,s}H^\infty_x`$. Lemma 7.1′ then gives the smooth solution in the new gauge.

- (c) *Equations.* In caloric gauge, $`\underline A_x-A_x(s) = \int_s^{\underline s}\partial^\ell F_{\ell x}`$ is divergence-free and in $`C^\infty_{t,s}H^\infty_x`$. The curl-free part is hence independent of $`s`$. At $`s=\underline s`$, the path $`\partial_t\underline A_x`$ is in $`C^\infty_tH^\infty_x`$; its Helmholtz decomposition, integrated in $`t`$ and added to the decomposition of $`\underline A_x`$ at $`t=0`$, gives the smooth representatives of $`\mathbb P^{\mathrm{df}} A_x`$ and $`\mathbb P^{\mathrm{cf}} A_x`$ and the equation (7.3).

- (d) *Bounds.* Proposition 7.5 is proved from (7.4) and (7.5), as in the paper. For (7.11), the function in the brackets of (7.5) is a sum of products of two functions in $`L^2_x\cap L^4_x`$, so it is in $`L^1_x\cap L^2_x`$, and [`NewtonL4.lean`](NewtonL4.lean) applies. The paper uses the Hardy–Littlewood–Sobolev inequality $`L^{4/3}_x\to L^4_x`$ instead. The bound (7.7) is (7.12) at each time $`t`$, for $`s\gt 0`$, and Fatou's lemma gives $`s=0`$. The other bounds are proved as follows.

  - For (7.6), $`\mathbb P^{\mathrm{cf}} A_x(t,s)`$ is the curl-free part of $`\int_0^t\underline F_{tx}`$, which is bounded by (6.3). The paper uses the smoothing from the heat-time $`\frac12\underline s`$ and the Ampère tension field instead.
  - For (7.8), $`A_x(s) = \underline A_x - \int_s^{\underline s}\partial^\ell F_{\ell x}`$. The first term is bounded by (7.6), (7.11) and Sobolev's inequality, and the integral by (6.2). The paper uses (7.6), (7.7) and Sobolev's inequality.
  - For (7.9), the equation (7.1) is integrated in $`s`$, with (6.3) and the Brezis–Gallouët inequality, as in the paper.

- (e) *Differences.* At $`s=\underline s`$, $`\partial_t\delta\underline A_x = \delta\underline F_{tx}`$. Hence

  ```math
  \Bigl|\frac d{dt}\bigl\| \delta\underline A_x \bigr\|^2\Bigr| \le 2\,\bigl\| \delta\underline A_x \bigr\|\,\bigl\| \delta\underline F_{tx} \bigr\|
  ```

  in the norms of (7.13) and (7.14). The first factor is at most $`\mathrm{dist}_{\mathscr{E}^0}`$, and the second is bounded by (6.13). The paper only states the bound for the second factor. The bound (7.15) follows from (6.12), as in the paper.

<a id="sec-differences"></a>

## 8. Differences from the paper

- (a) The condition on $`\nabla\chi`$ in Definition 7.1 is stated for each $`(t,s)`$, which is equivalent to the condition in the paper; see Section [3](#sec-regular).
- (b) Proposition 7.2 is stated for smooth solutions. The paper also states it for configurations that solve (dP-CSS) without further regularity, where $`\chi`$ need not be defined.
- (c) The projection $`\mathbb P^{\mathrm{cf}}`$ on the right side of (7.3) is the one in $`L^2_x`$.
- (d) In (7.1), (7.4) and (7.5) the paper writes the right sides schematically. The precise terms and signs are given in Proposition 7.3. The paper states (7.5) at $`s=\underline s`$; it holds for all $`s\in(0,\underline s]`$.
- (e) The equation (7.3) and the bounds (7.13)–(7.15) are stated for $`0\lt t\lt T`$, because $`F_{tx}`$ contains a derivative in $`t`$, and (7.15) uses the bound (6.12) for it. The differential equations in (7.1), (7.2) and (7.4) are stated in the interior of $`[0,T]\times\mathbb R^2\times[0,\underline s]`$, and the identities for $`\underline A_t`$ and $`\mathbb P^{\mathrm{cf}} A_x(t,s)`$ on the whole set.
- (f) The order $`100`$ in (7.6), (7.11) and (7.13) is replaced by an arbitrary order, and so are the orders $`2026`$ and $`100`$ in $`\mathrm{dist}_{\mathscr{E}^0}`$.
- (g) The constants depend on $`\lambda`$ as well as on $`\underline s`$. The paper does not mention this.
- (h) The norms of $`H^{1/2}_x`$ and $`H^{3/2}_x`$ are defined by the double integral above, and not by the Fourier transform. The two definitions give equivalent norms.
- (i) The small number $`\varepsilon`$ in the definition of $`\mathfrak E(\underline s)`$ is $`\frac12`$, as in the guide to Section 3, [`../Caloric/README.md`](../Caloric/README.md).
- (j) In Proposition 7.6 the condition on $`s_*`$ is $`0\lt s_*\lt \frac1{1000}\underline s`$, as in Proposition 6.3. The bounds (7.13) and (7.14) are stated for the absolute value of the derivative.
- (k) The heuristic discussion before Proposition 7.4 and the two remarks after it, on bounds with $`H^{1-\gamma}_x`$ and $`L^p_x`$, are not formalised.
