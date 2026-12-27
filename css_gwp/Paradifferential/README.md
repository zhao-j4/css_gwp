# Section 5 in Lean: a guide to the formalisation

This folder contains a Lean 4 formalisation of Section 5 of *The Cauchy problem for Manton's Chern-Simons-Schrödinger equation*: the paradifferential formulation (dP-CSS), its gauge covariance, the existence of smooth solutions (Proposition 5.2) and the equations of motion (Proposition 5.3). Every statement has a complete proof. The equations of motion are stated with all their terms and constants, not schematically.

**Contents**

1. [How to use this folder](#sec-1)
2. [The equations](#sec-equations)
3. [Smooth solutions](#sec-smooth)
4. [The heat equation with a parameter](#sec-heat)
5. [The equations of motion](#sec-motion)
6. [Differences from the paper](#sec-differences)

<a id="sec-1"></a>

## 1. How to use this folder

**Files.** All links are relative to the folder `css_gwp/Paradifferential`, which contains this document. The other parts of the paper have their own folders and guides: Section 1 is in [`../Introduction/README.md`](../Introduction/README.md), Section 2 in [`../Magnetic/README.md`](../Magnetic/README.md), Section 3 in [`../Caloric/README.md`](../Caloric/README.md), Section 4 in [`../Continuation/README.md`](../Continuation/README.md), Appendix A in [`../Conservation/README.md`](../Conservation/README.md), Appendix B in [`../Configurations/README.md`](../Configurations/README.md) and Appendix C in [`../Picard/README.md`](../Picard/README.md).

| In the paper | Subject | Lean file |
| :-- | :-- | :-- |
| (dP-$`\phi`$), (dP-$`A`$), $`\mathrm{CSS}`$, $`\mathrm{Amp}`$ | equations and tension fields | [`Defs.lean`](Defs.lean) |
| Gauge covariance | $`A_{\mathbf a} \mapsto A_{\mathbf a} + \partial_{\mathbf a}\chi`$, $`\phi \mapsto e^{i\chi}\phi`$ | [`Gauge.lean`](Gauge.lean) |
| Definition 5.1 | smooth solutions of (dP-CSS) | [`Defs.lean`](Defs.lean) |
| Proposition 5.2 | existence of smooth solutions | [`Existence.lean`](Existence.lean) |
| $`(\mathrm{Amp},\mathrm{CSS})_{\vert s=0} = 0`$ | tension fields at $`s = 0`$ | [`Tension.lean`](Tension.lean), [`TensionLimit.lean`](TensionLimit.lean) |
| Proposition 5.3, (5.1) | equation for $`(s\mathbf D^{(2)})\phi`$ | [`MotionSchrodinger.lean`](MotionSchrodinger.lean) |
| Proposition 5.3, (5.2)–(5.4) | heat equations | [`MotionHeat.lean`](MotionHeat.lean) |

Primed numbers mark statements that are not numbered in the paper or are not in it.

**Checking the proofs.** Run `lake build` in the main folder of the repository. This compiles every file of the project; the root of this part is [`css_gwp/Paradifferential.lean`](../Paradifferential.lean). The versions of Lean and Mathlib are fixed in `lean-toolchain` and `lakefile.toml`. All results live in the namespace `Magnetic`. The files of this folder contain no `sorry`, and the only axioms are the three standard ones of Mathlib (`propext`, `Classical.choice`, `Quot.sound`); to confirm this for a given theorem, write for example `#print axioms Magnetic.exists_smooth_dP` in a file that imports `css_gwp.Paradifferential`.

<a id="sec-equations"></a>

## 2. The equations

**Coordinates.** The space $`[0,T]\times\mathbb R^2\times[0,\underline s]`$ of the paper is a subset of the type `DSpace` $`= \mathbb R\times(\mathbb R\times\mathbb R^2)`$, whose points are written $`(s,(t,x))`$, heat-time first. The directions $`\partial_s,\partial_t,\partial_j`$ are `ds`, `dt`, `dx`. The open box $`0\lt s\lt \underline s`$, $`0\lt t\lt T`$ is `dbox`, and the closed box is `dboxClosed`. The indices $`1,2`$ of the paper are `0,1` in Lean, and norms take values in $`[0,\infty]`$. As in the other folders, $`\mathbf D_v\phi = \partial_v\phi - iA_v\phi`$ is `covD` and $`F_{vw} = \partial_vA_w-\partial_wA_v`$ is `curv`, for arbitrary directions $`v,w`$.

> <a id="st-5-0p"></a>**Definition 5.0′ (Equations and tension fields).** Let $`\lambda \in \mathbb R`$, and let $`\varepsilon_{jk}`$ be the antisymmetric symbol with $`\varepsilon_{12} = 1`$.
>
> - (a) The dynamic covariant heat equation is
>
>   ```math
>   \begin{align*}
>   \bigl(\mathbf D_s - \mathbf D^\ell\mathbf D_\ell\bigr)\phi &= 0\,, \tag{dP-$\phi$}\\
>   F_{s\mu} &= \partial^\ell F_{\ell\mu}\,, \qquad \mu = t,1,2\,. \tag{dP-$A$}
>   \end{align*}
>   ```
>
> - (b) The Schrödinger and Ampère tension fields are
>
>   ```math
>   \begin{align*}
>   \mathrm{CSS} &= \bigl(i\mathbf D_t + \mathbf D^j\mathbf D_j + \tfrac\lambda2(1-|\phi|^2)\bigr)\phi\,,\\
>   \mathrm{Amp}_j &= F_{tj} + \varepsilon_{jk}\bigl(\Im(\overline{\vphantom{A}\phi}\,\mathbf D^k\phi) + \partial^\ell F{}_{\ell}{}^{k}\bigr)\,.
>   \end{align*}
>   ```

*Lean proof.* [`Defs.lean`](Defs.lean).

- (a) `SolvesDP`, the two equations at a point.
- (b) `schrTension` and `ampTension`. ∎

> <a id="st-5-0pp"></a>**Proposition 5.0′′ (Gauge covariance).** Let $`A`$ be of class $`C^1`$, and let $`\phi`$ and the real function $`\chi`$ be of class $`C^2`$, on an open set. The transformation
>
> ```math
> A_{\mathbf a} \mapsto A_{\mathbf a} + \partial_{\mathbf a}\chi\,, \qquad \phi \mapsto e^{i\chi}\phi
> ```
>
> maps solutions of the dynamic covariant heat equation to solutions, and it maps solutions of (CSS) to solutions.

*Lean proof.* [`Gauge.lean`](Gauge.lean).

- (a) The dynamic covariant heat equation: `SolvesDP.gauge_covariant`. Here $`\chi`$ may depend on $`s`$, $`t`$ and $`x`$.
- (b) (CSS): `SolvesCSS.gauge_covariant`. ∎

<a id="sec-smooth"></a>

## 3. Smooth solutions

**Notation from the other parts.** The Gauss tension field is $`\boxed{\scriptstyle\mathrm{G}} = \frac12(1-|\phi|^2) - F_{12}`$. The metric on configurations is $`\mathrm{dist}_{\mathfrak E}`$ (`distE`, in [`../Basic.lean`](../Basic.lean)), and $`\mathfrak E^\infty`$ is the class of smooth configurations of Definition 3.24 (`IsSmoothConfig`, in [`../Caloric/ExtDefs.lean`](../Caloric/ExtDefs.lean)). The covariant energies are

```math
\mathcal E^N[A,\phi] = \bigl\|1-|\phi|^2\bigr\|_{L^2_x}^2 + \|\boxed{\scriptstyle\mathrm{G}}\|_{H^N_x}^2 + \sum_{n=1}^N\|\mathbf D^{(n)}\phi\|_{L^2_x}^2\,, \qquad \texttt{covEnergy}\text{, in }\texttt{../Conservation/Defs.lean}\,.
```

Smooth solutions of (CSS) are `IsSmoothSolution`, in [`../Conservation/Defs.lean`](../Conservation/Defs.lean).

> <a id="st-5-1"></a>**Definition 5.1 (Smooth solutions of (dP-CSS)).** A configuration $`(A,\phi)`$, smooth on the closed box $`[0,T]\times\mathbb R^2\times[0,\underline s]`$, is a *smooth solution* of (dP-CSS) if it solves (dP-$`\phi`$) and (dP-$`A`$) for $`0\lt t\lt T`$, $`0\lt s\lt \underline s`$, its restriction to $`s=0`$ solves (CSS) for $`0\lt t\lt T`$, and
>
> - (1) $`(A_x,\phi)(t,s) \in \mathfrak E^\infty`$ for all $`t\in[0,T]`$, $`s\in[0,\underline s]`$, and $`\sup_{s,t}\mathcal E^N[A_x(t,s),\phi(t,s)] \lt \infty`$ for every $`N`$,
> - (2) $`(A_x,\phi)(t,0) \in \mathfrak E(\underline s)`$ for every $`t \in [0,T]`$, and $`t\mapsto(A_x,\phi)(t,0)`$ is continuous for $`\mathrm{dist}_{\mathfrak E}`$,
> - (3) $`A_t, A_s, \nabla A_x \in C^\infty_{t,s}H^\infty_x`$.

*Lean proof.* [`Defs.lean`](Defs.lean). The definition is `IsSmoothDP`. The class $`C^\infty_{t,s}H^\infty_x`$ is `BoundedHinfDP`: every derivative in $`s`$, $`t`$ and $`x`$ is bounded in $`L^2_x`$, uniformly in $`(s,t)`$. The set $`\mathfrak E(\underline s)`$ is `MemE`, in [`../Caloric/Defs.lean`](../Caloric/Defs.lean), with the constant $`\varepsilon = \frac12`$ that is used for caloric extensions in Section 3. ∎

By smoothness, the equations also hold on the boundary of the box, if the derivatives there are taken from the inside; this remark is not formalised. The set $`\mathfrak E(\underline s)`$ is defined by the condition $`1 + \mathcal E_{\mathrm{AH}} + \|\nabla\boxed{\scriptstyle\mathrm{G}}\|_{L^2}^2 \lt \varepsilon\,\underline s^{-1}`$. This is the bound displayed after Definition 5.1 in the paper.

> <a id="st-5-2"></a>**Proposition 5.2 (Existence of smooth solutions of (dP-CSS)).** Let $`\lambda\ge0`$, $`T,\underline s\gt 0`$, and let $`(\overline A,\overline{\vphantom{A}\phi})`$ be a smooth solution of (CSS) on $`[0,T]\times\mathbb R^2`$ with $`(\overline A_x,\overline{\vphantom{A}\phi})(0) \in \mathfrak E(\underline s)`$. There is a smooth solution $`(A,\phi)`$ of (dP-CSS) on $`[0,T]\times\mathbb R^2\times[0,\underline s]`$ with $`(A_t,A_x,\phi)_{|s=0} = (\overline A,\overline{\vphantom{A}\phi})`$.

*Lean proof.* [`Existence.lean`](Existence.lean). The theorem is `exists_smooth_dP`. No gauge condition is imposed on $`(\overline A,\overline{\vphantom{A}\phi})`$. The proof has the following steps.

- (a) *The data.* In every gauge, $`\overline A_x`$ and $`\overline{\vphantom{A}\phi}`$ are bounded with all their derivatives in $`(t,x)`$, and $`\overline A_t`$, $`\nabla\overline A_x`$, $`\overline{\mathbf D}\overline{\vphantom{A}\phi}`$ and $`\frac12(1-|\overline{\vphantom{A}\phi}|^2)`$ belong to $`C^\infty_tH^\infty_x`$: `IsSmoothSolution.fields_of_solution`, in [`SolutionFields.lean`](SolutionFields.lean). The potential is bounded because $`\overline A_x\in L^4`$ and $`\nabla\overline A_x\in H^\infty`$. The time derivatives are read off from (CSS), one order at a time.
- (b) *The potential.* In the DeTurck gauge $`A_s = \partial^\ell A_\ell`$, (dP-$`A`$) becomes $`(\partial_s-\Delta)A_\mu = 0`$. We write $`A_\mu = \overline A_\mu + w_\mu`$, where $`(\partial_s-\Delta)w_\mu = \Delta\overline A_\mu`$ and $`w_\mu(0) = 0`$. This is solved by `exists_heat_box_real`, in [`HeatBox.lean`](HeatBox.lean), with $`t`$ as a parameter.
- (c) *The scalar field.* We write $`\phi = \overline{\vphantom{A}\phi} + u`$ with $`u(0) = 0`$. The function $`u`$ solves a linear heat equation with bounded coefficients and a source in $`C^\infty_{t,s}H^\infty_x`$, by `exists_heat_param`, in [`HeatParam.lean`](HeatParam.lean); see Section [4](#sec-heat). This step and the previous one are `DPExistence.exists_fields`, in [`Existence/Fields.lean`](Existence/Fields.lean); the identities for the DeTurck gauge are in [`Existence/Conn.lean`](Existence/Conn.lean).
- (d) *The slices.* They are configurations in $`\mathfrak E^\infty`$ by `exists_smoothConfig`, in [`Config.lean`](Config.lean). The bounds of $`\mathcal E^N`$ are uniform, since $`\frac12(1-|\phi|^2)`$, $`\boxed{\scriptstyle\mathrm{G}}`$ and $`\mathbf D^{(n)}\phi`$, $`n\ge1`$, belong to $`C^\infty_{t,s}H^\infty_x`$.
- (e) *The neighbourhood $`\mathfrak E(\underline s)`$.* The energy is conserved and $`\boxed{\scriptstyle\mathrm{G}}`$ does not depend on time, by `energy_conservation` and `IsSmoothSolution.gauss_eq`, in [`../Conservation/Conservation.lean`](../Conservation/Conservation.lean). Hence $`(\overline A_x,\overline{\vphantom{A}\phi})(t)\in\mathfrak E(\underline s)`$ for all $`t`$. ∎

The last step holds for every constant $`\varepsilon`$ in the definition of $`\mathfrak E(\underline s)`$.

> <a id="st-5-2p"></a>**Lemma 5.2′.** Let $`(A,\phi)`$ be a smooth solution of (CSS) on $`[0,T]\times\mathbb R^2`$, and let $`\lambda\ge0`$, $`\varepsilon,\underline s\in\mathbb R`$. For every $`t\in[0,T]`$, $`(A_x,\phi)(t)\in\mathfrak E(\underline s)`$ if and only if $`(A_x,\phi)(0)\in\mathfrak E(\underline s)`$.

*Lean proof.* [`Neighbourhood.lean`](Neighbourhood.lean). `IsSmoothSolution.memE_iff`. ∎

<a id="sec-heat"></a>

## 4. The heat equation with a parameter

The paper leaves the regularity of $`(A,\phi)`$ in $`(t,s,x)`$ to the reader. It is obtained here from the following statements on the box. The class $`C^\infty([0,\underline s]\times[0,T];H^\infty(\mathbb R^2))`$ is `HinfBox`, and the class of smooth functions that are bounded with all their derivatives is `CbBox`; both are defined in [`Box/Defs.lean`](Box/Defs.lean), and their calculus is in [`Box.lean`](Box.lean) and the folder `Box`.

> <a id="st-5-2pp"></a>**Proposition 5.2′′.** Let $`T,\underline s\gt 0`$ and $`f\in C^\infty([0,\underline s]\times[0,T];H^\infty)`$.
>
> - (a) The equation $`\partial_sw = \Delta w + f`$, $`w_{|s=0} = 0`$, has a solution $`w\in C^\infty([0,\underline s]\times[0,T];H^\infty)`$.
>
> - (b) If $`\partial_sw = \Delta w + \partial^kp_k + q`$ and $`w_{|s=0} = 0`$, with $`w,p_k,q`$ in the same class, then for all $`s`$ and $`t`$
>
>   ```math
>   \|w(s,t)\|_{L^2}^2 \le C\int_0^s\|p(r,t)\|_{L^2}^2 + \|q(r,t)\|_{L^2}^2\,dr\,, \qquad C = C(\underline s)\,.
>   ```
>
> - (c) Let $`b_k,c`$ be complex functions that are smooth and bounded with all their derivatives. The equation $`\partial_su = \Delta u + b^k\partial_ku + cu + f`$, $`u_{|s=0}=0`$, has a solution $`u\in C^\infty([0,\underline s]\times[0,T];H^\infty)`$.

*Lean proof.* [`HeatBox.lean`](HeatBox.lean) and [`HeatParam.lean`](HeatParam.lean).

- (a) `exists_heat_box`, and `exists_heat_box_real` for real functions. For fixed $`t`$ this is the linear theorem of Appendix C, `exists_linear_evolution`, in [`../Picard/LinearEvolution.lean`](../Picard/LinearEvolution.lean). The equation has constant coefficients, and so $`\partial_tw`$ solves the equation with the source $`\partial_tf`$.
- (b) `heat_box_energy`.
- (c) `exists_heat_param`. The solution is the limit of the iteration in which $`b^k\partial_ku + cu = \partial_k(b^ku) + (c-\partial_kb^k)u`$ is treated as a source. Let $`u_n`$ be the iterates, and let $`E_n(s)`$ be the square of the sum of the $`L^2_x`$-norms of the derivatives in $`t`$ and $`x`$ of $`u_{n+1}-u_n`$, up to a fixed order, at heat-time $`s`$ and a fixed time $`t`$. By (b), applied to these derivatives, $`E_{n+1}(s)\le C\int_0^sE_n`$, and hence $`E_n(s)\le K(Cs)^n/n!`$ with constants $`C,K`$ that do not depend on $`n`$, $`s`$ and $`t`$. The derivatives in $`s`$ follow from the equation. ∎

The theorem `exists_linear_evolution` does not give (c) directly: it requires real $`b_k`$, whereas $`b_k = -2iA_k`$ in the proof of Proposition 5.2.

<a id="sec-motion"></a>

## 5. The equations of motion

> <a id="st-5-2ppp"></a>**Lemma 5.2′′′ (Tension fields at $`s=0`$).**
>
> - (a) A configuration on $`[0,T]\times\mathbb R^2`$ solves (CSS) at a point if and only if $`\mathrm{CSS} = 0`$ and $`\mathrm{Amp} = 0`$ there.
>
> - (b) If $`(A,\phi)`$ is smooth on an open subset of $`\{(s,t,x)\}`$, then at each of its points the tension fields of $`(A,\phi)`$ are those of the restriction of $`(A,\phi)`$ to the heat-time $`s`$.
>
> - (c) If $`(A,\phi)`$ is a smooth solution of (dP-CSS), then for $`0\lt t\lt T`$ and $`x\in\mathbb R^2`$
>
>   ```math
>   (\mathrm{Amp},\mathrm{CSS})(t,x,s) \to (0,0) \qquad \text{as } s\to0^+\,.
>   ```

*Lean proof.* [`Tension.lean`](Tension.lean) and [`TensionLimit.lean`](TensionLimit.lean).

- (a) `solvesCSS_iff_tension`.
- (b) `schrTension_atS`.
- (c) `IsSmoothDP.tendsto_tension`. ∎

> <a id="st-5-3"></a>**Proposition 5.3 (Equations of motion).** Let $`(A,\phi)`$ be a smooth configuration on an open subset of $`\{(s,t,x)\}`$.
>
> - (1) For $`a,b\in\{1,2\}`$, without any equation,
>
>   ```math
>   \begin{align*}
>   \bigl(i\mathbf D_t+\mathbf D^j\mathbf D_j\bigr)(s\mathbf D_a\mathbf D_b\phi) = s\Bigl(&-\tfrac\lambda2(1-|\phi|^2)\,\mathbf D_a\mathbf D_b\phi + \lambda\Re(\overline{\vphantom{A}\phi}\,\mathbf D_a\mathbf D_b\phi)\,\phi + \lambda\Re(\overline{\mathbf D_a\phi}\,\mathbf D_b\phi)\,\phi\\
>   &+ \lambda\Re(\overline{\vphantom{A}\phi}\,\mathbf D_a\phi)\,\mathbf D_b\phi + \lambda\Re(\overline{\vphantom{A}\phi}\,\mathbf D_b\phi)\,\mathbf D_a\phi\\
>   &+ \partial_aF_{tb}\,\phi + F_{ta}\,\mathbf D_b\phi + F_{tb}\,\mathbf D_a\phi\\
>   &+ i\,\partial_a\partial^jF_{bj}\,\phi + i\,\partial^jF_{aj}\,\mathbf D_b\phi + i\,\partial^jF_{bj}\,\mathbf D_a\phi + 2i\,\partial_aF_{bj}\,\mathbf D^j\phi\\
>   &+ 2i\,F_{aj}\,\mathbf D^j\mathbf D_b\phi + 2i\,F_{bj}\,\mathbf D_a\mathbf D^j\phi + \mathbf D_a\mathbf D_b\,\mathrm{CSS}\Bigr)\,. \tag{5.1}
>   \end{align*}
>   ```
>
> If moreover $`(A,\phi)`$ solves the dynamic covariant heat equation, then
>
> - (2) for $`\mu,\nu\in\{t,1,2\}`$,
>
>   ```math
>   (\partial_s-\Delta)F_{\mu\nu} = 0\,, \tag{5.2}
>   ```
>
> - (3) for $`j\in\{1,2\}`$,
>
>   ```math
>   (\partial_s-\Delta)\mathrm{Amp}_j = -2\,\varepsilon_{jk}\Bigl(\Im\bigl(\overline{\mathbf D^\ell\phi}\,\mathbf D_\ell\mathbf D^k\phi\bigr) + F{}^{k}{}^{\ell}\,\Re(\overline{\vphantom{A}\phi}\,\mathbf D_\ell\phi)\Bigr)\,, \tag{5.3}
>   ```
>
> - (4) for the Schrödinger tension field,
>
>   ```math
>   \bigl(\mathbf D_s-\mathbf D^\ell\mathbf D_\ell\bigr)\mathrm{CSS} = 2F{}_{t}{}^{\ell}\,\mathbf D_\ell\phi - 2i\,\partial^\ell F{}_{\ell}{}^{j}\,\mathbf D_j\phi + \lambda\Bigl(|\mathbf D\phi|^2\,\phi + 2\Re(\overline{\vphantom{A}\phi}\,\mathbf D^\ell\phi)\,\mathbf D_\ell\phi\Bigr)\,. \tag{5.4}
>   ```

*Lean proof.* [`MotionSchrodinger.lean`](MotionSchrodinger.lean) and [`MotionHeat.lean`](MotionHeat.lean).

- (1) `hessian_schrodinger`. The operators $`\mathbf D_a\mathbf D_b`$ are applied to the definition of $`\mathrm{CSS}`$ and commuted with $`i\mathbf D_t+\mathbf D^j\mathbf D_j`$, by the commutator identities of Section 2 ([`../Magnetic/CovariantIdentities.lean`](../Magnetic/CovariantIdentities.lean)).
- (2) `curv_heat`. This follows from the Bianchi identity and (dP-$`A`$).
- (3) `ampTension_heat`. By (2), only the charge current contributes.
- (4) `schrTension_heat`. The right side is the sum of the commutators of $`\mathbf D_s-\mathbf D^\ell\mathbf D_\ell`$ with $`i\mathbf D_t`$, $`\mathbf D^j\mathbf D_j`$ and $`\frac\lambda2(1-|\phi|^2)`$, applied to $`\phi`$. ∎

The schematic equations of the paper follow from (5.1)–(5.4) by distributing the powers of $`s`$.

<a id="sec-differences"></a>

## 6. Differences from the paper

- (a) The equations of motion are stated on open sets, hence in the interior of the box. The paper states them on the closed box. For a smooth solution the values at $`s=0`$ and $`t=0,T`$ are limits from the interior; Lemma 5.2′′′ (c) is the instance that is used as initial data for (5.3) and (5.4).
- (b) The constant $`\varepsilon`$ in the definition of $`\mathfrak E(\underline s)`$ is $`\frac12`$ in Definition 5.1 and Proposition 5.2. In the paper it is a small constant. By Lemma 5.2′, a smaller constant for the data at $`t = 0`$ is inherited by all times.
- (c) Proposition 5.2 is proved for $`\lambda\ge0`$; the paper assumes $`\lambda\gt 0`$. As in the paper, no gauge condition is imposed on the data.
- (d) The proof of Proposition 5.2 does not use the covariant energy estimates that the paper cites. The regularity of $`(A,\phi)`$ is read off from the heat equations for $`A-\overline A`$ and $`\phi-\overline{\vphantom{A}\phi}`$.
- (e) The remark after Proposition 5.2 on the caloric gauge and the literature remarks are not formalised.
