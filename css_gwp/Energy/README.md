# Section 9 in Lean: a guide to the formalisation

This folder contains a Lean 4 formalisation of Section 9 of *The Cauchy problem for Manton's Chern-Simons-Schrödinger equation*: the covariant energy and Strichartz estimates for smooth solutions on short time intervals (Theorem 9.1), the global bounds (Corollary 9.2), and the estimate of the perturbative terms (Proposition 9.3). It also proves the control parameter bound of Section 4 (Proposition 4.3), which the paper defers to Section 9. With it, the global regularity theorem (Theorem 4.4) holds without further hypotheses. Every statement has a complete proof. The differences from the paper are listed in Section [7](#sec-differences).

**Contents**

1. [How to use this folder](#sec-1)
2. [Setting](#sec-setting)
3. [The perturbative terms](#sec-perturbative)
4. [Estimates on short time intervals](#sec-short)
5. [Global bounds](#sec-global)
6. [Global regularity](#sec-regularity)
7. [Differences from the paper](#sec-differences)

<a id="sec-1"></a>

## 1. How to use this folder

**Files.** All links are relative to the folder `css_gwp/Energy`, which contains this document. The other parts of the paper have their own folders and guides: Section 1 is in [`../Introduction/README.md`](../Introduction/README.md), Section 2 in [`../Magnetic/README.md`](../Magnetic/README.md), Section 3 in [`../Caloric/README.md`](../Caloric/README.md), Section 4 in [`../Continuation/README.md`](../Continuation/README.md), Section 5 in [`../Paradifferential/README.md`](../Paradifferential/README.md), Section 6 in [`../Tension/README.md`](../Tension/README.md), Section 7 in [`../Gauge/README.md`](../Gauge/README.md), Section 8 in [`../Strichartz/README.md`](../Strichartz/README.md), Appendix A in [`../Conservation/README.md`](../Conservation/README.md), Appendix B in [`../Configurations/README.md`](../Configurations/README.md) and Appendix C in [`../Picard/README.md`](../Picard/README.md).

| In the paper | Subject | Lean file |
| :-- | :-- | :-- |
| notation | norms, envelopes without upper bounds | [`Defs.lean`](Defs.lean) |
| Proposition 9.3 | perturbative terms | [`Nonlinear.lean`](Nonlinear.lean) |
| (9.2) | energy estimate | [`Propagation.lean`](Propagation.lean) |
| (9.3) | Strichartz estimate | [`Strichartz.lean`](Strichartz.lean) |
| (9.1) | control parameter bound | [`Control.lean`](Control.lean), [`ControlBound.lean`](ControlBound.lean) |
| Theorem 9.1 | the three estimates together | [`Main.lean`](Main.lean) |
| Corollary 9.2 | global bounds | [`Global.lean`](Global.lean) |
| Proposition 4.3, Theorem 4.4 | global regularity | [`ControlParameter.lean`](ControlParameter.lean) |

Primed numbers mark statements that are not numbered in the paper or are not in it.

**Checking the proofs.** Run `lake build` in the main folder of the repository. This compiles every file of the project; the root of this part is [`css_gwp/Energy.lean`](../Energy.lean). The versions of Lean and Mathlib are fixed in `lean-toolchain` and `lakefile.toml`. All results of this folder live in the namespace `Magnetic`. The files contain no `sorry`, and the only axioms are the three standard ones of Mathlib (`propext`, `Classical.choice`, `Quot.sound`); to confirm this for a given theorem, write for example `#print axioms Magnetic.covariant_estimates` in a file that imports `css_gwp.Energy`.

<a id="sec-setting"></a>

## 2. Setting

Throughout, $`\lambda\gt 0`$, $`T,\underline s\gt 0`$, and $`(A,\phi)`$ is a smooth solution of (dP-CSS) on $`[0,T]\times\mathbb R^2\times[0,\underline s]`$ in the sense of Definition 5.1 (`IsSmoothDP`, in [`../Paradifferential/Defs.lean`](../Paradifferential/Defs.lean)). Since $`\mathfrak E(\underline s)`$ is defined with $`\varepsilon=\frac12`$, as in the guide to Section 3, there are such solutions only for $`\underline s\lt \frac12`$. A bar denotes the value at $`s=0`$ and an underline the value at $`s=\underline s`$. As in Section 8, $`\mathcal C^\sharp(t,s) = \|\overline{\boxed{\scriptstyle\mathrm{G}}}(t)\|_{L^\infty_x} + \|\phi(t,s)\|_{L^\infty_x}^2 + \underline s^{-1}`$ and $`\mathsf P = i\mathbf D_t+\mathbf D^j\mathbf D_j`$ at heat-time $`s`$. The profile of the solution is

```math
\mathtt e^1[A,\phi](t,s) = \bigl\| s^{-\frac12}(s\nabla^{(2)})e^{s\Delta}\overline{\boxed{\scriptstyle\mathrm{G}}}(t) \bigr\|_{L^2_x}^2 + \bigl\| s^{-\frac12}(s\mathbf D^{(2)})\phi(t,s) \bigr\|_{L^2_x}^2\,.
```

> <a id="st-9-0ap"></a>**Definition 9.0(a)′ (Envelopes).** Let $`\mathtt c:(0,\underline s]\to[0,\infty)`$ be slowly varying, as in Section 3, with $`\sqrt{\mathtt e^1[A,\phi](t,s)}\le\mathtt c(s)`$, and let $`K\ge0`$.
>
> - (a) $`\mathtt c`$ is an $`\mathfrak E`$-*frequency envelope* at time $`t`$ with constant $`K`$ if $`\sqrt{\mathcal E_{\mathrm{AH}}(t)}\le K\mathtt c(\underline s)`$, $`\mathtt c(\underline s)\le K\sqrt{\mathcal F(t)}`$ and $`\int_0^{\underline s}\mathtt c(s)^2\,\frac{ds}s\le K\mathcal F(t)`$, where $`\mathcal F(t)=\mathcal E_{\mathrm{AH}}(t)+\|\nabla\overline{\boxed{\scriptstyle\mathrm{G}}}(t)\|_{L^2_x}^2`$, as in Section 3.
> - (b) $`\mathtt c`$ is a *weak envelope* at time $`t`$ with constant $`K`$ if $`\sqrt{\mathcal E_{\mathrm{AH}}(t)}\le K\mathtt c(\underline s)`$.

*Lean proof.* [`Defs.lean`](Defs.lean).

- (a) `IsPathEnvelope`, in [`../Tension/Defs.lean`](../Tension/Defs.lean). The square root of the profile is `pathProfile`, in [`../Tension/Defs.lean`](../Tension/Defs.lean).
- (b) `IsWeakEnvelope`. ∎

If $`\mathtt c`$ is an envelope at time $`0`$, then $`2\mathtt c`$ is a weak envelope at later times with the same constant $`K`$, but the upper bounds in (a) are lost. For the iteration in Corollary 9.2 the constant must not grow, and the next lemma is what makes this possible.

> <a id="st-9-0bp"></a>**Lemma 9.0(b)′.** For every $`K`$ there is a $`K'`$ such that below every weak envelope $`\mathtt c`$ with constant $`K`$ there is an $`\mathfrak E`$-frequency envelope $`\mathtt c'\le\mathtt c`$ with constant $`K'`$.

*Lean proof.* [`Envelope.lean`](Envelope.lean). `IsWeakEnvelope.exists_isPathEnvelope`. One takes the minimum of $`\mathtt c`$ and the envelope constructed in Section 3, whose constant is absolute. ∎

> <a id="st-9-0cp"></a>**Lemma 9.0(c)′ (Regularity in time).** For $`s\in[0,\underline s]`$ and every nonempty word $`J`$, $`\mathbf D_J\phi(s)\in C^\infty_tH^\infty_x([0,T]\times\mathbb R^2)`$, in any gauge.

*Lean proof.* [`Fields.lean`](Fields.lean). `IsSmoothDP.hinfPath_covPath`. The paper uses this implicitly when it applies Proposition 8.1 to $`u=\mathbf D_J\phi(s)`$. The proof has two steps.

- (a) At $`s=0`$ the statement is part of Section 5.
- (b) The difference $`\phi(s)-\overline{\vphantom{A}\phi}`$ solves a linear heat equation with bounded smooth coefficients, a right-hand side in $`C^\infty_{t,s}H^\infty_x`$ and zero initial data, so it is in $`C^\infty_{t,s}H^\infty_x`$. This is in [`Fields/Difference.lean`](Fields/Difference.lean). ∎

**Conservation laws.** $`\mathcal E_{\mathrm{AH}}(t)`$ and $`\overline{\boxed{\scriptstyle\mathrm{G}}}(t)`$ do not depend on $`t`$. These are `IsSmoothDP.higgsEnergy_eq` and `IsSmoothDP.G_ae_eq`, in [`Envelope.lean`](Envelope.lean); they come from Appendix A. The equation is also invariant under translations in time, `IsSmoothDP.shift`, in [`Shift.lean`](Shift.lean).

<a id="sec-perturbative"></a>

## 3. The perturbative terms

> <a id="st-9-3"></a>**Proposition 9.3 (Estimating the perturbative terms).** Let $`n\in\mathbb N_0`$, $`t\in(0,T)`$ and $`s\in(0,\underline s]`$, and let $`\mathtt c`$ be an $`\mathfrak E`$-frequency envelope for $`(A(t),\phi(t))`$ with constant $`K`$. Then
>
> ```math
> \bigl\| s^{-\frac12}(s^{\frac12}\mathbf D)^{(n)}\bigl(\mathrm{R.H.S.(5.1)}\bigr)(t) \bigr\|_{L^2_x} \lesssim \mathcal C^\sharp(t,s)\cdot\mathtt c(s)\,.
> ```
>
> The constant depends only on $`\lambda`$, $`K`$ and $`n`$.

*Lean proof.* [`Nonlinear.lean`](Nonlinear.lean). `nonlinear_bound`. The right-hand side of (5.1) is written as $`s\,\mathsf P\mathbf D_a\mathbf D_b\phi(s)`$. That this is the operator in (5.1) applied to $`s\mathbf D_a\mathbf D_b\phi`$ is `hessian_paraOp`, in [`Fields.lean`](Fields.lean). The same bound holds for $`\mathsf P\mathbf D_J\phi(s)`$ with any word $`J`$ of length at least $`2`$; this is `word_source_bound`. The proof has two steps.

- (a) The equation $`\mathsf P\phi=\boxed{\scriptstyle\mathrm{SCH}}-\frac\lambda2(1-|\phi|^2)\phi`$ is commuted with the covariant derivatives by the identity (8.4).
- (b) The resulting terms are estimated as in the paper. In place of the explicit form of (5.1), the products $`\partial_KF_{tj}\mathbf D_L\phi`$, $`\partial_KF_{12}\mathbf D_L\phi`$ and $`\mathbf D_K\phi\,\mathbf D_L\phi\,\mathbf D_M\phi`$ are treated in general. ∎

<a id="sec-short"></a>

## 4. Estimates on short time intervals

> <a id="st-9-1"></a>**Theorem 9.1 (Covariant estimates for smooth solutions).** For every $`K`$ there is an $`\varepsilon_0\gt 0`$, depending only on $`\lambda`$ and $`K`$, with the following property. Let $`0\lt \varepsilon_*\le\varepsilon_0`$, $`M\in\mathbb R`$ and $`\underline s\gt 0`$. There is a $`T_*\gt 0`$, depending only on $`\lambda,K,\varepsilon_*,M,\underline s`$, such that if $`T\le T_*`$, $`\|\overline{\boxed{\scriptstyle\mathrm{G}}}(0)\|_{L^\infty_x}\le M`$ and $`\mathtt c`$ is an $`\mathfrak E`$-frequency envelope for $`(A,\phi)_{|t=0}`$ with constant $`K`$, then
>
> ```math
> \begin{gather*}
> \int_0^T\mathcal C^\sharp(t,s)\,dt \le \varepsilon_* \qquad(0\le s\le\underline s)\,, \tag{9.1}\\
> \sup_{t\in[0,T]}\sqrt{\mathtt e^1[A,\phi](t,s)} \le 2\mathtt c(s) \qquad(0\lt s\le\underline s)\,, \tag{9.2}
> \end{gather*}
> ```
>
> and for every $`n\in\mathbb N_0`$, every admissible $`(p,q)`$ and $`0\lt s\le\underline s`$
>
> ```math
> \bigl\| s^{\frac1{2p}-\frac12}(s^{\frac12}\mathbf D)^{(\le n)}(s\mathbf D^{(2)})\phi(s) \bigr\|_{L^p_tL^q_x([0,T])} \lesssim \mathtt c(s)\,. \tag{9.3}
> ```
>
> The constant in (9.3) depends only on $`\lambda,K,\underline s,n,p,q`$.

*Lean proof.* [`Main.lean`](Main.lean). `covariant_estimates`. It combines the next three statements. ∎

> <a id="st-9-1ap"></a>**Proposition 9.1(a)′ (Energy estimate).** For every $`K`$ there is an $`\varepsilon_0\gt 0`$, depending only on $`\lambda`$ and $`K`$, such that if $`\int_0^T\mathcal C^\sharp(t,s)\,dt\le\varepsilon_0`$ for all $`s\in(0,\underline s]`$ and $`\mathtt c`$ is a weak envelope at $`t=0`$ with constant $`K`$, then $`2\mathtt c`$ is a weak envelope at every $`t\in[0,T]`$ with constant $`K`$.

*Lean proof.* [`Propagation.lean`](Propagation.lean). `envelope_propagates`. There is no bootstrap in $`t`$ here.

- (a) Suppose that $`\sqrt{\mathtt e^1(t,s)}\le\Lambda\,\mathtt c(s)`$ for all $`t`$ and $`s`$, with some $`\Lambda\ge1`$. By Lemma 9.0(b)′, Proposition 9.3 and (8.1), $`\sqrt{\mathtt e^1(t,s)}\le\bigl(1+C\varepsilon_0^{\frac12}\Lambda\bigr)\mathtt c(s)`$ with $`C`$ independent of $`\Lambda`$, and this is at most $`(1+\frac12\Lambda)\mathtt c(s)`$ for small $`\varepsilon_0`$. Iterating this gives $`\sqrt{\mathtt e^1(t,s)}\le2\mathtt c(s)`$.
- (b) Some finite $`\Lambda`$ exists, because $`\sqrt{\mathtt e^1(t,s)}\lesssim s^{\frac12}`$ for a smooth solution, uniformly in $`t`$. Since $`\mathtt c`$ may vanish, the argument is applied to $`\mathtt c(s)+\delta(s/\underline s)^{\frac1{1000}}`$, and then $`\delta\to0`$. ∎

> <a id="st-9-1bp"></a>**Proposition 9.1(b)′ (Strichartz estimate).** Let $`T\le1`$ and $`\int_0^T\mathcal C^\sharp(t,s)\,dt\le1`$ for all $`s\in(0,\underline s]`$, and let $`2\mathtt c`$ be a weak envelope with constant $`K`$ at every $`t\in[0,T]`$. Then (9.3) holds with a constant depending only on $`\lambda,K,\underline s,n,p,q`$.

*Lean proof.* [`Strichartz.lean`](Strichartz.lean). `strichartz_of_envelope`. As in the paper, the solution is transformed to caloric-temporal gauge with initial data in Coulomb gauge ([`Strichartz/Gauge.lean`](Strichartz/Gauge.lean)), and (8.2) is applied to $`u=\mathbf D_J\phi(s)`$ with $`|J|\ge2`$. ∎

> <a id="st-9-1cp"></a>**Proposition 9.1(c)′ (Control parameter bound).** For all $`\varepsilon,\underline s\gt 0`$ and $`M\in\mathbb R`$ there is a $`T_*\gt 0`$, depending only on $`\lambda,\varepsilon,\underline s,M`$, such that if $`T\le T_*`$ and $`\|\overline{\boxed{\scriptstyle\mathrm{G}}}(0)\|_{L^\infty_x}\le M`$, then $`\int_0^T\mathcal C^\sharp(t,s)\,dt\le\varepsilon`$ for all $`s\in[0,\underline s]`$.

*Lean proof.* [`ControlBound.lean`](ControlBound.lean). `control_bound`.

- (a) By the maximum principle $`\mathcal C^\sharp(t,s)\le\mathcal C^\sharp(t,0)`$, so it is enough to take $`s=0`$ (`IsSmoothDP.cSharp_le_zero`, in [`Envelope.lean`](Envelope.lean)).
- (b) If (9.3) holds for $`p=q=4`$, then $`\int_0^T\mathcal C^\sharp(t,0)\,dt\le T(M+\underline s^{-1})+CT^{\frac12}`$. This is `control_of_strichartz`, in [`Control.lean`](Control.lean). The proof is that of the paper: the fundamental theorem of calculus in $`s`$, the inequality $`\|v\|_{L^\infty_x}\lesssim\|v\|_{L^4_x}^{1/2}\|\mathbf D v\|_{L^4_x}^{1/2}`$ and Hölder's inequality in $`t`$.
- (c) The function $`r\mapsto\int_0^r\mathcal C^\sharp(t,0)\,dt`$ is continuous, and by the previous two propositions and (b) it cannot reach $`\varepsilon`$ on $`[0,T_*]`$. The envelope is the one constructed in Section 3, so $`T_*`$ does not depend on the envelope in Theorem 9.1. ∎

<a id="sec-global"></a>

## 5. Global bounds

> <a id="st-9-2"></a>**Corollary 9.2 (Global covariant bounds).** Let $`K\ge0`$, $`M\in\mathbb R`$ and $`\underline s\gt 0`$. There is a $`\kappa\gt 0`$, depending only on $`\lambda,K,M,\underline s`$, such that for all $`T\gt 0`$, all smooth solutions on $`[0,T]\times\mathbb R^2\times[0,\underline s]`$ with $`\|\overline{\boxed{\scriptstyle\mathrm{G}}}(0)\|_{L^\infty_x}\le M`$ and all $`\mathfrak E`$-frequency envelopes $`\mathtt c`$ for $`(A,\phi)_{|t=0}`$ with constant $`K`$, for $`t\in[0,T]`$,
>
> ```math
> \begin{gather*}
> \int_0^t\mathcal C^\sharp(r,s)\,dr \le \kappa(1+t) \qquad(0\le s\le\underline s)\,, \tag{9.4}\\
> \bigl\| s^{-\frac12}(s^{\frac12}\mathbf D)^{(\le n)}(s\mathbf D^{(2)})\phi(t,s) \bigr\|_{L^2_x} \lesssim \mathtt c(s)\exp(\kappa t) \qquad(0\lt s\le\underline s)\,, \tag{9.5}\\
> \bigl\| s^{\frac1{2p}-\frac12}(s^{\frac12}\mathbf D)^{(\le n)}(s\mathbf D^{(2)})\phi(s) \bigr\|_{L^p_tL^q_x([0,T])} \lesssim \mathtt c(s)\exp(\kappa T) \qquad(0\lt s\le\underline s)\,, \tag{9.6}
> \end{gather*}
> ```
>
> for every $`n\in\mathbb N_0`$ and every admissible $`(p,q)`$. The implicit constants depend only on $`\lambda,K,\underline s,n,p,q`$, and not on $`T`$ and $`M`$.

*Lean proof.* [`Global.lean`](Global.lean). `global_covariant_bounds`. The interval $`[0,T]`$ is divided into intervals of length at most $`T_*`$. On the $`j`$-th interval, $`2^j\mathtt c`$ is a weak envelope with constant $`K`$, by Proposition 9.1(a)′ and the conservation of $`\mathcal E_{\mathrm{AH}}`$. ∎

The bound $`\kappa(1+T)`$ in (9.4) cannot be replaced by $`\kappa T`$: $`\mathcal C^\sharp(t,0)`$ contains $`\|\overline{\vphantom{A}\phi}(t)\|_{L^\infty_x}^2`$, which does not tend to $`0`$ as $`T\to 0`$.

<a id="sec-regularity"></a>

## 6. Global regularity

The paper defers the proof of Proposition 4.3 to Section 9, but does not return to it there. Its control parameter is

```math
\mathcal C[A,\phi] = 1 + \|\boxed{\scriptstyle\mathrm{G}}\|_{L^\infty_x} + \|\mathbf D\phi\|_{L^2_x}^2 + \|\phi\|_{L^\infty_x}^2\,.
```

> <a id="st-4-3"></a>**Proposition 4.3 (Control parameter bound).** There is a function $`T_*(M,\mathsf E)\gt 0`$, depending only on $`\lambda`$, such that for every smooth solution $`(A,\phi)`$ of (CSS) on $`[0,T]\times\mathbb R^2`$, in any gauge, with $`\|\boxed{\scriptstyle\mathrm{G}}^{\mathrm{in}}\|_{L^\infty\cap H^1}\le M`$ and $`\mathcal E_{\mathrm{AH}}[A^{\mathrm{in}},\phi^{\mathrm{in}}]\le\mathsf E`$, and for every interval $`J\subseteq[0,T]`$ with $`|J|\le T_*(M,\mathsf E)`$,
>
> ```math
> \int_J\mathcal C[A(t),\phi(t)]\,dt \le 2\,.
> ```

*Lean proof.* [`ControlParameter.lean`](ControlParameter.lean). `control_parameter_bound`.

- (a) Choose $`\underline s=\underline s(M,\mathsf E)`$ so small that every configuration with these bounds has a caloric extension on $`[0,\underline s]`$ and $`1+2\mathsf E\le2\underline s^{-1}`$. Then $`\mathcal C[A(t),\phi(t)]\le2\,\mathcal C^\sharp(t,0)`$.
- (b) Translate the solution so that $`J`$ starts at $`t=0`$. The bounds for the data are kept, since $`\mathcal E_{\mathrm{AH}}`$ and $`\boxed{\scriptstyle\mathrm{G}}`$ are conserved.
- (c) By Section 5, the translated solution extends to a smooth solution of (dP-CSS) on $`[0,\underline s]`$ (`exists_smooth_dP`, in [`../Paradifferential/Existence.lean`](../Paradifferential/Existence.lean)). Apply Proposition 9.1(c)′ with $`\varepsilon=1`$. ∎

> <a id="st-4-4"></a>**Theorem 4.4 (Global regularity of smooth solutions).** Let $`\lambda\gt 0`$ and let $`(A^{\mathrm{in}},\phi^{\mathrm{in}})\in\mathfrak E^\infty`$ be a smooth configuration in Coulomb gauge. There is a configuration $`(A,\phi)`$ on $`[0,\infty)\times\mathbb R^2`$ in DeTurck gauge that is a smooth solution on $`[0,T]\times\mathbb R^2`$ for every $`T\gt 0`$, with the given initial data almost everywhere. If $`N\ge1`$, $`\|\boxed{\scriptstyle\mathrm{G}}^{\mathrm{in}}\|_{L^\infty\cap H^1}\le M`$ and $`\mathcal E_{\mathrm{AH}}[A^{\mathrm{in}},\phi^{\mathrm{in}}]\le\mathsf E`$, then for all $`t\ge0`$
>
> ```math
> \mathcal E^N[A(t),\phi(t)] \le K_N\,\mathcal E^N[A^{\mathrm{in}},\phi^{\mathrm{in}}]\,e^{\kappa_N(M,\mathsf E)\,t}\,. \tag{4.6}
> ```
>
> The constants $`K_N`$ and $`\kappa_N(M,\mathsf E)`$ depend only on $`\lambda`$ and the arguments shown.

*Lean proof.* [`ControlParameter.lean`](ControlParameter.lean). `global_regularity_smooth`. In [`../Continuation/Global.lean`](../Continuation/Global.lean) the theorem `global_regularity` has Proposition 4.3 as a hypothesis, which is now proved. ∎

<a id="sec-differences"></a>

## 7. Differences from the paper

- (a) The implicit constant $`K`$ of an $`\mathfrak E`$-frequency envelope is explicit, since $`\varepsilon_*`$, $`T_*`$ and $`\kappa`$ depend on it. All constants also depend on $`\lambda`$.
- (b) The estimates hold with any number $`n`$ of derivatives, in place of $`99`$ and $`2026`$.
- (c) In Theorem 9.1 the bootstrap argument is only used for the control parameter. The energy estimate is proved without it, and so Proposition 3.19 on the stability of envelopes is not needed to start the argument.
- (d) Proposition 9.3 is stated for $`0\lt t\lt T`$, where the equation holds.
- (e) Corollary 9.2 is stated for solutions on $`[0,T]`$ with constants independent of $`T`$. This contains the case of solutions on $`[0,\infty)`$.
- (f) The estimates are for $`s\gt 0`$, except those for the control parameter, which include $`s=0`$.
- (g) The remark after Theorem 9.1 is not formalised.
