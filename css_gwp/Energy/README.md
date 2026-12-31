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

**Notation.** In the paper, $`\mathrm{G}`$ and $`\mathrm{SCH}`$ are written in boxes. GitHub does not display the boxes, so they are left out here.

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

Throughout, $`\lambda\gt 0`$, $`T,\underline s\gt 0`$, and $`(A,\phi)`$ is a smooth solution of (dP-CSS) on $`[0,T]\times ℝ^2\times[0,\underline s]`$ in the sense of Definition 5.1 (`IsSmoothDP`, in [`../Paradifferential/Defs.lean`](../Paradifferential/Defs.lean)). Since $`𝔈(\underline s)`$ is defined with $`\varepsilon=\frac12`$, as in the guide to Section 3, there are such solutions only for $`\underline s\lt \frac12`$. A bar denotes the value at $`s=0`$ and an underline the value at $`s=\underline s`$. As in Section 8, $`𝒞^\sharp(t,s) = \|\overline{\mathrm{G}}(t)\|_{L^\infty_x} + \|\phi(t,s)\|_{L^\infty_x}^2 + \underline s^{-1}`$ and $`𝖯 = i𝐃_t+𝐃^j𝐃_j`$ at heat-time $`s`$. The profile of the solution is

```math
𝚎^1[A,\phi](t,s) = \bigl\| s^{-\frac12}(s\nabla^{(2)})e^{s\Delta}\overline{\mathrm{G}}(t) \bigr\|_{L^2_x}^2 + \bigl\| s^{-\frac12}(s𝐃^{(2)})\phi(t,s) \bigr\|_{L^2_x}^2\,.
```

> <a id="st-9-0ap"></a>**Definition 9.0(a)′ (Envelopes).** Let $`𝚌:(0,\underline s]\to[0,\infty)`$ be slowly varying, as in Section 3, with $`\sqrt{𝚎^1[A,\phi](t,s)}\le 𝚌(s)`$, and let $`K\ge0`$.
>
> - (a) $`𝚌`$ is an $`𝔈`$-*frequency envelope* at time $`t`$ with constant $`K`$ if $`\sqrt{ℰ_{\mathrm{AH}}(t)}\le K𝚌(\underline s)`$, $`𝚌(\underline s)\le K\sqrt{ℱ(t)}`$ and $`\int_0^{\underline s}𝚌(s)^2\,\frac{ds}s\le Kℱ(t)`$, where $`ℱ(t)=ℰ_{\mathrm{AH}}(t)+\|\nabla\overline{\mathrm{G}}(t)\|_{L^2_x}^2`$, as in Section 3.
> - (b) $`𝚌`$ is a *weak envelope* at time $`t`$ with constant $`K`$ if $`\sqrt{ℰ_{\mathrm{AH}}(t)}\le K𝚌(\underline s)`$.

*Lean proof.* [`Defs.lean`](Defs.lean).

- (a) `IsPathEnvelope`, in [`../Tension/Defs.lean`](../Tension/Defs.lean). The square root of the profile is `pathProfile`, in [`../Tension/Defs.lean`](../Tension/Defs.lean).
- (b) `IsWeakEnvelope`. ∎

If $`𝚌`$ is an envelope at time $`0`$, then $`2𝚌`$ is a weak envelope at later times with the same constant $`K`$, but the upper bounds in (a) are lost. For the iteration in Corollary 9.2 the constant must not grow, and the next lemma is what makes this possible.

> <a id="st-9-0bp"></a>**Lemma 9.0(b)′.** For every $`K`$ there is a $`K'`$ such that below every weak envelope $`𝚌`$ with constant $`K`$ there is an $`𝔈`$-frequency envelope $`𝚌'\le 𝚌`$ with constant $`K'`$.

*Lean proof.* [`Envelope.lean`](Envelope.lean). `IsWeakEnvelope.exists_isPathEnvelope`. One takes the minimum of $`𝚌`$ and the envelope constructed in Section 3, whose constant is absolute. ∎

> <a id="st-9-0cp"></a>**Lemma 9.0(c)′ (Regularity in time).** For $`s\in[0,\underline s]`$ and every nonempty word $`J`$, $`𝐃_J\phi(s)\in C^\infty_tH^\infty_x([0,T]\times ℝ^2)`$, in any gauge.

*Lean proof.* [`Fields.lean`](Fields.lean). `IsSmoothDP.hinfPath_covPath`. The paper uses this implicitly when it applies Proposition 8.1 to $`u=𝐃_J\phi(s)`$. The proof has two steps.

- (a) At $`s=0`$ the statement is part of Section 5.
- (b) The difference $`\phi(s)-\overline{\phi}`$ solves a linear heat equation with bounded smooth coefficients, a right-hand side in $`C^\infty_{t,s}H^\infty_x`$ and zero initial data, so it is in $`C^\infty_{t,s}H^\infty_x`$. This is in [`Fields/Difference.lean`](Fields/Difference.lean). ∎

**Conservation laws.** $`ℰ_{\mathrm{AH}}(t)`$ and $`\overline{\mathrm{G}}(t)`$ do not depend on $`t`$. These are `IsSmoothDP.higgsEnergy_eq` and `IsSmoothDP.G_ae_eq`, in [`Envelope.lean`](Envelope.lean); they come from Appendix A. The equation is also invariant under translations in time, `IsSmoothDP.shift`, in [`Shift.lean`](Shift.lean).

<a id="sec-perturbative"></a>

## 3. The perturbative terms

> <a id="st-9-3"></a>**Proposition 9.3 (Estimating the perturbative terms).** Let $`n\in ℕ_0`$, $`t\in(0,T)`$ and $`s\in(0,\underline s]`$, and let $`𝚌`$ be an $`𝔈`$-frequency envelope for $`(A(t),\phi(t))`$ with constant $`K`$. Then
>
> ```math
> \bigl\| s^{-\frac12}(s^{\frac12}𝐃)^{(n)}\bigl(\mathrm{R.H.S.(5.1)}\bigr)(t) \bigr\|_{L^2_x} \lesssim 𝒞^\sharp(t,s)\cdot 𝚌(s)\,.
> ```
>
> The constant depends only on $`\lambda`$, $`K`$ and $`n`$.

*Lean proof.* [`Nonlinear.lean`](Nonlinear.lean). `nonlinear_bound`. The right-hand side of (5.1) is written as $`s\,𝖯𝐃_a𝐃_b\phi(s)`$. That this is the operator in (5.1) applied to $`s𝐃_a𝐃_b\phi`$ is `hessian_paraOp`, in [`Fields.lean`](Fields.lean). The same bound holds for $`𝖯𝐃_J\phi(s)`$ with any word $`J`$ of length at least $`2`$; this is `word_source_bound`. The proof has two steps.

- (a) The equation $`𝖯\phi=\mathrm{SCH}-\frac\lambda2(1-|\phi|^2)\phi`$ is commuted with the covariant derivatives by the identity (8.4).
- (b) The resulting terms are estimated as in the paper. In place of the explicit form of (5.1), the products $`\partial_KF_{tj}𝐃_L\phi`$, $`\partial_KF_{12}𝐃_L\phi`$ and $`𝐃_K\phi\,𝐃_L\phi\,𝐃_M\phi`$ are treated in general. ∎

<a id="sec-short"></a>

## 4. Estimates on short time intervals

> <a id="st-9-1"></a>**Theorem 9.1 (Covariant estimates for smooth solutions).** For every $`K`$ there is an $`\varepsilon_0\gt 0`$, depending only on $`\lambda`$ and $`K`$, with the following property. Let $`0\lt \varepsilon_*\le\varepsilon_0`$, $`M\in ℝ`$ and $`\underline s\gt 0`$. There is a $`T_*\gt 0`$, depending only on $`\lambda,K,\varepsilon_*,M,\underline s`$, such that if $`T\le T_*`$, $`\|\overline{\mathrm{G}}(0)\|_{L^\infty_x}\le M`$ and $`𝚌`$ is an $`𝔈`$-frequency envelope for $`(A,\phi)_{|t=0}`$ with constant $`K`$, then
>
> ```math
> \begin{gather*}
> \int_0^T𝒞^\sharp(t,s)\,dt \le \varepsilon_* \qquad(0\le s\le\underline s)\,,\qquad \text{(9.1)}
> \\ \sup_{t\in[0,T]}\sqrt{𝚎^1[A,\phi](t,s)} \le 2𝚌(s) \qquad(0\lt s\le\underline s)\,,\qquad \text{(9.2)}
> \end{gather*}
> ```
>
> and for every $`n\in ℕ_0`$, every admissible $`(p,q)`$ and $`0\lt s\le\underline s`$
>
> ```math
> \bigl\| s^{\frac1{2p}-\frac12}(s^{\frac12}𝐃)^{(\le n)}(s𝐃^{(2)})\phi(s) \bigr\|_{L^p_tL^q_x([0,T])} \lesssim 𝚌(s)\,. \qquad \text{(9.3)}
> ```
>
> The constant in (9.3) depends only on $`\lambda,K,\underline s,n,p,q`$.

*Lean proof.* [`Main.lean`](Main.lean). `covariant_estimates`. It combines the next three statements. ∎

> <a id="st-9-1ap"></a>**Proposition 9.1(a)′ (Energy estimate).** For every $`K`$ there is an $`\varepsilon_0\gt 0`$, depending only on $`\lambda`$ and $`K`$, such that if $`\int_0^T𝒞^\sharp(t,s)\,dt\le\varepsilon_0`$ for all $`s\in(0,\underline s]`$ and $`𝚌`$ is a weak envelope at $`t=0`$ with constant $`K`$, then $`2𝚌`$ is a weak envelope at every $`t\in[0,T]`$ with constant $`K`$.

*Lean proof.* [`Propagation.lean`](Propagation.lean). `envelope_propagates`. There is no bootstrap in $`t`$ here.

- (a) Suppose that $`\sqrt{𝚎^1(t,s)}\le\Lambda\,𝚌(s)`$ for all $`t`$ and $`s`$, with some $`\Lambda\ge1`$. By Lemma 9.0(b)′, Proposition 9.3 and (8.1), $`\sqrt{𝚎^1(t,s)}\le\bigl(1+C\varepsilon_0^{\frac12}\Lambda\bigr)𝚌(s)`$ with $`C`$ independent of $`\Lambda`$, and this is at most $`(1+\frac12\Lambda)𝚌(s)`$ for small $`\varepsilon_0`$. Iterating this gives $`\sqrt{𝚎^1(t,s)}\le2𝚌(s)`$.
- (b) Some finite $`\Lambda`$ exists, because $`\sqrt{𝚎^1(t,s)}\lesssim s^{\frac12}`$ for a smooth solution, uniformly in $`t`$. Since $`𝚌`$ may vanish, the argument is applied to $`𝚌(s)+\delta(s/\underline s)^{\frac1{1000}}`$, and then $`\delta\to0`$. ∎

> <a id="st-9-1bp"></a>**Proposition 9.1(b)′ (Strichartz estimate).** Let $`T\le1`$ and $`\int_0^T𝒞^\sharp(t,s)\,dt\le1`$ for all $`s\in(0,\underline s]`$, and let $`2𝚌`$ be a weak envelope with constant $`K`$ at every $`t\in[0,T]`$. Then (9.3) holds with a constant depending only on $`\lambda,K,\underline s,n,p,q`$.

*Lean proof.* [`Strichartz.lean`](Strichartz.lean). `strichartz_of_envelope`. As in the paper, the solution is transformed to caloric-temporal gauge with initial data in Coulomb gauge ([`Strichartz/Gauge.lean`](Strichartz/Gauge.lean)), and (8.2) is applied to $`u=𝐃_J\phi(s)`$ with $`|J|\ge2`$. ∎

> <a id="st-9-1cp"></a>**Proposition 9.1(c)′ (Control parameter bound).** For all $`\varepsilon,\underline s\gt 0`$ and $`M\in ℝ`$ there is a $`T_*\gt 0`$, depending only on $`\lambda,\varepsilon,\underline s,M`$, such that if $`T\le T_*`$ and $`\|\overline{\mathrm{G}}(0)\|_{L^\infty_x}\le M`$, then $`\int_0^T𝒞^\sharp(t,s)\,dt\le\varepsilon`$ for all $`s\in[0,\underline s]`$.

*Lean proof.* [`ControlBound.lean`](ControlBound.lean). `control_bound`.

- (a) By the maximum principle $`𝒞^\sharp(t,s)\le 𝒞^\sharp(t,0)`$, so it is enough to take $`s=0`$ (`IsSmoothDP.cSharp_le_zero`, in [`Envelope.lean`](Envelope.lean)).
- (b) If (9.3) holds for $`p=q=4`$, then $`\int_0^T𝒞^\sharp(t,0)\,dt\le T(M+\underline s^{-1})+CT^{\frac12}`$. This is `control_of_strichartz`, in [`Control.lean`](Control.lean). The proof is that of the paper: the fundamental theorem of calculus in $`s`$, the inequality $`\|v\|_{L^\infty_x}\lesssim\|v\|_{L^4_x}^{1/2}\|𝐃 v\|_{L^4_x}^{1/2}`$ and Hölder's inequality in $`t`$.
- (c) The function $`r\mapsto\int_0^r𝒞^\sharp(t,0)\,dt`$ is continuous, and by the previous two propositions and (b) it cannot reach $`\varepsilon`$ on $`[0,T_*]`$. The envelope is the one constructed in Section 3, so $`T_*`$ does not depend on the envelope in Theorem 9.1. ∎

<a id="sec-global"></a>

## 5. Global bounds

> <a id="st-9-2"></a>**Corollary 9.2 (Global covariant bounds).** Let $`K\ge0`$, $`M\in ℝ`$ and $`\underline s\gt 0`$. There is a $`\kappa\gt 0`$, depending only on $`\lambda,K,M,\underline s`$, such that for all $`T\gt 0`$, all smooth solutions on $`[0,T]\times ℝ^2\times[0,\underline s]`$ with $`\|\overline{\mathrm{G}}(0)\|_{L^\infty_x}\le M`$ and all $`𝔈`$-frequency envelopes $`𝚌`$ for $`(A,\phi)_{|t=0}`$ with constant $`K`$, for $`t\in[0,T]`$,
>
> ```math
> \begin{gather*}
> \int_0^t𝒞^\sharp(r,s)\,dr \le \kappa(1+t) \qquad(0\le s\le\underline s)\,,\qquad \text{(9.4)}
> \\ \bigl\| s^{-\frac12}(s^{\frac12}𝐃)^{(\le n)}(s𝐃^{(2)})\phi(t,s) \bigr\|_{L^2_x} \lesssim 𝚌(s)\exp(\kappa t) \qquad(0\lt s\le\underline s)\,,\qquad \text{(9.5)}
> \\ \bigl\| s^{\frac1{2p}-\frac12}(s^{\frac12}𝐃)^{(\le n)}(s𝐃^{(2)})\phi(s) \bigr\|_{L^p_tL^q_x([0,T])} \lesssim 𝚌(s)\exp(\kappa T) \qquad(0\lt s\le\underline s)\,,\qquad \text{(9.6)}
> \end{gather*}
> ```
>
> for every $`n\in ℕ_0`$ and every admissible $`(p,q)`$. The implicit constants depend only on $`\lambda,K,\underline s,n,p,q`$, and not on $`T`$ and $`M`$.

*Lean proof.* [`Global.lean`](Global.lean). `global_covariant_bounds`. The interval $`[0,T]`$ is divided into intervals of length at most $`T_*`$. On the $`j`$-th interval, $`2^j𝚌`$ is a weak envelope with constant $`K`$, by Proposition 9.1(a)′ and the conservation of $`ℰ_{\mathrm{AH}}`$. ∎

The bound $`\kappa(1+T)`$ in (9.4) cannot be replaced by $`\kappa T`$: $`𝒞^\sharp(t,0)`$ contains $`\|\overline{\phi}(t)\|_{L^\infty_x}^2`$, which does not tend to $`0`$ as $`T\to 0`$.

<a id="sec-regularity"></a>

## 6. Global regularity

The paper defers the proof of Proposition 4.3 to Section 9, but does not return to it there. Its control parameter is

```math
𝒞[A,\phi] = 1 + \|\mathrm{G}\|_{L^\infty_x} + \|𝐃\phi\|_{L^2_x}^2 + \|\phi\|_{L^\infty_x}^2\,.
```

> <a id="st-4-3"></a>**Proposition 4.3 (Control parameter bound).** There is a function $`T_*(M,𝖤)\gt 0`$, depending only on $`\lambda`$, such that for every smooth solution $`(A,\phi)`$ of (CSS) on $`[0,T]\times ℝ^2`$, in any gauge, with $`\|\mathrm{G}^{\mathrm{in}}\|_{L^\infty\cap H^1}\le M`$ and $`ℰ_{\mathrm{AH}}[A^{\mathrm{in}},\phi^{\mathrm{in}}]\le 𝖤`$, and for every interval $`J\subseteq[0,T]`$ with $`|J|\le T_*(M,𝖤)`$,
>
> ```math
> \int_J𝒞[A(t),\phi(t)]\,dt \le 2\,.
> ```

*Lean proof.* [`ControlParameter.lean`](ControlParameter.lean). `control_parameter_bound`.

- (a) Choose $`\underline s=\underline s(M,𝖤)`$ so small that every configuration with these bounds has a caloric extension on $`[0,\underline s]`$ and $`1+2𝖤\le2\underline s^{-1}`$. Then $`𝒞[A(t),\phi(t)]\le2\,𝒞^\sharp(t,0)`$.
- (b) Translate the solution so that $`J`$ starts at $`t=0`$. The bounds for the data are kept, since $`ℰ_{\mathrm{AH}}`$ and $`\mathrm{G}`$ are conserved.
- (c) By Section 5, the translated solution extends to a smooth solution of (dP-CSS) on $`[0,\underline s]`$ (`exists_smooth_dP`, in [`../Paradifferential/Existence.lean`](../Paradifferential/Existence.lean)). Apply Proposition 9.1(c)′ with $`\varepsilon=1`$. ∎

> <a id="st-4-4"></a>**Theorem 4.4 (Global regularity of smooth solutions).** Let $`\lambda\gt 0`$ and let $`(A^{\mathrm{in}},\phi^{\mathrm{in}})\in 𝔈^\infty`$ be a smooth configuration in Coulomb gauge. There is a configuration $`(A,\phi)`$ on $`[0,\infty)\times ℝ^2`$ in DeTurck gauge that is a smooth solution on $`[0,T]\times ℝ^2`$ for every $`T\gt 0`$, with the given initial data almost everywhere. If $`N\ge1`$, $`\|\mathrm{G}^{\mathrm{in}}\|_{L^\infty\cap H^1}\le M`$ and $`ℰ_{\mathrm{AH}}[A^{\mathrm{in}},\phi^{\mathrm{in}}]\le 𝖤`$, then for all $`t\ge0`$
>
> ```math
> ℰ^N[A(t),\phi(t)] \le K_N\,ℰ^N[A^{\mathrm{in}},\phi^{\mathrm{in}}]\,e^{\kappa_N(M,𝖤)\,t}\,. \qquad \text{(4.6)}
> ```
>
> The constants $`K_N`$ and $`\kappa_N(M,𝖤)`$ depend only on $`\lambda`$ and the arguments shown.

*Lean proof.* [`ControlParameter.lean`](ControlParameter.lean). `global_regularity_smooth`. In [`../Continuation/Global.lean`](../Continuation/Global.lean) the theorem `global_regularity` has Proposition 4.3 as a hypothesis, which is now proved. ∎

<a id="sec-differences"></a>

## 7. Differences from the paper

- (a) The implicit constant $`K`$ of an $`𝔈`$-frequency envelope is explicit, since $`\varepsilon_*`$, $`T_*`$ and $`\kappa`$ depend on it. All constants also depend on $`\lambda`$.
- (b) The estimates hold with any number $`n`$ of derivatives, in place of $`99`$ and $`2026`$.
- (c) In Theorem 9.1 the bootstrap argument is only used for the control parameter. The energy estimate is proved without it, and so Proposition 3.19 on the stability of envelopes is not needed to start the argument.
- (d) Proposition 9.3 is stated for $`0\lt t\lt T`$, where the equation holds.
- (e) Corollary 9.2 is stated for solutions on $`[0,T]`$ with constants independent of $`T`$. This contains the case of solutions on $`[0,\infty)`$.
- (f) The estimates are for $`s\gt 0`$, except those for the control parameter, which include $`s=0`$.
- (g) The remark after Theorem 9.1 is not formalised.
