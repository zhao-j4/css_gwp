# Appendix C in Lean: a guide to the formalisation

This folder contains a Lean 4 formalisation, with complete proofs, of Appendix C (“Existence of smooth solutions”) of *The Cauchy problem for Manton's Chern-Simons-Schrödinger equation*. The present document lists the statements that are proved, in the notation and with the numbering of the paper. In place of a proof, each statement has a link to the Lean file that proves it and the name of the corresponding theorem. The hypotheses that the paper leaves implicit are written out in full, and Section [8](#sec-changes) collects the places where a statement or a proof of the paper needs a change.

**Contents**

1. [How to use this folder](#sec-1)
2. [Conventions and definitions](#sec-conventions)
3. [The existence theorem](#sec-existence)
4. [Uniform a priori bounds](#sec-bounds)
5. [Existence of iterates and affine Sobolev bounds](#sec-affine)
6. [Convergence of the iteration scheme](#sec-contraction)
7. [Supporting results](#sec-support)
8. [Hidden assumptions and corrections](#sec-changes)

<a id="sec-1"></a>

## 1. How to use this folder

**Files.** All links are relative to the folder `css_gwp/Picard`, which contains this document. The definitions are in [`Defs.lean`](Defs.lean). The other parts of the paper have their own folders and guides: Section 2 is in [`../Magnetic/README.md`](../Magnetic/README.md), Section 3 in [`../Caloric/README.md`](../Caloric/README.md), Appendix A in [`../Conservation/README.md`](../Conservation/README.md) and Appendix B in [`../Configurations/README.md`](../Configurations/README.md).

| In the paper | Subject | Lean file |
| :-- | :-- | :-- |
| Theorem C.1 | existence of solutions | [`Existence.lean`](Existence.lean) |
| Lemma C.2 | the equations in DeTurck gauge | [`Algebra.lean`](Algebra.lean), [`FixedPoint.lean`](FixedPoint.lean) |
| Proposition C.3 | magnetic energy bound | [`EnergyBound.lean`](EnergyBound.lean) |
| Proposition C.3 | bounds for the magnetic potential | [`ConnBounds.lean`](ConnBounds.lean) |
| Lemmas C.4, C.5 | transport, higher-order equations | [`Commutator.lean`](Commutator.lean), [`Fields.lean`](Fields.lean), [`Algebra.lean`](Algebra.lean) |
| Proposition C.6, (C.21) | existence of the iterates, background | [`ExistsIterate.lean`](ExistsIterate.lean), [`Background/Bound.lean`](Background/Bound.lean) |
| Proposition C.6, Lemma C.8 | affine bounds, equivalence of norms | [`ConnBounds.lean`](ConnBounds.lean), [`ScalarBounds.lean`](ScalarBounds.lean) |
| Lemma C.7 | equation for the perturbation | [`Commutator.lean`](Commutator.lean) |
| Proposition C.9 | contraction | [`Contraction.lean`](Contraction.lean), [`CoulombContraction.lean`](CoulombContraction.lean) |
| Lemma C.10 | difference equations | [`Differences.lean`](Differences.lean), and the files of Lemma C.5 |
|  | the sequence of Picard iterates | [`Iterates.lean`](Iterates.lean) |

**Checking the proofs.** Run `lake build` in the main folder of the repository. This compiles every file of the project; the root of this part is [`css_gwp/Picard.lean`](../Picard.lean). The versions of Lean and Mathlib are fixed in `lean-toolchain` and `lakefile.toml`. All results live in the namespace `Magnetic`. No proof uses `sorry`, and the only axioms are the three standard ones of Mathlib (`propext`, `Classical.choice`, `Quot.sound`); to confirm this for a given theorem, write for example `#print axioms Magnetic.picard_existence` in a file that imports `css_gwp.Picard`.

<a id="sec-conventions"></a>

## 2. Conventions and definitions

The conventions of the guides to Appendices A and B remain in force. In particular, the first coordinate of $`\mathbb R\times\mathbb R^2`$ is the time $`t`$, all norms take values in $`[0,\infty]`$, and the indices $`1,2`$ of the paper are `0,1` in Lean. We write $`A = (A_1,A_2)`$ for the spatial part of a connection.

**DeTurck gauge.** In this gauge $`A_t = \partial^jA_j`$, so a connection is determined by its spatial part. The spatial part is a term `a` of the type `Pot`, and the connection with $`A_t = \partial^jA_j`$ is `dtConn`` a`. With

```math
(\phi\cdot\mathbf D\phi)_j = -\varepsilon_{jk}\Im(\overline{\vphantom{A}\phi}\mathbf D^k\phi) + \Re(\overline{\vphantom{A}\phi}\mathbf D_j\phi)\,, \qquad \texttt{fluxK}\,,
```

the system (CSS-DT) is `SolvesCSSDT`:

```math
\bigl(i\partial_t + \partial^\ell A_\ell + \mathbf D^j\mathbf D_j + \tfrac\lambda2(1-|\phi|^2)\bigr)\phi = 0\,, \qquad (\partial_t-\Delta)A_j = (\phi\cdot\mathbf D\phi)_j + \partial_j\boxed{\scriptstyle\mathrm{G}} + \varepsilon_{\ell j}\bigl(\Re(\overline{\vphantom{A}\phi}\mathbf D^\ell\phi) + \partial^\ell\boxed{\scriptstyle\mathrm{G}}\bigr)\,.
```

**Function spaces.** The space $`C^\infty_tH^\infty_x = C^\infty([0,T];H^\infty(\mathbb R^2))`$ (`HinfPath`) consists of the functions that are smooth on $`[0,T]\times\mathbb R^2`$ and all of whose derivatives in $`t`$ and $`x`$ are bounded in $`L^2_x`$, uniformly in $`t`$. Throughout, $`(\mathring A,\mathring{\vphantom{A}\phi}) \in \mathfrak E^\infty`$ is a smooth configuration in Coulomb gauge, taken in the smooth representative that Appendix B provides (`IsBackground`).

- (a) *Smooth data* are $`(A^{\mathrm{in}},\phi^{\mathrm{in}}) \in (\mathring A,\mathring{\vphantom{A}\phi}) + H^\infty(\mathbb R^2)`$ (`IsAffineDatum`), and a *smooth affine path* is an element of $`(\mathring A,\mathring{\vphantom{A}\phi}) + C^\infty_tH^\infty_x`$ (`IsAffinePath`).
- (b) $`(A,\phi) \in \mathfrak I^N`$ is `IsAffineData`: $`(A,\phi) \in (\mathring A,\mathring{\vphantom{A}\phi}) + H^N(\mathbb R^2)`$ and $`\boxed{\scriptstyle\mathrm{G}} \in H^N(\mathbb R^2)`$.
- (c) A solution of (CSS-DT) in $`\mathfrak S^N([0,T])`$ with initial data $`(A^{\mathrm{in}},\phi^{\mathrm{in}})`$ is `IsAffineSolution`: $`(A,\phi) \in C^2((0,T)\times\mathbb R^2)`$ satisfies the equations at every point, $`(A,\phi)(t) \to (A^{\mathrm{in}},\phi^{\mathrm{in}})`$ in $`L^2_x`$ as $`t \to 0`$, and $`(A,\phi) - (\mathring A,\mathring{\vphantom{A}\phi})`$ is bounded in $`H^N_x`$, uniformly in $`t \in (0,T)`$.

**Energies.** The covariant energy $`\mathcal E^N`$ is that of Appendix A (`covEnergy`; for data of finite regularity, $`\mathcal E^N \le \mathsf E`$ is `HasEnergyLe`), and the magnetic energy is

```math
/\mkern-12mu\mathcal E^N[A,\phi] = \bigl\| \tfrac12(1-|\phi|^2) \bigr\|_{L^2_x}^2 + \sum_{n=1}^N\bigl\| \mathbf D_A^{(n)}\phi \bigr\|_{L^2_x}^2\,, \qquad \texttt{magEnergy}\,.
```

**The iteration map.** Fix smooth data $`(A^{\mathrm{in}},\phi^{\mathrm{in}})`$, and let $`\boxed{\scriptstyle\mathrm{G}}`$ be their Gauss tension field. The iterate $`(\widehat A,\widehat\phi)`$ of $`(A,\phi)`$, with $`\widehat A = \widehat{A^{\mathrm{df}}} + \widehat{A^{\mathrm{cf}}}`$, solves on $`(0,T)\times\mathbb R^2`$ the system

```math
\begin{split}
\bigl(i\partial_t + \partial^\ell\widehat A_\ell + (\mathbf D_{\widehat A})^j(\mathbf D_{\widehat A})_j + \tfrac\lambda2(1-|\phi|^2)\bigr)\widehat\phi &= 0\,,\\
(\partial_t-\Delta)\widehat{A^{\mathrm{cf}}} &= \mathbb P^{\mathrm{cf}}(\phi\cdot\mathbf D_A\phi) + \nabla\boxed{\scriptstyle\mathrm{G}}\,,\\
\Delta\widehat{A^{\mathrm{df}}} &= \nabla^\perp\bigl(\tfrac12(1-|\phi|^2) - \boxed{\scriptstyle\mathrm{G}}\bigr)\,, \qquad \partial^j\widehat{A^{\mathrm{df}}_j} = 0\,,
\end{split} \tag{C.5}
```

with $`\widehat{A^{\mathrm{cf}}}(0) = \mathbb P^{\mathrm{cf}} A^{\mathrm{in}}`$, $`\widehat{A^{\mathrm{df}}}(0) = \mathbb P^{\mathrm{df}} A^{\mathrm{in}}`$ and $`\widehat\phi(0) = \phi^{\mathrm{in}}`$. The third equation determines $`\widehat{A^{\mathrm{df}}}`$ together with the condition $`\widehat{A^{\mathrm{df}}}(t)-\widehat{A^{\mathrm{df}}}(0) \in L^2_x`$. This is `IsIterate`. We say that $`(\widehat A,\widehat\phi)`$ *is the iterate of* $`(A,\phi)`$ on $`[0,T]`$ if moreover (`IterationStep`)

- (a) $`(A,\phi)`$ and $`(\widehat A,\widehat\phi)`$ are smooth affine paths, and $`\widehat{A^{\mathrm{cf}}} \in C^\infty_tH^\infty_x`$;

- (b) either $`\phi(0) = \phi^{\mathrm{in}}`$ and there is a potential $`\mathsf V : (0,T)\times\mathbb R^2 \to \mathbb R`$ such that

  ```math
  \bigl(i\partial_t + (\mathbf D_A)^j(\mathbf D_A)_j + \mathsf V\bigr)\phi = 0\,, \tag{C.6}
  ```

  or $`(A,\phi)`$ is the $`0`$-th iterate, that is, $`(A,\phi)(t) = (A^{\mathrm{in}},\phi^{\mathrm{in}})`$ for all $`t`$ (`IsPrev`).

**Times and constants.** “For $`T \ll_{\mathsf E} 1`$” means that there is a function $`T_0(\mathsf E) \gt 0`$, depending only on $`\lambda`$ and on the order $`N`$, such that the assertion holds for all $`T \le T_0(\mathsf E)`$. Constants may depend on $`\lambda`$ and $`N`$; every other dependence is written. The numbers $`\mathsf E`$, $`\mathsf A`$ and $`K`$ are positive.

<a id="sec-existence"></a>

## 3. The existence theorem

> <a id="st-c-1"></a>**Theorem C.1 (Existence theory in $`\mathfrak I^N`$).** For every $`\mathsf E`$ there is a time $`T = T(\mathsf E) \gt 0`$, depending only on $`\mathsf E`$ and $`\lambda`$, with the following property. Let $`(\mathring A,\mathring{\vphantom{A}\phi}) \in \mathfrak E^\infty`$ be a smooth configuration in Coulomb gauge.
>
> - (1) Let $`N \ge 6`$ and $`(A^{\mathrm{in}},\phi^{\mathrm{in}}) \in \mathfrak I^N`$ with $`\mathcal E^3[A^{\mathrm{in}},\phi^{\mathrm{in}}] \le \mathsf E`$. Then there is a solution $`(A,\phi) \in \mathfrak S^N([0,T])`$ of (CSS-DT) with initial data $`(A^{\mathrm{in}},\phi^{\mathrm{in}})`$.
> - (2) If $`(A^{\mathrm{in}},\phi^{\mathrm{in}}) \in \bigcap_N\mathfrak I^N`$, then there is a solution $`(A,\phi)`$ that belongs to $`\mathfrak S^N([0,T])`$ for every $`N`$ and is a smooth solution of (CSS) on $`[0,T]\times\mathbb R^2`$.

*Lean proof.* [`Existence.lean`](Existence.lean).

- (a) `picard_existence`. The paper has $`N = 9000`$ and a time that depends on $`\mathcal E^{9000}`$; see Section [8](#sec-changes), item [5](#it-order). ∎

> <a id="st-4-2-local-existence"></a>**Theorem 4.2, local existence.** For every $`\mathsf E`$ there is a time $`T = T(\mathsf E) \gt 0`$ such that the following holds. Let $`(A^{\mathrm{in}},\phi^{\mathrm{in}}) \in \mathfrak E^\infty`$ be a smooth configuration in Coulomb gauge with $`\mathcal E^3[A^{\mathrm{in}},\phi^{\mathrm{in}}] \le \mathsf E`$. Then there is a smooth solution $`(A,\phi)`$ of (CSS) in DeTurck gauge on $`[0,T]\times\mathbb R^2`$ with $`(A_x,\phi)(0) = (A^{\mathrm{in}},\phi^{\mathrm{in}})`$ almost everywhere.

*Lean proof.* [`Existence.lean`](Existence.lean).

- (a) `smooth_local_existence`. ∎

> <a id="st-c-2"></a>**Lemma C.2 (Equations of motion for $`A`$ in DeTurck gauge).**
>
> - (1) Let $`\Omega \subseteq \mathbb R\times\mathbb R^2`$ be open and let $`A_1,A_2,\phi \in C^2(\Omega)`$. Set $`A_t = \partial^jA_j`$. Then $`(A,\phi)`$ solves (CSS) on $`\Omega`$ if and only if it solves (CSS-DT), that is, the Schrödinger equation of (CSS) and
>
>   ```math
>   (\partial_t-\Delta)A_j = -\varepsilon_{jk}\Im(\overline{\vphantom{A}\phi}\mathbf D^k\phi) + \bigl(\Re(\overline{\vphantom{A}\phi}\mathbf D_j\phi) + \partial_j\boxed{\scriptstyle\mathrm{G}}\bigr) + \varepsilon_{\ell j}\bigl(\Re(\overline{\vphantom{A}\phi}\mathbf D^\ell\phi) + \partial^\ell\boxed{\scriptstyle\mathrm{G}}\bigr)\,. \tag{C.2}
>   ```
>
> - (2) Let $`T \gt 0`$, and let the smooth affine path $`(A,\phi)`$ solve (CSS-DT) on $`(0,T)\times\mathbb R^2`$. Then $`\mathbb P^{\mathrm{cf}} A`$ and $`\mathbb P^{\mathrm{df}} A - \mathring A`$ belong to $`C^\infty_tH^\infty_x`$, and
>
>   ```math
>   \begin{align*}
>   (\partial_t-\Delta)\mathbb P^{\mathrm{cf}} A &= \mathbb P^{\mathrm{cf}}(\phi\cdot\mathbf D\phi) + \nabla\boxed{\scriptstyle\mathrm{G}}\,, \tag{C.3}\\
>   \Delta\mathbb P^{\mathrm{df}} A &= \nabla^\perp\bigl(\tfrac12(1-|\phi|^2) - \boxed{\scriptstyle\mathrm{G}}\bigr)\,. \tag{C.4}
>   \end{align*}
>   ```

*Lean proof.* [`Algebra.lean`](Algebra.lean) and [`FixedPoint.lean`](FixedPoint.lean).

- (1) `css_deturck_iff`, in [`Algebra.lean`](Algebra.lean),
- (2) `css_deturck_parts`, in [`FixedPoint.lean`](FixedPoint.lean). ∎

> <a id="st-after-lemma-c-2"></a>**Claim after Lemma C.2 (Solutions are fixed points).** Let $`T \gt 0`$, let $`(A^{\mathrm{in}},\phi^{\mathrm{in}})`$ be smooth data and let $`(A,\phi)`$ be a smooth affine path. Then $`(A,\phi)`$ solves (CSS-DT) with $`(A,\phi)(0) = (A^{\mathrm{in}},\phi^{\mathrm{in}})`$ if and only if $`(A,\phi)`$ satisfies (C.6) for some $`\mathsf V`$ and is its own iterate.

*Lean proof.* [`FixedPoint.lean`](FixedPoint.lean).

- (a) `fixed_point_iff`. ∎

> <a id="st-on-the-picard-iterates"></a>**Claim on the Picard iterates.** For $`T \ll_{\mathsf E} 1`$ and smooth data with $`\mathcal E^3[A^{\mathrm{in}},\phi^{\mathrm{in}}] \le \mathsf E`$, the Picard iterates $`(\widehat A^{[n]},\widehat\phi^{[n]})`$ exist on $`[0,T]`$ for all $`n \ge 0`$, and
>
> 1. $`\sup_{t\in[0,T]}/\mkern-12mu\mathcal E^3[\widehat A^{[n]},\widehat\phi^{[n]}] \le 2\mathsf E`$ for all $`n`$;
> 2. for every $`N`$, $`\bigl\| (\widehat A^{[n]},\widehat\phi^{[n]}) - (\mathring A,\mathring{\vphantom{A}\phi}) \bigr\|_{L^\infty_tH^N_x}`$ is bounded uniformly in $`n`$;
> 3. $`\bigl\| (\widehat A^{[n]},\widehat\phi^{[n]}) - (\widehat A^{[m]},\widehat\phi^{[m]}) \bigr\|_{L^\infty_t(L^2\times H^1)_x} \to 0`$ as $`n,m \to \infty`$.

*Lean proof.* [`Iterates.lean`](Iterates.lean).

- (a) `picard_iterates`. The interval $`[0,T]`$ in the second assertion is the same for all $`N`$. ∎

<a id="sec-bounds"></a>

## 4. Uniform a priori bounds

> <a id="st-c-3"></a>**Proposition C.3 (Energy estimates).** Let $`N \ge 3`$, let $`(\widehat A,\widehat\phi)`$ be the iterate of $`(A,\phi)`$ on $`[0,T]`$, and suppose that $`\mathcal E^N[A^{\mathrm{in}},\phi^{\mathrm{in}}] \le \mathsf E`$ and
>
> ```math
> \sup_{t\in[0,T]}/\mkern-12mu\mathcal E^N[A(t),\phi(t)] \le 2\mathsf E\,. \tag{C.7}
> ```
>
> Then, for $`T \ll_{\mathsf E} 1`$,
>
> ```math
> \begin{align*}
> \sup_{t\in[0,T]}/\mkern-12mu\mathcal E^N[\widehat A(t),\widehat\phi(t)] &\le 2\mathsf E\,, \tag{C.8}\\
> \bigl\| \nabla\widehat A \bigr\|_{L^\infty_tH^{N-1}_x} + \bigl\| \nabla^{(2)}\widehat A \bigr\|_{L^2_tH^{N-1}_x} &\le C\bigl(1 + \bigl\| \nabla A^{\mathrm{in}} \bigr\|_{H^{N-1}_x}\bigr)\,, \tag{C.9}\\
> \bigl\| \widehat A-\mathring A \bigr\|_{L^\infty_tL^2_x} &\le C\bigl(1 + \bigl\| A^{\mathrm{in}}-\mathring A \bigr\|_{L^2_x}\bigr)\,, \tag{C.10}
> \end{align*}
> ```
>
> where $`C`$ does not depend on $`\mathsf E`$. For (C.10), $`N = 3`$ suffices.

*Lean proof.* [`EnergyBound.lean`](EnergyBound.lean) and [`ConnBounds.lean`](ConnBounds.lean).

- (C.8) `iterate_energy`, in [`EnergyBound.lean`](EnergyBound.lean),
- (C.9) `iterate_conn_top`, in [`ConnBounds/Top.lean`](ConnBounds/Top.lean),
- (C.10) `iterate_conn_bot`, in [`ConnBounds.lean`](ConnBounds.lean). ∎

> <a id="st-c-4"></a>**Lemma C.4 (Transport equations).** Let $`(\widehat A,\widehat\phi)`$ be the iterate of $`(A,\phi)`$ on $`[0,T]`$. Then
>
> ```math
> \partial_t\tfrac12(1-|\widehat\phi|^2) = \partial^j\Im\bigl(\overline{\widehat\phi}\,(\mathbf D_{\widehat A})_j\widehat\phi\bigr)\,. \tag{C.11}
> ```
>
> If $`(A,\phi)`$ satisfies (C.6), then
>
> ```math
> \partial_t\widehat{A^{\mathrm{df}}} = \mathbb P^{\mathrm{df}}(\phi\cdot\mathbf D_A\phi)\,. \tag{C.12}
> ```
>
> If $`(A,\phi)`$ is the $`0`$-th iterate, then $`\partial_t\widehat{A^{\mathrm{df}}} = 0`$.

*Lean proof.* [`Commutator.lean`](Commutator.lean) and [`Fields.lean`](Fields.lean).

- (C.11) `iterate_charge_transport`, in [`Commutator.lean`](Commutator.lean),
- (C.12) `iterate_transport`, in [`Fields.lean`](Fields.lean), and `iterate_transport_first`, in [`Fields.lean`](Fields.lean), for the $`0`$-th iterate. ∎

> <a id="st-c-5"></a>**Lemma C.5 (Higher-order equations of motion).** Let $`(\widehat A,\widehat\phi)`$ be the iterate of $`(A,\phi)`$ on $`[0,T]`$, let $`\widehat F`$ be the curvature of $`\widehat A`$ with $`\widehat A_t = \partial^j\widehat A_j`$, and let $`J`$ be a word of length $`n`$ in the indices $`1,2`$.
>
> - (1) The scalar field satisfies
>
>   ```math
>   \bigl(i\partial_t + \partial^\ell\widehat A_\ell + (\mathbf D_{\widehat A})^j(\mathbf D_{\widehat A})_j + \tfrac\lambda2(1-|\phi|^2)\bigr)\mathbf D_{\widehat A,J}\widehat\phi = \sum_\tau c_\tau\,\tau\,, \tag{C.13}
>   ```
>
>   where the sum is finite, the coefficients $`c_\tau \in \mathbb C`$ depend only on $`J`$, and each $`\tau`$ is one of the terms
>
>   ```math
>   \begin{align*}
>   \partial_K\widehat F_{12}\cdot\mathbf D_{\widehat A,L}\widehat\phi\,, &\quad |K|+|L| = n\,, & \partial_K\widehat F_{tj}\cdot\mathbf D_{\widehat A,L}\widehat\phi\,, &\quad |K|+|L| = n-1\,,\\
>   \partial_K\bigl(\tfrac\lambda2(1-|\phi|^2)\bigr)\cdot\mathbf D_{\widehat A,L}\widehat\phi\,, &\quad |K|+|L| = n\,,\ |K| \ge 1\,. &&
>   \end{align*}
>   ```
>
> - (2) The magnetic field is $`\widehat F_{12} = \frac12(1-|\phi|^2) - \boxed{\scriptstyle\mathrm{G}}`$. The electric field is $`\widehat F_{tj} = (\phi\cdot\mathbf D_A\phi)_j + \partial_j\boxed{\scriptstyle\mathrm{G}}`$ if $`(A,\phi)`$ satisfies (C.6), and $`\widehat F_{tj} = \mathbb P^{\mathrm{cf}}(\phi\cdot\mathbf D_A\phi)_j + \partial_j\boxed{\scriptstyle\mathrm{G}}`$ if $`(A,\phi)`$ is the $`0`$-th iterate. The derivatives $`\partial_K|\phi|^2`$ and $`\partial_K(\phi\cdot\mathbf D_A\phi)_j`$ are linear combinations of $`\overline{\mathbf D_{A,L}\phi}\,\mathbf D_{A,M}\phi`$ with $`|L|+|M| = |K|`$ and $`|L|+|M| = |K|+1`$ respectively.
>
> - (3) The curl-free part of the magnetic potential satisfies
>
>   ```math
>   (\partial_t-\Delta)\partial_J\widehat{A^{\mathrm{cf}}} = \mathbb P^{\mathrm{cf}}\partial_J(\phi\cdot\mathbf D_A\phi) + \partial_J\nabla\boxed{\scriptstyle\mathrm{G}}\,. \tag{C.14}
>   ```
>
> - (4) The divergence-free part of the magnetic potential satisfies
>
>   ```math
>   \partial^j\partial_J\widehat{A^{\mathrm{df}}_j} = 0\,, \qquad \partial_1\partial_J\widehat{A^{\mathrm{df}}_2} - \partial_2\partial_J\widehat{A^{\mathrm{df}}_1} = \partial_J\bigl(\tfrac12(1-|\phi|^2) - \boxed{\scriptstyle\mathrm{G}}\bigr)\,. \tag{C.15}
>   ```

*Lean proof.* [`Commutator.lean`](Commutator.lean), [`Fields.lean`](Fields.lean) and [`Algebra.lean`](Algebra.lean).

- (1) `iterate_schrodinger`, in [`Commutator.lean`](Commutator.lean), which follows from the commutator formula `schrOp_iterCovD`, in [`Commutator.lean`](Commutator.lean),
- (2) `iterate_curv`, `iterate_electric` and `iterate_electric_first`, in [`Fields.lean`](Fields.lean), for the fields, and `iterate_charge_deriv` and `iterate_flux_deriv`, in [`Algebra.lean`](Algebra.lean), for the derivatives,
- (3) `iterate_heat`, in [`Fields.lean`](Fields.lean),
- (4) `iterate_elliptic`, in [`Fields.lean`](Fields.lean). ∎

<a id="sec-affine"></a>

## 5. Existence of iterates and affine Sobolev bounds

> <a id="st-c-6"></a>**Proposition C.6 (Existence of Picard iterates).** Let $`(A^{\mathrm{in}},\phi^{\mathrm{in}})`$ be smooth data.
>
> - (1) Let $`T \gt 0`$ be arbitrary, and let $`(A,\phi)`$ be a smooth affine path that either satisfies (C.6) for some $`\mathsf V`$ and $`\phi(0) = \phi^{\mathrm{in}}`$, or is the $`0`$-th iterate. Then $`(A,\phi)`$ has an iterate $`(\widehat A,\widehat\phi)`$ on $`[0,T]`$.
>
> - (2) Let $`N \ge 3`$, let $`(\widehat A,\widehat\phi)`$ be the iterate of $`(A,\phi)`$ on $`[0,T]`$, let $`\mathcal E^N[A^{\mathrm{in}},\phi^{\mathrm{in}}] \le \mathsf E`$ and (C.7) hold, and let
>
>   ```math
>   \mathcal E^{N+2}[\mathring A,\mathring{\vphantom{A}\phi}] + \bigl\| A^{\mathrm{in}}-\mathring A \bigr\|_{H^N_x} \le \mathsf A\,.
>   ```
>
>   Then, for $`T \ll_{\mathsf E} 1`$,
>
>   ```math
>   \begin{align*}
>   \bigl\| \widehat\phi-\mathring{\vphantom{A}\phi} \bigr\|_{L^\infty_tH^N_x} &\lesssim_{\mathsf E,\mathsf A} 1 + \bigl\| \phi^{\mathrm{in}}-\mathring{\vphantom{A}\phi} \bigr\|_{H^N_x}\,, \tag{C.19}\\
>   \bigl\| \widehat A-\mathring A \bigr\|_{L^\infty_tH^N_x} + \bigl\| \widehat A-\mathring A \bigr\|_{L^2_tH^{N+1}_x} &\lesssim_{\mathsf E,\mathsf A} 1\,. \tag{C.20}
>   \end{align*}
>   ```

*Lean proof.* [`ExistsIterate.lean`](ExistsIterate.lean), [`ScalarBounds.lean`](ScalarBounds.lean) and [`ConnBounds.lean`](ConnBounds.lean).

- (1) `exists_iterate`, in [`ExistsIterate.lean`](ExistsIterate.lean),
- (2) `iterate_scalar_affine`, in [`ScalarBounds.lean`](ScalarBounds.lean), for (C.19), and `iterate_conn_affine`, in [`ConnBounds.lean`](ConnBounds.lean), for (C.20). ∎

> <a id="st-c-21"></a>**Estimate (C.21) (Bound for the background).** If $`N \ge 2`$ and $`\mathcal E^N[\mathring A,\mathring{\vphantom{A}\phi}] \le K`$, then
>
> ```math
> \bigl\| \mathring A \bigr\|_{L^4} + \bigl\| \nabla\mathring A \bigr\|_{H^N} \le C(K)\,. \tag{C.21}
> ```

*Lean proof.* [`Background/Bound.lean`](Background/Bound.lean).

- (a) `background_bound`. ∎

> <a id="st-c-7"></a>**Lemma C.7 (Equation for the perturbation).** Let $`(\widehat A,\widehat\phi)`$ be the iterate of $`(A,\phi)`$ on $`[0,T]`$, and set $`u = \widehat\phi-\mathring{\vphantom{A}\phi}`$. Then
>
> ```math
> \begin{align*}
> &\bigl(i\partial_t + \partial^\ell\widehat A_\ell + (\mathbf D_{\widehat A})^j(\mathbf D_{\widehat A})_j + \tfrac\lambda2(1-|\phi|^2)\bigr)u \tag{C.22}\\
> &\qquad = -\bigl(\partial^\ell\widehat A_\ell + (\mathbf D_{\widehat A})^j(\mathbf D_{\widehat A})_j + \tfrac\lambda2(1-|\phi|^2)\bigr)\mathring{\vphantom{A}\phi}\,,\\
> &\bigl(i\partial_t + \partial^\ell\widehat A_\ell + (\mathbf D_{\widehat A})^j(\mathbf D_{\widehat A})_j + \tfrac\lambda2(1-|\phi|^2)\bigr)\mathbf D_{\widehat A,J}u \tag{C.23}\\
> &\qquad = \sum_\tau c_\tau\,\tau(u) - \mathbf D_{\widehat A,J}\bigl(\partial^\ell\widehat A_\ell + (\mathbf D_{\widehat A})^j(\mathbf D_{\widehat A})_j + \tfrac\lambda2(1-|\phi|^2)\bigr)\mathring{\vphantom{A}\phi}
> \end{align*}
> ```
>
> for every word $`J`$, where the terms $`\tau(u)`$ are those of [Lemma C.5](#st-c-5) (1) with $`u`$ in place of $`\widehat\phi`$, and the coefficients depend only on $`J`$.

*Lean proof.* [`Commutator.lean`](Commutator.lean).

- (C.22) `perturbation_eq`,
- (C.23) `perturbation_high`. ∎

> <a id="st-c-8"></a>**Lemma C.8 (Equivalence of Sobolev norms).** Let $`N \ge 2`$, let $`A-\mathring A \in H^\infty(\mathbb R^2)`$ and $`u \in H^\infty(\mathbb R^2)`$, and let
>
> ```math
> \bigl\| \mathring A \bigr\|_{L^4} + \bigl\| \nabla\mathring A \bigr\|_{H^{N-2}} + \bigl\| A-\mathring A \bigr\|_{H^{N-1}} \le K\,.
> ```
>
> Then
>
> ```math
> \bigl\| u \bigr\|_{H^N_A} \sim_K \bigl\| u \bigr\|_{H^N} \sim_K \bigl\| u \bigr\|_{H^N_{\mathring A}}\,. \tag{C.24}
> ```

*Lean proof.* [`ScalarBounds/Equiv.lean`](ScalarBounds/Equiv.lean).

- (a) `iterate_equiv`. It is applied on every time slice, with $`A = \widehat A(t)`$. ∎

<a id="sec-contraction"></a>

## 6. Convergence of the iteration scheme

In this section $`(\widehat A,\widehat\phi)`$ and $`(\widehat B,\widehat\psi)`$ are the iterates of $`(A,\phi)`$ and $`(B,\psi)`$ on $`[0,T]`$, for the same smooth data $`(A^{\mathrm{in}},\phi^{\mathrm{in}})`$.

> <a id="st-c-9"></a>**Proposition C.9 (Contractive property of iteration).** Suppose that $`(A,\phi)`$ and $`(B,\psi)`$ satisfy (C.6), each with its own potential, that $`\mathcal E^3[A^{\mathrm{in}},\phi^{\mathrm{in}}] \le \mathsf E`$, and that (C.7) holds for both with $`N = 3`$.
>
> - (1) For $`T \ll_{\mathsf E} 1`$,
>
>   ```math
>   \begin{align*}
>   &\bigl\| (\widehat A,\widehat\phi)-(\widehat B,\widehat\psi) \bigr\|_{L^\infty_tL^2_x} + \bigl\| \mathbf D_{\widehat A}\widehat\phi-\mathbf D_{\widehat B}\widehat\psi \bigr\|_{L^\infty_tL^2_x} \tag{C.30}\\
>   &\qquad \lesssim_{\mathsf E} T\,\bigl(\bigl\| \phi-\psi \bigr\|_{L^\infty_tL^2_x} + \bigl\| \mathbf D_A\phi-\mathbf D_B\psi \bigr\|_{L^\infty_tL^2_x}\bigr)\,.
>   \end{align*}
>   ```
>
> - (2) Suppose in addition that $`\partial^jA^{\mathrm{in}}_j = 0`$, and that each of $`(A,\phi)`$ and $`(B,\psi)`$ is a Picard iterate for the data $`(A^{\mathrm{in}},\phi^{\mathrm{in}})`$, that is, either the $`0`$-th iterate or the iterate of a configuration that satisfies (C.7) with $`N = 3`$ (`IsPicardIterate`). Then, for $`T \ll_{\mathsf E} 1`$,
>
>   ```math
>   \bigl\| (\widehat A,\widehat\phi)-(\widehat B,\widehat\psi) \bigr\|_{L^\infty_t(L^2\times H^1)_x} \le \tfrac12\bigl\| (A,\phi)-(B,\psi) \bigr\|_{L^\infty_t(L^2\times H^1)_x}\,. \tag{C.25}
>   ```

*Lean proof.* [`Contraction.lean`](Contraction.lean) and [`CoulombContraction.lean`](CoulombContraction.lean).

- (1) `iterate_contract_cov`, in [`Contraction.lean`](Contraction.lean),
- (2) `iterate_contract`, in [`CoulombContraction.lean`](CoulombContraction.lean). It follows from `iterate_contract_of_bound`, in [`Contraction.lean`](Contraction.lean), which holds in every gauge, with a time that depends also on a bound for $`A^{\mathrm{in}}`$, $`A`$ and $`B`$ in $`L^\infty`$. ∎

> <a id="st-c-10"></a>**Lemma C.10 (Difference equations).** Write $`w = \widehat A-\widehat B`$ and
>
> ```math
> q = (1-i)\,\partial^\ell w_\ell - (\widehat A^j\widehat A_j-\widehat B^j\widehat B_j) + \tfrac\lambda2(|\psi|^2-|\phi|^2)\,.
> ```
>
> - (1) With $`\mathcal L = i\partial_t + \partial^\ell\widehat A_\ell + (\mathbf D_{\widehat A})^j(\mathbf D_{\widehat A})_j + \frac\lambda2(1-|\phi|^2)`$,
>
>   ```math
>   \begin{align*}
>   \mathcal L(\widehat\phi-\widehat\psi) &= -q\,\widehat\psi + 2i\,w^j\partial_j\widehat\psi\,, \tag{C.26}\\
>   \mathcal L\bigl((\mathbf D_{\widehat A})_k\widehat\phi-(\mathbf D_{\widehat B})_k\widehat\psi\bigr) &= -q\,(\mathbf D_{\widehat B})_k\widehat\psi + 2i\,w^j\partial_j(\mathbf D_{\widehat B})_k\widehat\psi + \mathcal C_k[\widehat A,\phi]\widehat\phi - \mathcal C_k[\widehat B,\psi]\widehat\psi\,, \tag{C.27}
>   \end{align*}
>   ```
>
>   where $`\mathcal C_k[\widehat A,\phi]\widehat\phi`$ is the right-hand side of (C.13) for one derivative $`(\mathbf D_{\widehat A})_k`$,
>
>   ```math
>   \mathcal C_k[\widehat A,\phi]\widehat\phi = \widehat F_{tk}\,\widehat\phi + 2i\,\widehat F_{kj}\,(\mathbf D_{\widehat A})^j\widehat\phi + i\,(\partial^j\widehat F_{kj})\,\widehat\phi - \partial_k\bigl(\tfrac\lambda2(1-|\phi|^2)\bigr)\widehat\phi\,.
>   ```
>
> - (2) The curl-free parts satisfy
>
>   ```math
>   (\partial_t-\Delta)\bigl(\widehat{A^{\mathrm{cf}}}-\widehat{B^{\mathrm{cf}}}\bigr) = \mathbb P^{\mathrm{cf}}\bigl(\phi\cdot\mathbf D_A\phi-\psi\cdot\mathbf D_B\psi\bigr)\,. \tag{C.28}
>   ```
>
> - (3) If $`(A,\phi)`$ and $`(B,\psi)`$ satisfy (C.6), then the divergence-free parts satisfy
>
>   ```math
>   \partial_t\bigl(\widehat{A^{\mathrm{df}}}-\widehat{B^{\mathrm{df}}}\bigr) = \mathbb P^{\mathrm{df}}\bigl(\phi\cdot\mathbf D_A\phi-\psi\cdot\mathbf D_B\psi\bigr)\,. \tag{C.29}
>   ```
>
> - (4) In (2) and (3), $`\phi\cdot\mathbf D_A\phi-\psi\cdot\mathbf D_B\psi = (\phi-\psi)\cdot\mathbf D_A\phi + \psi\cdot(\mathbf D_A\phi-\mathbf D_B\psi)`$.

*Lean proof.* [`Differences.lean`](Differences.lean), [`Commutator.lean`](Commutator.lean), [`Fields.lean`](Fields.lean) and [`Algebra.lean`](Algebra.lean).

- (1) `diff_schrodinger` and `diff_schrodinger_covD`, in [`Differences.lean`](Differences.lean), and `iterate_schrodinger_one`, in [`Commutator.lean`](Commutator.lean), for the formula for $`\mathcal C_k`$,
- (2) `diff_heat`, in [`Fields.lean`](Fields.lean),
- (3) `diff_transport`, in [`Fields.lean`](Fields.lean),
- (4) `fluxK_sub`, in [`Algebra.lean`](Algebra.lean). ∎

<a id="sec-support"></a>

## 7. Supporting results

The main facts used in the proofs that are not in the paper are the following.

- (a) <a id="sup-linear"></a> **Linear evolution equations.** Let $`T \gt 0`$ and $`\kappa \in \mathbb C`$ with $`\Re\kappa \ge 0`$. Let $`b : [0,T]\times\mathbb R^2 \to \mathbb R^2`$ and $`c : [0,T]\times\mathbb R^2 \to \mathbb C`$ be smooth and bounded with all their derivatives, let $`f \in C^\infty_tH^\infty_x`$ and $`u_0 \in H^\infty(\mathbb R^2)`$. Then

  ```math
  \partial_tu = \kappa\Delta u + 2b\cdot\nabla u + cu + f\,, \qquad u(0) = u_0\,,
  ```

  has a solution $`u \in C^\infty_tH^\infty_x`$. The magnetic Schrödinger equation is the case $`\kappa = i`$, and the heat equation is the case $`\kappa = 1`$. [`LinearEvolution.lean`](LinearEvolution.lean): `exists_linear_evolution`.

- (b) <a id="sup-energy"></a> **Energy estimates.** The energy estimates for the magnetic Schrödinger equation and for the heat equation, for functions in $`C^\infty_tH^\infty_x`$. [`Energy.lean`](Energy.lean): `schrodinger_energy`, `heat_energy`.

- (c) <a id="sup-tame"></a> **Tame estimates.** If $`|K|+|L| = n`$, then

  ```math
  \bigl\| \partial_Kf\cdot\mathbf D_L\psi \bigr\|_{L^2} \lesssim_n \bigl(\bigl\| f \bigr\|_{L^\infty} + \bigl\| \nabla f \bigr\|_{L^2}\bigr)\bigl\| \mathbf D^{(n)}\psi \bigr\|_{L^2} + \bigl(\bigl\| \psi \bigr\|_{L^\infty} + \bigl\| \mathbf D\psi \bigr\|_{L^2}\bigr)\bigl\| \nabla^{(n)}f \bigr\|_{L^2}\,,
  ```

  and similarly for products of two covariant derivatives. The norms of $`\phi`$ and $`\mathbf D\phi`$ in $`L^\infty`$ are bounded in terms of $`/\mkern-12mu\mathcal E^3`$. [`Tame.lean`](Tame.lean): `tame_product`, `tame_product_cov`, `magEnergy_sup`.

- (d) <a id="sup-growth"></a> **Growth of the energy.** For $`N \ge 3`$, the energy $`/\mkern-12mu\mathcal E^N`$ of the iterate grows at most linearly in the energies of order $`N`$, with a constant that depends only on the energies of order $`3`$. This is why the time of existence depends only on $`\mathcal E^3`$. [`Growth.lean`](Growth.lean): `magEnergy_growth`.

- (e) <a id="sup-diff"></a> **Different data.** The estimate (C.30) for iterates with different initial data, with the distance of the data as an additional term. The potentials of the data have to be close, with distance at most $`1`$ in $`H^2`$. [`Contraction.lean`](Contraction.lean): `diff_estimate`.

- (f) <a id="sup-smooth"></a> **Smooth data.** Existence for smooth data, and bounds of every order for the solution. The constants depend on the background, on $`\mathsf E`$, on $`T`$ and on the norms of the same order of the data. [`SmoothSolution.lean`](SmoothSolution.lean): `exists_smooth_solution`. [`SmoothSolution/Bounds.lean`](SmoothSolution/Bounds.lean): `solution_bounds`.

- (g) <a id="sup-class"></a> **Smooth solutions.** A smooth affine path that solves (CSS-DT) is a smooth solution of (CSS) in the sense of Definition 4.1 of the paper. [`SmoothClass.lean`](SmoothClass.lean): `isSmoothSolution_of_path`.

- (h) <a id="sup-approx"></a> **Approximation of the data.** Let $`N \ge 3`$ and $`(A^{\mathrm{in}},\phi^{\mathrm{in}}) \in \mathfrak I^N`$ with $`\mathcal E^3[A^{\mathrm{in}},\phi^{\mathrm{in}}] \le \mathsf E`$. Then there are smooth data that converge to $`(A^{\mathrm{in}},\phi^{\mathrm{in}})`$ in $`L^2`$, that form a Cauchy sequence in $`H^2`$ with $`\boxed{\scriptstyle\mathrm{G}}`$ in $`H^1`$, that are bounded in the norms of order $`N`$, and that satisfy $`\mathcal E^3 \le \mathsf E+1`$. [`ApproxData.lean`](ApproxData.lean): `exists_approx_data`.

<a id="sec-changes"></a>

## 8. Hidden assumptions and corrections

The following changes concern the mathematics.

### 8.1. Statements that need a change

1. <a id="it-contract"></a> **The gauge in [Proposition C.9](#st-c-9).** The paper bounds $`A`$, $`B`$, $`\widehat A`$ and $`\widehat B`$ in $`L^\infty`$ by $`C(\mathsf E)`$. This uses the gauge. If $`A^{\mathrm{in}}`$ is in Coulomb gauge, then (A.7) and the div-curl estimates bound $`A^{\mathrm{in}}`$ in terms of $`\mathsf E`$, and the equations for the iterates give the same for all iterates. The two conditions are not written in the paper: $`\mathfrak I^N`$ asks only that $`\mathring A`$ is in Coulomb gauge, not $`A^{\mathrm{in}}`$, and [Proposition C.9](#st-c-9) assumes only (C.6) and (C.7), which are invariant under the gauge transformations $`(A+\nabla\chi,e^{i\chi}\phi)`$ with $`\chi(0) = 0`$. The estimate (C.30) needs no gauge condition. The proof of [Theorem C.1](#st-c-1) uses (C.30), so [Theorem C.1](#st-c-1) holds for all data in $`\mathfrak I^N`$.
2. <a id="it-plusone"></a> **The right-hand side of (C.19).** The summand $`1`$ is missing in the paper. If $`\phi^{\mathrm{in}} = \mathring{\vphantom{A}\phi}`$, then the printed estimate would give $`\widehat\phi = \mathring{\vphantom{A}\phi}`$ for all times, but $`\mathring{\vphantom{A}\phi}`$ is not a solution in general.
3. <a id="it-prev"></a> **The hypothesis (C.6).** In [Proposition C.3](#st-c-3), [Lemma C.5](#st-c-5) and [Lemma C.10](#st-c-10) the paper assumes (C.6), which the $`0`$-th iterate does not satisfy in general. The statements above include this case, except where (C.6) is assumed explicitly. In [Proposition C.6](#st-c-6) the paper assumes only the energy bound (C.7). The iterate exists in the affine space only if $`\frac12(1-|\phi(t)|^2)-\frac12(1-|\phi^{\mathrm{in}}|^2)`$ is the divergence of a vector field in $`L^2`$, because it is the curl of $`\widehat{A^{\mathrm{df}}}(t)-\widehat{A^{\mathrm{df}}}(0)`$. For example, if this difference is smooth with compact support and its integral is not $`0`$, then $`\widehat{A^{\mathrm{df}}}(t)-\widehat{A^{\mathrm{df}}}(0)`$ decays only like $`|x|^{-1}`$ and is not in $`L^2`$. The condition holds if $`(A,\phi)`$ satisfies (C.6) with $`\phi(0) = \phi^{\mathrm{in}}`$, or is the $`0`$-th iterate, and one of these is always the case in the iteration.
4. <a id="it-first"></a> **The remark after [Lemma C.4](#st-c-4).** Only the divergence-free part of the first iterate is constant in time. The curl-free part solves a heat equation with a source. For the same reason the electric field of the first iterate in [Lemma C.5](#st-c-5) (2) above contains the projection $`\mathbb P^{\mathrm{cf}}`$.

### 8.2. Statements that hold in a stronger form

5. <a id="it-order"></a> **The order of regularity.** The paper has $`N = 9000`$ and a time that depends on $`\mathcal E^{9000}`$. In [Theorem C.1](#st-c-1) any $`N \ge 6`$ is allowed, and in Theorems C.1 and 4.2 the time depends only on a bound for $`\mathcal E^3`$. In [Proposition C.6](#st-c-6) the constants depend on the energy of order $`N+2`$ of the background; the paper takes order $`9100`$ for $`N = 9000`$. In the other statements the order is as indicated.
6. <a id="it-schematic"></a> **Schematic formulas.** In (C.13), (C.14), (C.15), (C.23), (C.26) and (C.27) the paper writes terms only up to coefficients, in part also up to Fourier multipliers of order zero. Here the terms are explicit, and no multiplier occurs if $`(A,\phi)`$ satisfies (C.6).

### 8.3. Arguments that differ from the paper

7. <a id="it-top"></a> **Proof of (C.9).** The estimate in the paper bounds the divergence-free part by $`C(\mathsf E)`$, which does not become small with $`T`$. To obtain a constant that does not depend on $`\mathsf E`$, compare $`\widehat{A^{\mathrm{df}}}(t)`$ with $`\widehat{A^{\mathrm{df}}}(0)`$. By (C.12) the difference is $`O(T)`$ in $`L^2_x`$ (for the $`0`$-th iterate it vanishes), and it is bounded in $`\dot H^{N+1}_x`$ by $`C(\mathsf E)`$, so it is small in the intermediate norms.
8. <a id="it-bot"></a> **Proof of (C.10).** The paper bounds $`T\bigl\| \nabla^{(2)}\mathbb P^{\mathrm{cf}}\widehat A \bigr\|_{L^\infty_tL^2_x}`$ by (C.9), and for data in Coulomb gauge $`\mathsf E`$ controls the right-hand side of (C.9). For general data in $`\mathfrak I^N`$ it does not. There we use Duhamel's formula for the heat equation and $`\bigl\| (e^{t\Delta}-1)f \bigr\|_{L^2} \le 2\bigl\| f \bigr\|_{L^2}`$ with $`f = \mathbb P^{\mathrm{cf}}(A^{\mathrm{in}}-\mathring A)`$.
9. <a id="it-finite"></a> **Passage to data in $`\mathfrak I^N`$.** The iteration is carried out for smooth data. Data in $`\mathfrak I^N`$ are approximated by smooth data, and the solutions converge by the estimate for different data (Section [7](#sec-support), item [(e)](#sup-diff)).

### 8.4. What is not formalised

Uniqueness is not claimed in Appendix C and is not part of the statements above. The remarks and heuristics between the statements are not formalised. Of Theorem 4.2 only the existence of the solution is contained in this folder; the energy estimates, the continuation criterion and uniqueness are in the folder of Section 4, see [`../Continuation/README.md`](../Continuation/README.md).
