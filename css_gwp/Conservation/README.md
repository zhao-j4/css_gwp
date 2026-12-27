# Appendix A in Lean: a guide to the formalisation

This folder contains a Lean 4 formalisation, with complete proofs, of Appendix A (“Conservation laws”) of *The Cauchy problem for Manton's Chern-Simons-Schrödinger equation*. The present document lists the statements that are proved, in the notation and with the numbering of the paper. In place of a proof, each statement has a link to the Lean file that proves it and the name of the corresponding theorem. The hypotheses that the paper leaves implicit are written out in full, and Section [6](#sec-changes) collects the places where a statement or a proof of the paper needs an addition.

**Contents**

1. [How to use this folder](#sec-1)
2. [Conventions and definitions](#sec-conventions)
3. [Transport of the Gauss tension field and conservation of energy](#sec-energy)
4. [Vorticity and topological degree](#sec-degree)
5. [Supporting results](#sec-support)
6. [Hidden assumptions and corrections](#sec-changes)

<a id="sec-1"></a>

## 1. How to use this folder

**Files.** All links are relative to the folder `css_gwp/Conservation`, which contains this document. The definitions are in [`Defs.lean`](Defs.lean); the symbol $`\varepsilon_{jk}`$ and the topological degree are in [`../Basic.lean`](../Basic.lean). The other parts of the paper have their own folders and guides: Section 2 is in [`../Magnetic/README.md`](../Magnetic/README.md), Section 3 in [`../Caloric/README.md`](../Caloric/README.md), Appendix B in [`../Configurations/README.md`](../Configurations/README.md) and Appendix C in [`../Picard/README.md`](../Picard/README.md).

| In the paper | Subject | Lean file |
| :-- | :-- | :-- |
| Proposition A.1 | transport of the Gauss tension field | [`Transport.lean`](Transport.lean) |
| Proposition A.2 | density-flux identity for the energy | [`EnergyFlux.lean`](EnergyFlux.lean) |
| Propositions A.1, A.2 | conservation laws for smooth solutions | [`Conservation.lean`](Conservation.lean) |
| Lemma A.3, Proposition A.4 | vorticity of smooth fields and its flux | [`Vorticity.lean`](Vorticity.lean) |
| Lemma A.3 | vorticity of finite-energy configurations | [`WeakVorticity.lean`](WeakVorticity.lean) |
|  | modified Biot-Savart law | [`BiotSavart.lean`](BiotSavart.lean) |
| Proposition A.4 | conservation of the topological degree | [`Degree.lean`](Degree.lean) |

**Checking the proofs.** Run `lake build` in the main folder of the repository. This compiles every file of the project; the root of this part is [`css_gwp/Conservation.lean`](../Conservation.lean). The versions of Lean and Mathlib are fixed in `lean-toolchain` and `lakefile.toml`. All results live in the namespace `Magnetic`. No proof uses `sorry`, and the only axioms are the three standard ones of Mathlib (`propext`, `Classical.choice`, `Quot.sound`); to confirm this for a given theorem, write for example `#print axioms Magnetic.energy_conservation` in a file that imports `css_gwp.Conservation`.

<a id="sec-conventions"></a>

## 2. Conventions and definitions

The conventions of the guides to Sections 2 and 3 remain in force. In particular, all norms take values in $`[0,\infty]`$, so an estimate with a finite right-hand side proves that the left-hand side is finite. The indices $`1,2`$ of the paper are `0,1` in Lean, and an element of $`\mathfrak E`$ is a term `X` of the structure `FEConfig`, which contains the weak derivatives of $`A`$ and $`\phi`$.

**Space-time.** Points of $`\mathbb R\times\mathbb R^2`$ are written $`(t,x)`$. The first coordinate, which is heat-time in Section 3, is here the time of the equation, so `es` is the direction $`\partial_t`$ and `ex j` the direction $`\partial_j`$. We write

```math
J_k = \Im(\overline{\vphantom{A}\phi}\mathbf D_k\phi)\,, \qquad \varepsilon_{12} = 1\,,
```

for the charge current (`current`) and for the antisymmetric symbol (`eps`).

**The equation.** That $`(A,\phi)`$ solves the Chern-Simons-Schrödinger equation (CSS) at a point is `SolvesCSS`:

```math
\bigl(i\mathbf D_t + \mathbf D^j\mathbf D_j + \tfrac\lambda2(1-|\phi|^2)\bigr)\phi = 0\,, \qquad F_{tj} = -\varepsilon_{jk}\bigl(\Im(\overline{\vphantom{A}\phi}\mathbf D^k\phi) + \partial^\ell F{}_{\ell}{}^{k}\bigr)\,.
```

No gauge condition is imposed. The coupling constant $`\lambda`$ is `lam` in Lean.

**Smooth solutions.** A *smooth solution* on $`[0,T]\times\mathbb R^2`$ (Definition 4.1 of the paper) is `IsSmoothSolution`. It consists of $`(A,\phi) \in C^\infty([0,T]\times\mathbb R^2)`$, solving (CSS) on $`(0,T)\times\mathbb R^2`$, such that

- (a) every time slice is a smooth configuration, $`(A_x,\phi)(t) \in \mathfrak E^\infty`$, and $`\sup_{t\in[0,T]}\mathcal E^N[A,\phi](t) \lt \infty`$ for every $`N`$, where

  ```math
  \mathcal E^N[A,\phi] = \bigl\| 1-|\phi|^2 \bigr\|_{L^2_x}^2 + \bigl\| \boxed{\scriptstyle\mathrm{G}} \bigr\|_{H^N_x}^2 + \sum_{n=1}^N\bigl\| \mathbf D^{(n)}\phi \bigr\|_{L^2_x}^2\,, \qquad \texttt{covEnergy}\,;
  ```

- (b) $`t \mapsto (A_x,\phi)(t)`$ is continuous from $`[0,T]`$ to $`(\mathfrak E,\mathrm{dist}_{\mathfrak E})`$;

- (c) $`A_t`$ and $`\nabla A_x`$ belong to $`C^\infty_tH^\infty_x`$, that is, each of their derivatives in $`t`$ and $`x`$ is bounded in $`L^2_x`$, uniformly in $`t \in (0,T)`$.

<a id="sec-energy"></a>

## 3. Transport of the Gauss tension field and conservation of energy

> <a id="st-a-1"></a>**Proposition A.1 (Transport of Gauss tension field).** Let $`\Omega \subseteq \mathbb R\times\mathbb R^2`$ be open, let $`A \in C^3(\Omega)`$ and $`\phi \in C^2(\Omega)`$, and let $`(A,\phi)`$ solve (CSS) on $`\Omega`$. Then, on $`\Omega`$,
>
> ```math
> \begin{align*}
> \partial_tF_{12} &= \partial^j\Im(\overline{\vphantom{A}\phi}\mathbf D_j\phi)\,, \tag{A.1}\\
> \partial_t\tfrac12(1-|\phi|^2) &= \partial^j\Im(\overline{\vphantom{A}\phi}\mathbf D_j\phi)\,, \tag{A.2}\\
> \partial_t\boxed{\scriptstyle\mathrm{G}} &= 0\,. \tag{A.3}
> \end{align*}
> ```
>
> Consequently, if $`(A,\phi)`$ is a smooth solution on $`[0,T]\times\mathbb R^2`$, then $`\boxed{\scriptstyle\mathrm{G}}(t) = \boxed{\scriptstyle\mathrm{G}}(0)`$ for all $`t \in [0,T]`$.

*Lean proof.* [`Transport.lean`](Transport.lean) and [`Conservation.lean`](Conservation.lean).

- (A.1) `transport_magField`, in [`Transport.lean`](Transport.lean),
- (A.2) `transport_charge`, in [`Transport.lean`](Transport.lean), which uses only the Schrödinger equation and $`A \in C^1(\Omega)`$,
- (A.3) `transport_gauss`, in [`Transport.lean`](Transport.lean), and `IsSmoothSolution.gauss_eq`, in [`Conservation.lean`](Conservation.lean), for the last assertion. ∎

> <a id="st-a-2"></a>**Proposition A.2 (Conservation of abelian Higgs energy).** Let $`\Omega \subseteq \mathbb R\times\mathbb R^2`$ be open, let $`A, \phi \in C^2(\Omega)`$, and let $`(A,\phi)`$ solve (CSS) on $`\Omega`$. Then, on $`\Omega`$,
>
> ```math
> \tfrac12\partial_t\Bigl(\overline{\mathbf D^j\phi}\,\mathbf D_j\phi + |F_{12}|^2 + \tfrac\lambda4(1-|\phi|^2)^2\Bigr) = \partial^j\Re(\overline{\mathbf D_t\phi}\,\mathbf D_j\phi) - \varepsilon{}_{j}{}^{k}\,\partial_k(F{}_{t}{}^{j}F_{12})\,. \tag{A.4}
> ```
>
> If $`\lambda \ge 0`$ and $`(A,\phi)`$ is a smooth solution on $`[0,T]\times\mathbb R^2`$, then
>
> ```math
> \mathcal E_{\mathrm{AH}}[A(t),\phi(t)] = \mathcal E_{\mathrm{AH}}[A(0),\phi(0)]\,, \qquad t \in [0,T]\,. \tag{A.5}
> ```

*Lean proof.* [`EnergyFlux.lean`](EnergyFlux.lean) and [`Conservation.lean`](Conservation.lean).

- (A.4) `energy_flux`, in [`EnergyFlux.lean`](EnergyFlux.lean),
- (A.5) `energy_conservation`, in [`Conservation.lean`](Conservation.lean).

The integration of (A.4) is explained in Section [6](#sec-changes), item [7](#it-integrate). ∎

<a id="sec-degree"></a>

## 4. Vorticity and topological degree

The vorticity of a configuration is $`\omega(A,\phi) = \varepsilon_{jk}\,\partial^j\bigl(A^k + \Im(\overline{\vphantom{A}\phi}\mathbf D^k\phi)\bigr)`$, which is `vorticity` for differentiable fields.

> <a id="st-a-3"></a>**Lemma A.3.** Let $`(A,\phi) \in \mathfrak E`$. Then
>
> - (1) (Vorticity identity). The right-hand side below is integrable, and in the sense of distributions on $`\mathbb R^2`$
>
>   ```math
>   \omega(A,\phi) = (1-|\phi|^2)F_{12} + 2\Im(\overline{\mathbf D_1\phi}\,\mathbf D_2\phi)\,. \tag{A.6}
>   ```
>
>   If $`A`$ is $`C^1`$ and $`\phi`$ is $`C^2`$ near a point, then (A.6) holds at this point in the classical sense.
>
> - (2) (Modified Biot-Savart law). The charge current belongs to $`L^2(\mathbb R^2) + L^{\frac43}(\mathbb R^2)`$, and
>
>   ```math
>   \mathbb P^{\mathrm{df}} A = \nabla^{-1}\omega(A,\phi) - \mathbb P^{\mathrm{df}}\Im(\overline{\vphantom{A}\phi}\mathbf D\phi)\,, \qquad \nabla^{-1}\omega = (-\partial_2,\partial_1)\Delta^{-1}\omega\,. \tag{A.7}
>   ```
>
>   Here $`\mathbb P^{\mathrm{df}} A`$ is taken in $`L^4`$, and $`\mathbb P^{\mathrm{df}} J = \mathbb P^{\mathrm{df}} J_1 + \mathbb P^{\mathrm{df}} J_2`$ for any decomposition $`J = J_1 + J_2`$ with $`J_1 \in L^2`$, $`J_2 \in L^{\frac43}`$ of $`J = \Im(\overline{\vphantom{A}\phi}\mathbf D\phi)`$.

*Lean proof.* [`Vorticity.lean`](Vorticity.lean), [`WeakVorticity.lean`](WeakVorticity.lean) and [`BiotSavart.lean`](BiotSavart.lean).

- (1) `vorticity_identity`, in [`WeakVorticity.lean`](WeakVorticity.lean), and `vorticity_eq`, in [`Vorticity.lean`](Vorticity.lean), for the classical identity,
- (2) `exists_current_decomp`, in [`WeakVorticity.lean`](WeakVorticity.lean), for the decomposition, and `modified_biot_savart`, in [`BiotSavart.lean`](BiotSavart.lean). ∎

By (A.6), the topological degree of $`(A,\phi) \in \mathfrak E`$ is

```math
\deg[A,\phi] = \frac1{2\pi}\int_{\mathbb R^2}\omega(A,\phi)\,dx = \frac1{2\pi}\int_{\mathbb R^2}(1-|\phi|^2)F_{12} + 2\Im(\overline{\mathbf D_1\phi}\,\mathbf D_2\phi)\,dx\,, \qquad \texttt{FEConfig.degree}\,.
```

> <a id="st-a-4"></a>**Proposition A.4 (Conservation of topological degree).** Let $`\Omega \subseteq \mathbb R\times\mathbb R^2`$ be open and let $`A, \phi \in C^2(\Omega)`$. No equation is assumed. Then, on $`\Omega`$,
>
> ```math
> \partial_t\omega(A,\phi) = \varepsilon_{jk}\,\partial^j\Bigl((1-|\phi|^2)F{}_{t}{}^{k} + 2\Im(\overline{\mathbf D_t\phi}\,\mathbf D^k\phi)\Bigr)\,. \tag{A.8}
> ```
>
> If $`(A,\phi)`$ is a smooth solution to (CSS) on $`[0,T]\times\mathbb R^2`$, then
>
> ```math
> \deg[A(t_1),\phi(t_1)] = \deg[A(t_2),\phi(t_2)]\,, \qquad t_1, t_2 \in [0,T]\,. \tag{A.9}
> ```

*Lean proof.* [`Vorticity.lean`](Vorticity.lean) and [`Degree.lean`](Degree.lean).

- (A.8) `vorticity_flux`, in [`Vorticity.lean`](Vorticity.lean),
- (A.9) `degree_conservation`, in [`Degree.lean`](Degree.lean). ∎

> <a id="st-after-proposition-a-4"></a>**Remark after Proposition A.4.** Let $`\lambda \gt 0`$, let $`A,\phi \in C^2([0,T]\times\mathbb R^2)`$ and suppose that $`(A_x,\phi)(t) \in \mathfrak E`$ for every $`t \in [0,T]`$. If
>
> ```math
> \sup_{t\in(0,T)}\mathcal E_{\mathrm{AH}}[A(t),\phi(t)] + \int_0^T\bigl\| \mathbf D_t\phi \bigr\|_{L^2_x} + \bigl\| F_{tx} \bigr\|_{L^2_x}\,dt \lt \infty\,,
> ```
>
> then $`\deg[A(t_1),\phi(t_1)] = \deg[A(t_2),\phi(t_2)]`$ for all $`t_1,t_2 \in [0,T]`$. No equation is assumed.

*Lean proof.* [`Degree.lean`](Degree.lean).

- (a) `degree_eq_of_length`. ∎

<a id="sec-support"></a>

## 5. Supporting results

The main facts used in the proofs that are not in the paper are the following.

- (a) <a id="sup-flux"></a> **Integration of a density-flux identity.** Let $`T \gt 0`$, let $`f \in C([0,T]\times\mathbb R^2)`$, and let $`f, g_1, g_2 \in C^1((0,T)\times\mathbb R^2)`$ satisfy $`\partial_tf = \partial^jg_j`$. If $`f(t) \in L^1(\mathbb R^2)`$ for every $`t \in [0,T]`$ and $`\int_0^T\|g(t)\|_{L^1_x}\,dt \lt \infty`$, then $`\int_{\mathbb R^2}f(t,x)\,dx`$ does not depend on $`t \in [0,T]`$. [`FluxIntegral.lean`](FluxIntegral.lean): `integral_slice_eq_of_flux_Icc`, `integral_slice_eq_of_flux`.
- (b) <a id="sup-continuity"></a> **Continuity on $`\mathfrak E`$.** The abelian Higgs energy and the topological degree are continuous with respect to $`\mathrm{dist}_{\mathfrak E}`$. [`Continuity.lean`](Continuity.lean): `tendsto_higgsEnergy`, `tendsto_degree`.
- (c) <a id="sup-bounds"></a> **Bounds for smooth solutions.** If $`(A,\phi)`$ is a smooth solution on $`[0,T]\times\mathbb R^2`$, then $`\mathbf D_t\phi`$, $`\mathbf D_x\phi`$, $`F_{12}`$, $`F_{tx}`$ and $`1-|\phi|^2`$ are bounded in $`L^2_x`$, uniformly in $`t \in (0,T)`$. The bound for $`F_{tx}`$ and $`\mathbf D_t\phi`$ uses that $`\|\phi\|_{L^\infty_x}`$ is bounded in terms of $`\|1-|\phi|^2\|_{L^2_x}`$, $`\|\mathbf D\phi\|_{L^2_x}`$ and $`\|\mathbf D^{(2)}\phi\|_{L^2_x}`$. [`Conservation/Bounds.lean`](Conservation/Bounds.lean): `IsSmoothSolution.exists_bounds`; [`Conservation/SupBound.lean`](Conservation/SupBound.lean): `exists_eLpNorm_top_le`.

<a id="sec-changes"></a>

## 6. Hidden assumptions and corrections

The statements of Appendix A are correct up to the hypotheses listed below.

### 6.1. Hypotheses that the paper leaves implicit

1. <a id="it-regularity"></a> **Regularity.** The paper does not specify the regularity of the configurations in [Proposition A.1](#st-a-1), [Proposition A.2](#st-a-2) and [Proposition A.4](#st-a-4). The identities (A.1)–(A.4) and (A.8) are pointwise, and they hold on every open set on which $`A`$ and $`\phi`$ have the number of derivatives stated above.
2. <a id="it-weak"></a> **The vorticity on $`\mathfrak E`$.** For $`(A,\phi) \in \mathfrak E`$ the current $`\Im(\overline{\vphantom{A}\phi}\mathbf D\phi)`$ need not be weakly differentiable in the usual sense, so $`\omega(A,\phi)`$ is defined as a distribution. [Lemma A.3](#st-a-3) says that this distribution is an integrable function. In particular, the degree is well defined on $`\mathfrak E`$.
3. <a id="it-current"></a> **Function spaces in (A.7).** The potential $`A`$ is in $`L^4`$ and $`\omega(A,\phi)`$ is only in $`L^1`$. The current is not in $`L^4`$ or $`L^2`$ in general, because $`\phi`$ need not be bounded; since $`\phi \in L^\infty + L^4`$, it is in $`L^2 + L^{\frac43}`$. The projection $`\mathbb P^{\mathrm{df}}`$ is defined on each of the two spaces by the Helmholtz decomposition of Section 2. The potential $`\nabla\Delta^{-1}\omega`$ is an absolutely convergent integral at almost every point.
4. <a id="it-path"></a> **The remark after [Proposition A.4](#st-a-4).** We assume that every slice is in $`\mathfrak E`$, which means that $`A_x \in L^4`$, $`\nabla A_x \in L^2`$, $`\nabla\boxed{\scriptstyle\mathrm{G}} \in L^2`$ and $`\boxed{\scriptstyle\mathrm{G}} \in L^\infty`$ in addition to a finite abelian Higgs energy, and that $`A,\phi`$ are $`C^2`$ up to $`t = 0`$ and $`t = T`$. The assumption $`\lambda \gt 0`$ is needed for the energy to control $`\|1-|\phi|^2\|_{L^2_x}`$.
5. <a id="it-smooth"></a> **Smooth solutions.** Definition 4.1 of the paper asks for $`\phi \in C^\infty_{t,x}`$ and $`A_t, \nabla A_x \in C^\infty_tH^\infty_x`$. We also ask for $`A \in C^\infty([0,T]\times\mathbb R^2)`$.
6. <a id="it-schematic"></a> **The last term of (A.7).** The paper writes it schematically as $`+\mathbb P^{\mathrm{df}}(\phi\cdot\mathbf D\phi)`$. The exact term is $`-\mathbb P^{\mathrm{df}}\Im(\overline{\vphantom{A}\phi}\mathbf D\phi)`$.

### 6.2. Details of the proofs

7. <a id="it-integrate"></a> **Integration of (A.4) and (A.8).** We follow the paper: test the identity against a cutoff $`\chi(x/R)`$ and let $`R \to \infty`$, which is item [(a)](#sup-flux) of Section [5](#sec-support). The argument needs that the flux is in $`L^1_{t,x}`$, which the paper leaves to the reader. It follows from Cauchy-Schwarz and the uniform bounds in item [(c)](#sup-bounds) there.
8. <a id="it-mollify"></a> **Proof of (A.6) on $`\mathfrak E`$.** The computation in the paper commutes two covariant derivatives and requires a classical configuration. For $`(A,\phi) \in \mathfrak E`$ the identity is tested against $`\psi \in C^\infty_c(\mathbb R^2)`$ and proved by regularisation.
9. <a id="it-liouville"></a> **Proof of (A.7).** Both sides are divergence-free and have the same curl, so each component of the difference is harmonic. It is a sum of functions in Lebesgue spaces with finite exponents and of a Riesz potential of an $`L^1`$ function, so it vanishes by Liouville's theorem.

### 6.3. What is not formalised

We have not formalised the remarks on Noether's theorem and the two facts about the degree that the paper takes from Czubak and Jerrard: that it is an integer, and that it agrees with the degree of the boundary map $`\phi^\infty`$ when the latter is well defined and continuous. No statement above depends on them.
