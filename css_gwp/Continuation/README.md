# Section 4 in Lean: a guide to the formalisation

This folder contains a Lean 4 formalisation, with complete proofs, of Section 4 (“Continuation of smooth solutions”) of *The Cauchy problem for Manton's Chern-Simons-Schrödinger equation*. The present document lists the statements that are proved, in the notation and with the numbering of the paper. In place of a proof, each statement has a link to the Lean file that proves it and the name of the corresponding theorem. Proposition 4.3 is an explicit hypothesis of Theorem 4.4 in this folder. It is proved with the results of Section 9, in [`../Energy/ControlParameter.lean`](../Energy/ControlParameter.lean), and this file also contains Theorem 4.4 without the hypothesis. Section [7](#sec-changes) collects the places where a statement or a proof of the paper needs a change.

**Contents**

1. [How to use this folder](#sec-1)
2. [Conventions and definitions](#sec-conventions)
3. [Local theory](#sec-local)
4. [Global regularity](#sec-global)
5. [Energy estimates](#sec-energy)
6. [Supporting results](#sec-support)
7. [Hidden assumptions and corrections](#sec-changes)

<a id="sec-1"></a>

## 1. How to use this folder

**Files.** All links are relative to the folder `css_gwp/Continuation`, which contains this document. The definitions are in [`Defs.lean`](Defs.lean). The other parts of the paper have their own folders and guides: Section 2 is in [`../Magnetic/README.md`](../Magnetic/README.md), Section 3 in [`../Caloric/README.md`](../Caloric/README.md), Appendix A in [`../Conservation/README.md`](../Conservation/README.md), Appendix B in [`../Configurations/README.md`](../Configurations/README.md) and Appendix C in [`../Picard/README.md`](../Picard/README.md).

| In the paper | Subject | Lean file |
| :-- | :-- | :-- |
| Theorem 4.2 | local existence | [`../Picard/Existence.lean`](../Picard/Existence.lean) |
| Theorem 4.2, (4.1) | covariant energy estimates | [`Gronwall.lean`](Gronwall.lean) |
| Theorem 4.2, (4.2) | continuation criterion, uniqueness | [`Continuation.lean`](Continuation.lean) |
| Theorem 4.2, (4.3) | conservation of energy | [`../Conservation/Conservation.lean`](../Conservation/Conservation.lean) |
|  | conservation of the degree | [`../Conservation/Degree.lean`](../Conservation/Degree.lean) |
| Theorem 4.4 | global regularity | [`Global.lean`](Global.lean) |
| Lemma 4.5 | abstract energy estimate | [`AbstractEnergy.lean`](AbstractEnergy.lean) |
| Lemma 4.6 | higher-order Schrödinger equations | [`Commutator.lean`](Commutator.lean) |
| Proposition 4.7 | higher-order energy estimates | [`HigherEnergy.lean`](HigherEnergy.lean) |
| Proposition 4.8 | charge density estimate | [`Charge.lean`](Charge.lean) |

**Checking the proofs.** Run `lake build` in the main folder of the repository. This compiles every file of the project; the root of this part is [`css_gwp/Continuation.lean`](../Continuation.lean). The versions of Lean and Mathlib are fixed in `lean-toolchain` and `lakefile.toml`. All results live in the namespace `Magnetic`. No proof uses `sorry`, and the only axioms are the three standard ones of Mathlib (`propext`, `Classical.choice`, `Quot.sound`); to confirm this for a given theorem, write for example `#print axioms Magnetic.global_regularity` in a file that imports `css_gwp.Continuation`.

<a id="sec-conventions"></a>

## 2. Conventions and definitions

The conventions of the guides to the appendices remain in force. In particular, the first coordinate of $`\mathbb R\times\mathbb R^2`$ is the time $`t`$, and the indices $`1,2`$ of the paper are `0,1` in Lean. Norms take values in $`[0,\infty]`$; where a statement contains a derivative in time, squares of $`L^2`$ norms are real numbers.

- (a) *Smooth solutions* on $`[0,T]\times\mathbb R^2`$ are those of Definition 4.1, where we also ask for $`A \in C^\infty([0,T]\times\mathbb R^2)`$ (`IsSmoothSolution`, in [`../Conservation/Defs.lean`](../Conservation/Defs.lean)). The equations hold on $`(0,T)\times\mathbb R^2`$. No gauge condition is part of the definition. The term `X` in this definition is the path $`t \mapsto (A_x(t),\phi(t))`$ in $`\mathfrak E`$.

- (b) A *smooth solution in DeTurck gauge* has the connection `dtConn`` a`, where `a` is the spatial part, so that $`A_t = \partial^jA_j`$.

- (c) The *covariant energy* is

  ```math
  \mathcal E^N[A,\phi] = \bigl\| 1-|\phi|^2 \bigr\|_{L^2_x}^2 + \sum_{n=0}^N\bigl\| \nabla^{(n)}\boxed{\scriptstyle\mathrm{G}} \bigr\|_{L^2_x}^2 + \sum_{n=1}^N\bigl\| \mathbf D^{(n)}\phi \bigr\|_{L^2_x}^2\,, \qquad \bigl\| \mathbf D^{(n)}\phi \bigr\|_{L^2_x}^2 = \sum_{|J|=n}\bigl\| \mathbf D_J\phi \bigr\|_{L^2_x}^2\,,
  ```

  where $`J`$ runs through the words of length $`n`$ in the indices $`1,2`$. These are `energySq`, `chargeSq`, `gradSq` and `covSq`, and `energyAt` is the energy at time $`t`$. We write $`\widetilde{\mathcal E}^N`$ for the energy `covEnergy` of Appendices A and C, which is built from the squares of the sums, $`\bigl(\sum_{|J|=n}\bigl\| \mathbf D_J\phi \bigr\|_{L^2_x}\bigr)^2`$ and $`\bigl(\sum_{|J|=n}\bigl\| \partial_J\boxed{\scriptstyle\mathrm{G}} \bigr\|_{L^2_x}\bigr)^2`$, and which need not be differentiable in time. By the Cauchy–Schwarz inequality $`\mathcal E^N \le \widetilde{\mathcal E}^N \le 2^N\mathcal E^N`$; for the time slices of smooth solutions this is proved in Lean (Section [6](#sec-support), item [(b)](#sup-comparable)).

- (d) The *control parameter* is $`\mathcal C[A,\phi] = 1 + \bigl\| \boxed{\scriptstyle\mathrm{G}} \bigr\|_{L^\infty_x} + \bigl\| \mathbf D\phi \bigr\|_{L^2_x}^2 + \bigl\| \phi \bigr\|_{L^\infty_x}^2`$ (`controlParam`, and `controlAt` at time $`t`$).

- (e) We write $`\bigl\| \boxed{\scriptstyle\mathrm{G}} \bigr\|_{L^\infty\cap H^1} = \bigl\| \boxed{\scriptstyle\mathrm{G}} \bigr\|_{L^\infty} + \bigl\| \boxed{\scriptstyle\mathrm{G}} \bigr\|_{L^2} + \bigl\| \nabla\boxed{\scriptstyle\mathrm{G}} \bigr\|_{L^2}`$, here with $`\bigl\| \nabla\boxed{\scriptstyle\mathrm{G}} \bigr\|_{L^2} = \sum_j\bigl\| \partial_j\boxed{\scriptstyle\mathrm{G}} \bigr\|_{L^2}`$ (`gaussSize`).

- (f) We denote by (CSS-DT) the system (CSS) in DeTurck gauge, and by $`(\mathring A,\mathring{\vphantom{A}\phi}) \in \mathfrak E^\infty`$ a smooth configuration in Coulomb gauge, in its smooth representative (`IsBackground`, in [`../Picard/Defs.lean`](../Picard/Defs.lean)).

All constants may depend on $`\lambda \in \mathbb R`$. Every other dependence is written. The paper has $`\lambda \gt 0`$. For $`\lambda \lt 0`$ the potential term is absent from the energy $`\mathcal E_{\mathrm{AH}}`$ in Lean, so the statements that contain $`\mathcal E_{\mathrm{AH}}`$ are meant for $`\lambda \ge 0`$.

<a id="sec-local"></a>

## 3. Local theory

> <a id="st-4-2"></a>**Theorem 4.2 (Local existence of smooth solutions).**
>
> - (1) (Existence). For every $`\mathsf E`$ there is a time $`T = T(\mathsf E) \gt 0`$ such that the following holds. Let $`(A^{\mathrm{in}},\phi^{\mathrm{in}}) \in \mathfrak E^\infty`$ be a smooth configuration in Coulomb gauge with $`\widetilde{\mathcal E}^3[A^{\mathrm{in}},\phi^{\mathrm{in}}] \le \mathsf E`$. Then there is a smooth solution $`(A,\phi)`$ of (CSS) in DeTurck gauge on $`[0,T]\times\mathbb R^2`$ with $`(A_x,\phi)(0) = (A^{\mathrm{in}},\phi^{\mathrm{in}})`$ almost everywhere.
>
> - (2) (Uniqueness; not stated in the paper). Let $`(A,\phi)`$ and $`(B,\psi)`$ be smooth solutions in DeTurck gauge on $`[0,T]\times\mathbb R^2`$ with the same initial data, in Coulomb gauge. Then $`(A,\phi) = (B,\psi)`$.
>
> - (3) (Covariant energy estimates). Let $`(A,\phi)`$ be a smooth solution on $`[0,T]\times\mathbb R^2`$, in any gauge, and let $`N \ge 1`$. Then $`\mathcal C[A(t),\phi(t)] \lt \infty`$ for all $`t \in [0,T]`$, the energy $`\mathcal E^N[A(t),\phi(t)]`$ is differentiable on $`(0,T)`$, and
>
>   ```math
>   \frac{d}{dt}\mathcal E^N[A,\phi] \le C_N\,\mathcal C[A,\phi]\cdot\mathcal E^N[A,\phi]\,. \tag{4.1}
>   ```
>
>   Consequently, for $`0 \le s \le t \le T`$,
>
>   ```math
>   \mathcal E^N[A(t),\phi(t)] \le \mathcal E^N[A(s),\phi(s)]\,\exp\Bigl(C_N\int_s^t\mathcal C[A(r),\phi(r)]\,dr\Bigr)\,.
>   ```
>
> - (4) (Continuation criterion). Let $`T \gt 0`$, and let $`(A,\phi)`$ be a configuration in DeTurck gauge on $`[0,T)\times\mathbb R^2`$ that is a smooth solution on $`[0,S]\times\mathbb R^2`$ for every $`S \in (0,T)`$, with initial data in Coulomb gauge. If
>
>   ```math
>   \int_0^T\mathcal C[A(t),\phi(t)]\,dt \lt \infty\,, \tag{4.2}
>   ```
>
>   then there are $`T^+ \gt T`$ and a smooth solution in DeTurck gauge on $`[0,T^+]\times\mathbb R^2`$ that agrees with $`(A,\phi)`$ on $`[0,T)\times\mathbb R^2`$.
>
> - (5) (Conservation of energy and degree). Let $`(A,\phi)`$ be a smooth solution on $`[0,T]\times\mathbb R^2`$, in any gauge. Then, for all $`t \in [0,T]`$,
>
>   ```math
>   \mathcal E_{\mathrm{AH}}[A(t),\phi(t)] = \mathcal E_{\mathrm{AH}}[A(0),\phi(0)] \quad (\lambda \ge 0)\,, \qquad \deg[A(t),\phi(t)] = \deg[A(0),\phi(0)]\,. \tag{4.3}
>   ```

*Lean proof.* [`Continuation.lean`](Continuation.lean), [`Gronwall.lean`](Gronwall.lean) and the folders of Appendices A and C.

- (1) `smooth_local_existence`, in [`../Picard/Existence.lean`](../Picard/Existence.lean),
- (2) `smooth_unique`, in [`Continuation.lean`](Continuation.lean),
- (3) `energy_estimate` and `energy_gronwall`, in [`Gronwall.lean`](Gronwall.lean),
- (4) `continuation_criterion`, in [`Continuation.lean`](Continuation.lean),
- (5) `energy_conservation`, in [`../Conservation/Conservation.lean`](../Conservation/Conservation.lean), and `degree_conservation`, in [`../Conservation/Degree.lean`](../Conservation/Degree.lean). ∎

<a id="sec-global"></a>

## 4. Global regularity

> <a id="st-4-3"></a>**Hypothesis 4.3 (Control parameter bound).** There is a function $`T_*(M,\mathsf E) \gt 0`$ with the following property. Let $`(A,\phi)`$ be a smooth solution on $`[0,T]\times\mathbb R^2`$, in any gauge, with $`\bigl\| \boxed{\scriptstyle\mathrm{G}}(0) \bigr\|_{L^\infty\cap H^1} \le M`$ and $`\mathcal E_{\mathrm{AH}}[A(0),\phi(0)] \le \mathsf E`$. Then, for all $`0 \le s \le t \le T`$ with $`t-s \le T_*(M,\mathsf E)`$,
>
> ```math
> \int_s^t\mathcal C[A(r),\phi(r)]\,dr \le 2\,. \tag{4.5}
> ```

This is Proposition 4.3 of the paper. It is the hypothesis `hcontrol` of the next theorem, where it is written out in full; nothing in this folder proves it. It is proved, for $`\lambda\gt 0`$, as `control_parameter_bound` in [`../Energy/ControlParameter.lean`](../Energy/ControlParameter.lean). The time $`T_*`$ is the same for all data with these bounds.

> <a id="st-4-4"></a>**Theorem 4.4 (Global regularity of smooth solutions).** Assume [Hypothesis 4.3](#st-4-3). Let $`(A^{\mathrm{in}},\phi^{\mathrm{in}}) \in \mathfrak E^\infty`$ be a smooth configuration in Coulomb gauge. Then there is a configuration $`(A,\phi)`$ on $`[0,\infty)\times\mathbb R^2`$ in DeTurck gauge that is a smooth solution on $`[0,T]\times\mathbb R^2`$ for every $`T \gt 0`$, with $`(A_x,\phi)(0) = (A^{\mathrm{in}},\phi^{\mathrm{in}})`$ almost everywhere. If $`N \ge 1`$, $`\bigl\| \boxed{\scriptstyle\mathrm{G}}^{\mathrm{in}} \bigr\|_{L^\infty\cap H^1} \le M`$ and $`\mathcal E_{\mathrm{AH}}[A^{\mathrm{in}},\phi^{\mathrm{in}}] \le \mathsf E`$, then, for all $`t \ge 0`$,
>
> ```math
> \mathcal E^N[A(t),\phi(t)] \le K_N\,\mathcal E^N[A(0),\phi(0)]\,\exp(\kappa t)\,, \qquad \kappa = \kappa(N,M,\mathsf E)\,. \tag{4.6}
> ```
>
> The constant $`K_N`$ depends only on $`N`$ and $`\lambda`$.

*Lean proof.* [`Global.lean`](Global.lean).

- (a) `global_regularity`. ∎

<a id="sec-energy"></a>

## 5. Energy estimates

> <a id="st-4-5"></a>**Lemma 4.5 (Abstract energy estimate).** Let $`A \in C^1`$ be a connection on $`(0,T)\times\mathbb R^2`$ and $`\mathsf V : (0,T)\times\mathbb R^2 \to \mathbb R`$ a function. Let $`u \in C^2`$ and $`\mathsf N`$ be complex-valued functions on $`(0,T)\times\mathbb R^2`$ with
>
> ```math
> \bigl(i\mathbf D_t + \mathbf D^j\mathbf D_j + \mathsf V\bigr)u = \mathsf N\,.
> ```
>
> Suppose that $`t \mapsto u(t)`$ and $`t \mapsto \mathsf N(t)`$ are continuous from $`(0,T)`$ to $`L^2_x`$, and that $`\mathbf D_1u`$ and $`\mathbf D_2u`$ are bounded in $`L^2_x`$, locally uniformly in $`t \in (0,T)`$. Then $`\bigl\| u \bigr\|_{L^2_x}^2`$ is differentiable on $`(0,T)`$, and
>
> ```math
> \frac{d}{dt}\bigl\| u \bigr\|_{L^2_x}^2 = 2\int_{\mathbb R^2}\Im(\overline u\,\mathsf N)\,dx\,, \qquad \Bigl|\frac{d}{dt}\bigl\| u \bigr\|_{L^2_x}^2\Bigr| \le 2\bigl\| u \bigr\|_{L^2_x}\bigl\| \mathsf N \bigr\|_{L^2_x}\,. \tag{4.7}
> ```

*Lean proof.* [`AbstractEnergy.lean`](AbstractEnergy.lean).

- (a) `abstract_energy`. The potential $`\mathsf V`$ needs no regularity. ∎

> <a id="st-4-6"></a>**Lemma 4.6 (Higher-order Schrödinger equations).** Let $`J`$ be a word of length $`n \ge 0`$ in the indices $`1,2`$. Let $`\Omega \subseteq \mathbb R\times\mathbb R^2`$ be open, and let $`A,\phi \in C^\infty(\Omega)`$ satisfy (CSS) on $`\Omega`$, in any gauge. Then, on $`\Omega`$,
>
> ```math
> \begin{split}
> \bigl(i\mathbf D_t + \mathbf D^j\mathbf D_j + \tfrac\lambda2(1-|\phi|^2)\bigr)\mathbf D_J\phi &= \sum_{|K|=n}c_K\,\mathbf D_K\phi + \sum_{|K|+|L|+|M|=n}c_{KLM}\,\overline{\mathbf D_K\phi}\,\mathbf D_L\phi\,\mathbf D_M\phi\\
> &\qquad + \sum_{|K|+|L|=n}c_{KL}\,\partial_K\boxed{\scriptstyle\mathrm{G}}\,\mathbf D_L\phi\,,
> \end{split} \tag{4.8}
> ```
>
> where the coefficients are complex numbers that depend only on $`J`$ and $`\lambda`$.

*Lean proof.* [`Commutator.lean`](Commutator.lean).

- (a) `higher_schrodinger`. ∎

> <a id="st-4-7"></a>**Proposition 4.7 (Higher-order energy estimates).** Let $`n \ge 1`$, and let $`(A,\phi)`$ be a smooth solution on $`[0,T]\times\mathbb R^2`$, in any gauge. Then $`\bigl\| \mathbf D^{(n)}\phi \bigr\|_{L^2_x}^2`$ is differentiable on $`(0,T)`$, and
>
> ```math
> \Bigl|\frac{d}{dt}\bigl\| \mathbf D^{(n)}\phi \bigr\|_{L^2_x}^2\Bigr| \le C_n\,\mathcal C[A,\phi]\cdot\Bigl(\bigl\| \nabla^{(n)}\boxed{\scriptstyle\mathrm{G}} \bigr\|_{L^2_x}^2 + \bigl\| \mathbf D^{(n)}\phi \bigr\|_{L^2_x}^2\Bigr)\,. \tag{4.9}
> ```

*Lean proof.* [`HigherEnergy.lean`](HigherEnergy.lean).

- (a) `higher_energy`. ∎

> <a id="st-4-8"></a>**Proposition 4.8 (Charge density estimate).** Let $`(A,\phi)`$ be a smooth solution on $`[0,T]\times\mathbb R^2`$, in any gauge. Then $`\bigl\| 1-|\phi|^2 \bigr\|_{L^2_x}^2`$ is differentiable on $`(0,T)`$, and
>
> ```math
> \Bigl|\frac{d}{dt}\bigl\| 1-|\phi|^2 \bigr\|_{L^2_x}^2\Bigr| \le 4\bigl\| \phi \bigr\|_{L^\infty_x}^2\bigl\| \mathbf D\phi \bigr\|_{L^2_x}^2\,. \tag{4.10}
> ```

*Lean proof.* [`Charge.lean`](Charge.lean).

- (a) `charge_estimate`. ∎

<a id="sec-support"></a>

## 6. Supporting results

The main facts used in the proofs that are not in the paper are the following.

- (a) <a id="sup-gn"></a> **Gagliardo–Nirenberg with an $`L^\infty`$ endpoint.** For $`1 \le j \le n`$ and real-valued $`f \in H^\infty(\mathbb R^2)`$,

  ```math
  \bigl\| \nabla^{(j)}f \bigr\|_{L^{2n/j}} \lesssim_n \bigl\| f \bigr\|_{L^\infty}^{1-\frac jn}\bigl\| \nabla^{(n)}f \bigr\|_{L^2}^{\frac jn}\,.
  ```

  This is the “usual Gagliardo–Nirenberg interpolation” in the proof of [Proposition 4.7](#st-4-7), applied to $`\boxed{\scriptstyle\mathrm{G}}`$. [`GagliardoNirenberg.lean`](GagliardoNirenberg.lean): `gagliardo_nirenberg_top`.

- (b) <a id="sup-comparable"></a> **The two covariant energies.** For a smooth solution and every $`t \in [0,T]`$, $`\mathcal E^N \le \widetilde{\mathcal E}^N \le 2^N\mathcal E^N`$. [`Comparable.lean`](Comparable.lean): `energyAt_comparable`.

- (c) <a id="sup-lipschitz"></a> **Continuity in time.** For a smooth solution with $`T \gt 0`$ and every word $`J`$, the map $`t \mapsto \mathbf D_J\phi(t)`$ is Lipschitz on $`[0,T]`$ with respect to the distance of $`L^2_x`$. This gives the continuity of the energies up to $`t = 0`$ and $`t = T`$. For $`J \ne \emptyset`$ it is also used to verify the hypotheses of [Lemma 4.5](#st-4-5) for $`u = \mathbf D_J\phi`$. [`L2Lipschitz.lean`](L2Lipschitz.lean): `IsSmoothSolution.exists_lipschitz_iterCovD`, `IsSmoothSolution.hasDerivAt_integral_iterCovD`.

- (d) <a id="sup-affine"></a> **Smooth solutions are affine paths.** Let $`T \gt 0`$, and let $`(A,\phi)`$ be a smooth solution in DeTurck gauge on $`[0,T]\times\mathbb R^2`$ with data in Coulomb gauge. Then $`(A,\phi) \in (A(0),\phi(0)) + C^\infty([0,T];H^\infty(\mathbb R^2))`$. So the results of Appendix C apply, with the data as background. [`AffinePath.lean`](AffinePath.lean): `IsSmoothSolution.isAffinePath`.

- (e) <a id="sup-unique"></a> **Uniqueness and gluing in the affine class.** Let $`T \gt 0`$. Two solutions of (CSS-DT) in $`(\mathring A,\mathring{\vphantom{A}\phi}) + C^\infty([0,T];H^\infty(\mathbb R^2))`$ with the same data agree. A solution on $`[0,T)`$ and a solution on $`[0,\tau]`$ whose data are the values of the first at a time $`S \in (0,T)`$, with $`S+\tau \gt T`$, combine to a solution on $`[0,S+\tau]`$ that agrees with the first on $`[0,T)`$. All solutions are in this class. [`Unique.lean`](Unique.lean): `IsAffinePath.unique`. [`Extend.lean`](Extend.lean): `IsAffinePath.extend`.

<a id="sec-changes"></a>

## 7. Hidden assumptions and corrections

The following changes concern the mathematics.

### 7.1. Statements that need a change

1. <a id="it-criterion"></a> **The interval in the continuation criterion.** In the paper the solution lives on the closed interval $`[0,T]`$. By Definition 4.1 all covariant energies are then bounded on $`[0,T]`$, so (4.2) always holds and is not a condition. The criterion is used for solutions on $`[0,T)`$, and this is the form above.
2. <a id="it-prefactor"></a> **The constant in (4.6).** The factor $`K_N`$ is missing in the paper. Splitting $`[0,t]`$ into intervals of length at most $`T_*`$ gives $`\int_0^t\mathcal C \le 2(1+t/T_*)`$, and with (4.1) this yields (4.6) with $`K_N = e^{2C_N}`$ and $`\kappa = 2C_N/T_*`$. The first factor cannot be absorbed into $`\exp(\kappa t)`$ for small $`t`$ by this argument, since $`M`$ and $`\mathsf E`$ do not control $`\mathcal C`$ at a fixed time.
3. <a id="it-factor"></a> **The factor $`2`$ in (4.7).** It is missing in the paper. Only constants change.

### 7.2. Statements that hold in a stronger form

4. <a id="it-order"></a> **The time of existence** in [Theorem 4.2](#st-4-2) depends only on a bound for the energy of order $`3`$; the paper has $`\mathcal E^{9000}`$.
5. <a id="it-gauge"></a> **Gauge.** The estimates (4.1) and (4.7)–(4.10) hold for smooth solutions in any gauge. The gauge is used only for existence, uniqueness and continuation, and hence in [Theorem 4.4](#st-4-4).
6. <a id="it-abs"></a> **Absolute values.** The estimates (4.7), (4.9) and (4.10) hold for the absolute value of the derivative; the paper states the upper bound.
7. <a id="it-unique"></a> **Uniqueness** is not stated in Section 4. It is needed to continue a solution and to define the solution on $`[0,\infty)`$.

### 7.3. Points that the paper leaves to the reader

8. <a id="it-endpoint"></a> **The interpolation inequality for $`\boxed{\scriptstyle\mathrm{G}}`$.** The control parameter contains $`\bigl\| \boxed{\scriptstyle\mathrm{G}} \bigr\|_{L^\infty_x}`$ but not $`\bigl\| \nabla\boxed{\scriptstyle\mathrm{G}} \bigr\|_{L^2_x}`$. For the balanced terms $`\nabla^{(a)}\boxed{\scriptstyle\mathrm{G}}\cdot\mathbf D^{(b)}\phi`$ the Gagliardo–Nirenberg inequality for $`\boxed{\scriptstyle\mathrm{G}}`$ must therefore start from $`L^\infty`$ (Section [6](#sec-support), item [(a)](#sup-gn)), while (2.16) for $`\phi`$ starts from $`\bigl\| \mathbf D\phi \bigr\|_{L^2_x}`$.
9. <a id="it-restart"></a> **Restarting the solution.** At a time $`S \gt 0`$ the solution is in general not in Coulomb gauge, so [Theorem 4.2](#st-4-2) (1) does not apply to the data at time $`S`$. Appendix C does, because it allows data in $`(\mathring A,\mathring{\vphantom{A}\phi}) + H^\infty(\mathbb R^2)`$, and the initial data serve as the background at all later times (Section [6](#sec-support), item [(d)](#sup-affine)).
10. <a id="it-diff"></a> **Differentiability of the energies.** The proofs of [Lemma 4.5](#st-4-5) and [Proposition 4.8](#st-4-8) differentiate under the integral sign and integrate by parts on $`\mathbb R^2`$. Here this is done with cut-off functions, and the continuity in time in Section [6](#sec-support), item [(c)](#sup-lipschitz), shows that the derivative exists at every $`t \in (0,T)`$.

### 7.4. What is not formalised

Proposition 4.3 is a hypothesis in this folder; for its proof, and for Theorem 4.4 without the hypothesis, see [`../Energy/README.md`](../Energy/README.md). The remarks and heuristics between the statements are not formalised.
