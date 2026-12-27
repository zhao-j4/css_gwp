# Section 1 in Lean: a guide to the formalisation

This folder contains a Lean 4 formalisation of the main statements in the introduction of *The Cauchy problem for Manton's Chern-Simons-Schrödinger equation*: Definition 1.1 and Theorem 1.2 (global well-posedness). Every statement has a complete proof. Theorem 1.3 and Corollary 1.4, on the stability of self-dual vortices, are not formalised. The proof of Theorem 1.2 occupies Sections 2–11 of the paper, which are formalised in the other folders of this project.

**Contents**

1. [How to use this folder](#sec-1)
2. [The space of finite-energy configurations](#sec-space)
3. [Global well-posedness](#sec-gwp)
4. [Differences from the paper](#sec-changes)

<a id="sec-1"></a>

## 1. How to use this folder

**Files.** All links are relative to the folder `css_gwp/Introduction`, which contains this document. The other parts of the paper have their own folders and guides: Section 2 is in [`../Magnetic/README.md`](../Magnetic/README.md), Section 3 in [`../Caloric/README.md`](../Caloric/README.md), Section 4 in [`../Continuation/README.md`](../Continuation/README.md), Section 5 in [`../Paradifferential/README.md`](../Paradifferential/README.md), Section 6 in [`../Tension/README.md`](../Tension/README.md), Section 7 in [`../Gauge/README.md`](../Gauge/README.md), Section 8 in [`../Strichartz/README.md`](../Strichartz/README.md), Section 9 in [`../Energy/README.md`](../Energy/README.md), Section 10 in [`../Difference/README.md`](../Difference/README.md), Section 11 in [`../Conclusion/README.md`](../Conclusion/README.md), Appendix A in [`../Conservation/README.md`](../Conservation/README.md), Appendix B in [`../Configurations/README.md`](../Configurations/README.md) and Appendix C in [`../Picard/README.md`](../Picard/README.md).

| In the paper | Subject | Lean file | Status |
| :-- | :-- | :-- | :-- |
| Definition 1.1 | finite-energy configurations, topology | [`Topology.lean`](Topology.lean) | complete |
| Definition 1.1′ | solutions in the energy class | [`../Basic.lean`](../Basic.lean), [`WeakForm.lean`](WeakForm.lean) | complete |
| Theorem 1.2 | global well-posedness | [`../../Solution.lean`](../../Solution.lean) | proved, Section [3](#sec-gwp) |

Primed numbers mark definitions and statements that are not in the paper.

**Checking the proofs.** Run `lake build` in the main folder of the repository. This compiles every file of the project; the root of this part is [`css_gwp/Introduction.lean`](../Introduction.lean). The versions of Lean and Mathlib are fixed in `lean-toolchain` and `lakefile.toml`; Mathlib is the only library the project depends on. All results live in the namespace `Magnetic`. Only `Challenge.lean` and `Solution.lean` have namespaces of their own, `css_gwp_challenge` and `css_gwp_solution`. The files contain no `sorry`, and the only axioms are the three standard ones of Mathlib (`propext`, `Classical.choice`, `Quot.sound`); to confirm this for a given theorem, write for example `#print axioms css_gwp_solution.global_wellposedness` in a file that imports `Solution`.

<a id="sec-space"></a>

## 2. The space of finite-energy configurations

The indices $`1,2`$ of the paper are `0,1` in Lean, and norms take values in $`[0,\infty]`$. The space $`\mathfrak E`$ is the type `FEConfig`, defined in [`../Basic.lean`](../Basic.lean). An element consists of $`(A,\phi)`$ together with the weak derivatives $`\partial_jA_k`$, $`\mathbf D_j\phi`$ and $`\partial_j\boxed{\scriptstyle\mathrm{G}}`$. The condition $`\partial^jA_j = 0`$ is `FEConfig.IsCoulomb`, and $`\mathfrak E_{\mathrm{df}}`$ is the set of all $`X \in \mathfrak E`$ that satisfy it.

> <a id="st-1-1"></a>**Definition 1.1 (Topology of $`\mathfrak E`$).** The metric $`\mathrm{dist}_{\mathfrak E}`$ is
>
> ```math
> \mathrm{dist}_{\mathfrak E}(X,X') = \bigl\| \delta\mathbf D\phi \bigr\|_{L^2} + \bigl\| \delta\boxed{\scriptstyle\mathrm{G}} \bigr\|_{H^1} + \bigl\| \delta A \bigr\|_{L^4\cap\dot H^1} + \bigl\| \delta\phi \bigr\|_{L^2+L^\infty}\,,
> ```
>
> and the topology of $`\mathfrak E`$ is that of the metric $`\mathrm{dist}_{\mathfrak E}(X,X') + \bigl\| \delta\boxed{\scriptstyle\mathrm{G}} \bigr\|_{L^\infty}`$. It has the following properties.
>
> - (1) A family of configurations converges to $`Y`$ if and only if its images under the maps
>
>   ```math
>   \text{(i)}\ \mathbf D\phi \in L^2\,, \qquad \text{(ii)}\ \boxed{\scriptstyle\mathrm{G}} \in H^1\cap L^\infty\,, \qquad \text{(iii)}\ (A,\phi) \in (L^4\cap\dot H^1)\times(L^2+L^\infty)
>   ```
>
>   converge to the images of $`Y`$.
>
> - (2) Two configurations have distance zero if and only if they agree almost everywhere.
>
> - (3) The abelian Higgs energy and the topological degree are continuous on $`\mathfrak E`$.

*Lean proof.* [`Topology.lean`](Topology.lean). The metric $`\mathrm{dist}_{\mathfrak E}`$ is `distE`, in [`../Basic.lean`](../Basic.lean). The topology is the instance `PseudoEMetricSpace FEConfig`, whose distance is `edistE`.

- (1) `FEConfig.tendsto_iff`,
- (2) `FEConfig.edist_eq_zero_iff`,
- (3) `FEConfig.continuous_higgsEnergy` and `FEConfig.continuous_degree`. ∎

The elements of `FEConfig` are functions, not classes of functions modulo null sets. By (2), equality in $`\mathfrak E`$ is the relation `FEConfig.Equiv`, equality almost everywhere. The space $`C_t(I\to\mathfrak E)`$ consists of the maps `X : ℝ → FEConfig` with `ContinuousOn X I`.

### Smooth solutions

As in the other guides, a *smooth solution* on $`[0,T]\times\mathbb R^2`$ is one in the sense of Definition 4.1 (`IsSmoothSolution`, in [`../Conservation/Defs.lean`](../Conservation/Defs.lean)). This is more than smoothness: $`(A,\phi)`$ is smooth on $`[0,T]\times\mathbb R^2`$ and solves (CSS) for $`0 \lt t \lt T`$, the covariant energies of all orders are bounded uniformly in $`t`$, the path $`t \mapsto (A_x,\phi)(t)`$ is continuous for $`\mathrm{dist}_{\mathfrak E}`$, and $`A_t`$ and $`\nabla A_x`$ belong to $`C^\infty_tH^\infty_x`$.

### Solutions in $`C_t(I\to\mathfrak E)`$

The paper does not say in which sense a path in $`\mathfrak E`$ solves (CSS-DT). We use the sense of distributions, in the following form.

> <a id="st-1-1p"></a>**Definition 1.1′ (Solutions of (CSS-DT)).** Let $`I \subseteq \mathbb R`$ be an interval. A path $`(A,\phi) \in C_t(I\to\mathfrak E)`$ is a *solution of (CSS-DT) on* $`I`$ if for all $`\psi \in C^\infty_c(\mathbb R^2)`$ and all $`t`$ in the interior of $`I`$
>
> ```math
> \begin{align*}
> \frac{d}{dt}\int_{\mathbb R^2}\phi\,\psi\,dx &= i\int_{\mathbb R^2} -\partial^j\psi\,\mathbf D_j\phi - iA^j\mathbf D_j\phi\,\psi + \bigl(\partial^jA_j + \tfrac\lambda2(1-|\phi|^2)\bigr)\phi\,\psi\,dx\,,\\
> \frac{d}{dt}\int_{\mathbb R^2}A_j\,\psi\,dx &= \int_{\mathbb R^2} -\partial^\ell\psi\,\partial_\ell A_j + \Bigl(\Re(\overline{\vphantom{A}\phi}\,\mathbf D_j\phi) + \partial_j\boxed{\scriptstyle\mathrm{G}} - \varepsilon_{jk}\bigl(\Im(\overline{\vphantom{A}\phi}\,\mathbf D^k\phi) + \Re(\overline{\vphantom{A}\phi}\,\mathbf D^k\phi) + \partial^k\boxed{\scriptstyle\mathrm{G}}\bigr)\Bigr)\psi\,dx\,.
> \end{align*}
> ```
>
> Every smooth solution of (CSS) in DeTurck gauge on $`[0,T]\times\mathbb R^2`$ is a solution on $`[0,T]`$ in this sense.

*Lean proof.* [`../Basic.lean`](../Basic.lean) and [`WeakForm.lean`](WeakForm.lean).

- (a) The definition is `IsSolutionDT`; the right sides are `FEConfig.schrPair` and `FEConfig.heatPair`.
- (b) The last statement is `IsSmoothSolution.isSolutionDT`. It also confirms the signs in the definition. ∎

All products in these integrals are locally integrable, since $`\phi \in L^p_{\mathrm{loc}}`$ for every $`p \lt \infty`$. For a path in $`C_t(I\to\mathfrak E)`$ both right sides are continuous in $`t`$, and hence this formulation is equivalent to the equation in the sense of distributions on the interior of $`I\times\mathbb R^2`$. These two remarks are not formalised.

<a id="sec-gwp"></a>

## 3. Global well-posedness

> <a id="st-1-2"></a>**Theorem 1.2 (Global well-posedness).** Let $`\lambda \gt 0`$.
>
> - (1) (Existence). For every $`X^{\mathrm{in}} \in \mathfrak E_{\mathrm{df}}`$ there is a solution $`X \in C_t([0,\infty)\to\mathfrak E)`$ of (CSS-DT) with $`X(0) = X^{\mathrm{in}}`$.
>
> - (2) (Unconditional uniqueness). If $`X, X' \in C_t([0,\infty)\to\mathfrak E)`$ are solutions with $`X(0) = X'(0) \in \mathfrak E_{\mathrm{df}}`$, then $`X(t) = X'(t)`$ for all $`t \ge 0`$.
>
> - (3) (Continuous dependence). For every $`T \gt 0`$ the data-to-solution map $`\mathfrak E_{\mathrm{df}} \to C_t([0,T]\to\mathfrak E)`$ is continuous, for the topology of uniform convergence on $`[0,T]`$.
>
> - (4) (Conservation laws). If $`X`$ is a solution with $`X(0) \in \mathfrak E_{\mathrm{df}}`$, then for all $`t \ge 0`$
>
>   ```math
>   \mathcal E_{\mathrm{AH}}[X(t)] = \mathcal E_{\mathrm{AH}}[X(0)]\,, \qquad \deg[X(t)] = \deg[X(0)]\,.
>   ```

*Lean proof.* [`../../Solution.lean`](../../Solution.lean). `global_wellposedness`. The same statement, with all definitions it uses and without the proof, is in [`../../Challenge.lean`](../../Challenge.lean). These definitions are repeated from the library; `Solution.lean` shows that the two versions agree. The parts are put together in `global_wellposedness_main`, in [`../Conclusion/Main.lean`](../Conclusion/Main.lean).

- (1) `exists_solutionDT`, in [`../Conclusion/DeTurck.lean`](../Conclusion/DeTurck.lean), which also gives the solution as a limit of smooth solutions (Theorem 11.1).
- (2) `unconditional_uniqueness_global`, in [`../Difference/Uniqueness.lean`](../Difference/Uniqueness.lean) (Theorem 10.8). The data need not be in Coulomb gauge.
- (3) `solutionDT_continuous`, in [`../Conclusion/DeTurck.lean`](../Conclusion/DeTurck.lean) (Theorem 11.1).
- (4) `solutionDT_conserved`, in [`../Conclusion/DeTurck.lean`](../Conclusion/DeTurck.lean). ∎

The Lean statement was fixed on 23 December 2026, before the proof was written, and has not been changed since; see [`MANIFEST.md`](MANIFEST.md). It is the following.

```lean
theorem global_wellposedness {lam : ℝ} (hlam : 0 < lam) :
    -- existence
    (∀ X₀ : FEConfig, X₀.IsCoulomb →
      ∃ X : ℝ → FEConfig, IsSolutionDT lam (Ici 0) X ∧ (X 0).Equiv X₀) ∧
    -- unconditional uniqueness
    (∀ X X' : ℝ → FEConfig, IsSolutionDT lam (Ici 0) X → IsSolutionDT lam (Ici 0) X' →
      (X 0).IsCoulomb → (X 0).Equiv (X' 0) → ∀ t ≥ 0, (X t).Equiv (X' t)) ∧
    -- continuity of the data-to-solution map S
    (∀ S : FEConfig → ℝ → FEConfig,
      (∀ X₀ : FEConfig, X₀.IsCoulomb → IsSolutionDT lam (Ici 0) (S X₀) ∧ (S X₀ 0).Equiv X₀) →
      ∀ T > 0, ∀ X₀ : FEConfig, X₀.IsCoulomb →
        TendstoUniformlyOn S (S X₀) (𝓝[{Y | Y.IsCoulomb}] X₀) (Icc 0 T)) ∧
    -- conservation of the abelian Higgs energy and of the topological degree
    (∀ X : ℝ → FEConfig, IsSolutionDT lam (Ici 0) X → (X 0).IsCoulomb → ∀ t ≥ 0,
      (X t).higgsEnergy lam = (X 0).higgsEnergy lam ∧ (X t).degree = (X 0).degree)
```

The conservation laws follow from Theorem 11.1, by which rough solutions are limits of smooth solutions, and from the following lemma.

> <a id="st-1-2p"></a>**Lemma 1.2′ (Conservation laws for limits of smooth solutions).** Let $`\lambda \ge 0`$, and let $`X^{[n]}`$ be smooth solutions of (CSS) on $`[0,T]\times\mathbb R^2`$, in any gauge. Suppose that $`\mathrm{dist}_{\mathfrak E}(X^{[n]}(t),X(t)) \to 0`$ for every $`t \in [0,T]`$. Then $`\mathcal E_{\mathrm{AH}}[X(t)] = \mathcal E_{\mathrm{AH}}[X(0)]`$ and $`\deg[X(t)] = \deg[X(0)]`$ for all $`t \in [0,T]`$.

*Lean proof.* [`Conservation.lean`](Conservation.lean).

- (a) `conservation_of_limit`. ∎

<a id="sec-changes"></a>

## 4. Differences from the paper

- (a) **Solutions.** The notion of a solution in $`C_t(I\to\mathfrak E)`$ is not defined in the paper. Definition 1.1′ is our reading.
- (b) **Initial data and uniqueness.** Equalities in $`\mathfrak E`$, such as $`X(0) = X^{\mathrm{in}}`$, hold almost everywhere in $`x`$.
- (c) **Not formalised.** The Bogomoln'yi identity, Theorem 1.3, Corollary 1.4 and the remarks of the introduction are not formalised. Theorem 1.3 is taken from an earlier paper, *Convergence of the self-dual abelian Higgs gradient flow*, and Corollary 1.4 depends on it. Nothing else in this project uses these statements.
