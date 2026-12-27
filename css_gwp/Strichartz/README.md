# Section 8 in Lean: a guide to the formalisation

This folder contains a Lean 4 formalisation of Section 8 of *The Cauchy problem for Manton's Chern-Simons-Schrödinger equation*: the low-high commutator estimate (Lemma 8.2), the energy and Strichartz estimates for the linear paradifferential equation (Proposition 8.1), and the Strichartz estimate on short time-scales (Lemma 8.4). Every statement has a complete proof. The classical Strichartz estimate (Lemma 8.3), which the paper cites, is proved from the library Tau Ceti, whose relevant part is copied into the project; see Section [4](#sec-classical). The differences from the paper are listed in Section [6](#sec-differences).

**Contents**

1. [How to use this folder](#sec-1)
2. [Setting](#sec-setting)
3. [The energy estimate](#sec-energy)
4. [The classical Strichartz estimate](#sec-classical)
5. [The Strichartz estimate](#sec-strichartz)
6. [Differences from the paper](#sec-differences)

<a id="sec-1"></a>

## 1. How to use this folder

**Files.** All links are relative to the folder `css_gwp/Strichartz`, which contains this document. The other parts of the paper have their own folders and guides: Section 1 is in [`../Introduction/README.md`](../Introduction/README.md), Section 2 in [`../Magnetic/README.md`](../Magnetic/README.md), Section 3 in [`../Caloric/README.md`](../Caloric/README.md), Section 4 in [`../Continuation/README.md`](../Continuation/README.md), Section 5 in [`../Paradifferential/README.md`](../Paradifferential/README.md), Section 6 in [`../Tension/README.md`](../Tension/README.md), Section 7 in [`../Gauge/README.md`](../Gauge/README.md), Appendix A in [`../Conservation/README.md`](../Conservation/README.md), Appendix B in [`../Configurations/README.md`](../Configurations/README.md) and Appendix C in [`../Picard/README.md`](../Picard/README.md).

| In the paper | Subject | Lean file |
| :-- | :-- | :-- |
| (Paralin), notation | operator, control parameter, norms | [`Defs.lean`](Defs.lean) |
| (8.4) | commutator identity | [`Commutator.lean`](Commutator.lean) |
| Lemma 8.2, (8.3) | low-high commutator estimate | [`LowHigh.lean`](LowHigh.lean) |
| (8.1) | energy estimate | [`Energy.lean`](Energy.lean) |
| after (8.1) | Gronwall's inequality | [`Gronwall.lean`](Gronwall.lean) |
| Lemma 8.3 | classical Strichartz estimate | [`Classical.lean`](Classical.lean) |
| Lemma 8.4, (8.5) | short time-scales | [`ShortTime.lean`](ShortTime.lean) |
| (8.2) | Strichartz estimate | [`Strichartz.lean`](Strichartz.lean) |

Primed numbers mark statements that are not numbered in the paper or are not in it.

**Checking the proofs.** Run `lake build` in the main folder of the repository. This compiles every file of the project; the root of this part is [`css_gwp/Strichartz.lean`](../Strichartz.lean). The versions of Lean and Mathlib are fixed in `lean-toolchain` and `lakefile.toml`. All results of this folder live in the namespace `Magnetic`. The files contain no `sorry`, and the only axioms are the three standard ones of Mathlib (`propext`, `Classical.choice`, `Quot.sound`); to confirm this for a given theorem, write for example `#print axioms Magnetic.para_strichartz` in a file that imports `css_gwp.Strichartz`.

<a id="sec-setting"></a>

## 2. Setting

Throughout, $`\lambda\gt 0`$, $`T,\underline s\gt 0`$, and $`(A,\phi)`$ is a smooth solution of (dP-CSS) on $`[0,T]\times\mathbb R^2\times[0,\underline s]`$ in the sense of Definition 5.1 (`IsSmoothDP`, in [`../Paradifferential/Defs.lean`](../Paradifferential/Defs.lean)). The heat-time $`s\in(0,\underline s]`$ is fixed, and $`\mathbf D_\mu = \partial_\mu - iA_\mu(s)`$.

> <a id="st-8-0p"></a>**Definition 8.0′ (Notation).** For $`u:[0,T]\times\mathbb R^2\to\mathbb C`$ and $`n\in\mathbb N_0`$,
>
> - (a) $`\mathsf P u = (i\mathbf D_t + \mathbf D^j\mathbf D_j)u`$ is the operator of the linear paradifferential equation (Paralin), so that $`\mathsf P u = \mathsf N`$ is the equation;
> - (b) $`\mathcal C^\sharp(t,s) = \|\overline{\boxed{\scriptstyle\mathrm{G}}}(t)\|_{L^\infty_x} + \|\phi(t,s)\|_{L^\infty_x}^2 + \underline s^{-1}`$ is the control parameter;
> - (c) $`\|(s^{\frac12}\mathbf D)^{(n)}u\|_{L^2_x} = s^{\frac n2}\sum_{|J|=n}\|\mathbf D_Ju\|_{L^2_x}`$ and $`\|(s^{\frac12}\mathbf D)^{(\le n)}u\|_{L^2_x} = \sum_{m\le n}\|(s^{\frac12}\mathbf D)^{(m)}u\|_{L^2_x}`$, where $`J`$ runs over the words in $`\{1,2\}`$;
> - (d) $`(p,q)`$ is *admissible* if $`2\le p,q\le\infty`$, $`\frac2p+\frac2q=1`$ and $`(p,q)\ne(2,\infty)`$.

*Lean proof.* [`Defs.lean`](Defs.lean).

- (a) `paraOp`, used with the connection `A.atS s` at heat-time $`s`$.
- (b) `cSharp`.
- (c) `scaledNorm` and `scaledNormLe`. In the energy estimate (8.1) the square of the first norm is replaced by `paraEnergy`, which is $`s^n\sum_{|J|=n}\|\mathbf D_Ju\|_{L^2_x}^2`$. The two are equivalent, with constants depending on $`n`$.
- (d) `IsAdmissible`. The norm of $`L^p_tL^q_x`$ is `mixedNorm`. ∎

**Solutions.** The paper does not fix the regularity of the solution $`u`$ of (Paralin). Here $`u\in C^\infty_tH^\infty_x([0,T]\times\mathbb R^2)`$ (`HinfPath`, in [`../Picard/Defs.lean`](../Picard/Defs.lean)), and $`\mathsf N`$ is defined as $`\mathsf P u`$, so that every such $`u`$ is a solution. The identity (8.4) and Lemma 8.2 only need $`u`$ to be smooth on $`(0,T)\times\mathbb R^2`$.

<a id="sec-energy"></a>

## 3. The energy estimate

> <a id="st-8-2p"></a>**Lemma 8.2′ (Commutator identity).** Let $`J`$ be a word of length $`n+1`$ in $`\{1,2\}`$. There are constants $`c_{KLj}`$ and $`d_{KL}`$, depending only on $`J`$, such that for all smooth $`A`$ and $`u`$ on $`(0,T)\times\mathbb R^2`$
>
> ```math
> [\mathsf P,\mathbf D_J]u = \sum_{|K|+|L|=n}\sum_{j=1,2}c_{KLj}\,\partial_KF_{tj}\,\mathbf D_Lu + \sum_{|K|+|L|=n+1}d_{KL}\,\partial_KF_{12}\,\mathbf D_Lu\,. \tag{8.4}
> ```

*Lean proof.* [`Commutator.lean`](Commutator.lean). `low_high_commutator`. The proof is the induction of the paper. ∎

> <a id="st-8-2"></a>**Lemma 8.2 (Low-high paraproduct commutator).** For every $`n\in\mathbb N_0`$ and every smooth $`u`$ on $`(0,T)\times\mathbb R^2`$, for all $`t\in(0,T)`$ and $`s\in(0,\underline s]`$,
>
> ```math
> s^{\frac n2}\sum_{|J|=n}\bigl\| [\mathsf P,\mathbf D_J]u \bigr\|_{L^2_x} \lesssim \mathcal C^\sharp\cdot\bigl\| (s^{\frac12}\mathbf D)^{(\le n)}u \bigr\|_{L^2_x}\,. \tag{8.3}
> ```
>
> The constant depends only on $`\lambda`$ and $`n`$.

*Lean proof.* [`LowHigh.lean`](LowHigh.lean). `low_high_bound`. The two bounds for the curvature, $`s^{\frac{m+1}2}\|\partial_KF_{tj}\|_{L^\infty_x}\lesssim\mathcal C^\sharp`$ and $`s^{\frac m2}\|\partial_KF_{12}\|_{L^\infty_x}\lesssim\mathcal C^\sharp`$ for $`|K|=m`$, are `exists_elec_bound_cSharp` and `exists_mag_bound_cSharp`, in [`LowHigh/Fields.lean`](LowHigh/Fields.lean). They come from Section 6. ∎

For the electric field, Section 6 gives $`s^{\frac{m+1}2}\|\partial_KF_{tj}\|_{L^\infty_x}\lesssim\|\phi\|_{L^\infty_x}\|\overline{\mathbf D\phi}\|_{L^2_x}+\underline s^{-1}`$. To arrive at $`\mathcal C^\sharp`$ one also needs $`\|\overline{\mathbf D\phi}\|_{L^2_x}^2\lesssim\underline s^{-1}`$, which is part of Definition 5.1. The paper does not mention this step.

> <a id="st-8-1a"></a>**Proposition 8.1(a) (Energy estimate).** Let $`n\in\mathbb N_0`$ and $`u\in C^\infty_tH^\infty_x`$. For $`s\in(0,\underline s]`$, the function $`t\mapsto s^n\sum_{|J|=n}\|\mathbf D_Ju(t)\|_{L^2_x}^2`$ is differentiable on $`(0,T)`$, and
>
> ```math
> \Bigl|\frac{d}{dt}\,s^n\sum_{|J|=n}\bigl\| \mathbf D_Ju \bigr\|_{L^2_x}^2\Bigr| \lesssim \bigl\| (s^{\frac12}\mathbf D)^{(n)}u \bigr\|_{L^2_x}\bigl\| (s^{\frac12}\mathbf D)^{(n)}\mathsf N \bigr\|_{L^2_x} + \mathcal C^\sharp\cdot\bigl\| (s^{\frac12}\mathbf D)^{(\le n)}u \bigr\|_{L^2_x}^2\,. \tag{8.1}
> ```
>
> The constant depends only on $`\lambda`$ and $`n`$. No gauge condition is needed.

*Lean proof.* [`Energy.lean`](Energy.lean). `para_energy`. ∎

> <a id="st-8-1p"></a>**Corollary 8.1′ (Integrated energy estimate).** Let $`n\in\mathbb N_0`$ and $`u\in C^\infty_tH^\infty_x`$. There is a constant $`C`$, depending only on $`\lambda`$ and $`n`$, such that for all $`t\in[0,T]`$ and $`s\in(0,\underline s]`$
>
> ```math
> \bigl\| (s^{\frac12}\mathbf D)^{(\le n)}u(t) \bigr\|_{L^2_x} \le C\Bigl(\bigl\| (s^{\frac12}\mathbf D)^{(\le n)}u(0) \bigr\|_{L^2_x} + \int_0^t\bigl\| (s^{\frac12}\mathbf D)^{(\le n)}\mathsf N \bigr\|_{L^2_x}\,dr\Bigr)\exp\Bigl(C\int_0^t\mathcal C^\sharp(r,s)\,dr\Bigr)\,.
> ```

*Lean proof.* [`Gronwall.lean`](Gronwall.lean). `para_gronwall`. The integral of $`\mathcal C^\sharp`$ is finite by `IsSmoothDP.lintegral_cSharp_ne_top`, in [`Gronwall/Control.lean`](Gronwall/Control.lean). ∎

<a id="sec-classical"></a>

## 4. The classical Strichartz estimate

> <a id="st-8-3"></a>**Lemma 8.3.** Let $`(p,q)`$ be admissible. There is a constant $`C`$, depending only on $`p`$ and $`q`$, such that for all $`T\gt 0`$ and $`u\in C^\infty_tH^\infty_x([0,T]\times\mathbb R^2)`$
>
> ```math
> \|u\|_{L^p_tL^q_x([0,T])} \le C\bigl(\|u(0)\|_{L^2_x} + \|(i\partial_t+\Delta)u\|_{L^1_tL^2_x([0,T])}\bigr)\,.
> ```

*Lean proof.* [`Classical.lean`](Classical.lean). `classical_strichartz`. The proof has three steps.

- (a) *Duhamel's formula.* With $`f=(i\partial_t+\Delta)u`$ and the Schrödinger group $`S(t)=e^{it\Delta}`$ on $`L^2_x`$,

  ```math
  u(t) = S(t)u(0) - i\int_0^tS(t-r)f(r)\,dr\,.
  ```

  This is `classical_duhamel`, in [`Classical/Duhamel.lean`](Classical/Duhamel.lean).

- (b) *The dual estimate for the free evolution*, from Tau Ceti: for $`p\lt \infty`$

  ```math
  \Bigl|\int_{\mathbb R}\langle S(t)g,G(t)\rangle_{L^2_x}\,dt\Bigr| \lesssim \|g\|_{L^2_x}\|G\|_{L^{p'}_tL^{q'}_x}\,.
  ```

- (c) *Duality.* The second step is applied to $`g=u(0)`$ and to $`g=S(-r)f(r)`$ for each $`r`$, with $`G(t)=\|u(t)\|_{L^q_x}^{p-q}|u(t)|^{q-2}u(t)`$ at the times with $`\|u(t)\|_{L^q_x}\ge\delta`$ and $`G(t)=0`$ at the other times; then $`\delta\to0`$. This is in [`Classical/Dual.lean`](Classical/Dual.lean) and [`Classical/DualTest.lean`](Classical/DualTest.lean). The pair $`(\infty,2)`$ follows from Duhamel's formula, because $`S(t)`$ is unitary. ∎

**The part taken from Tau Ceti.** [Tau Ceti](https://github.com/TauCetiProject/TauCeti) is a library of formalised mathematics for Lean, published under the Apache 2.0 licence. The folder [`TauCeti`](../../TauCeti/LICENSE) contains an excerpt of its version `v4.37.0-rc2` (commit `36c3a6a1a733`): 51 files with about 6700 lines. The result used here is the estimate in the second step above,

`TauCeti.exists_enorm_integral_inner_schrodingerPropagator_le`,

in [`../../TauCeti/Analysis/PDE/Schrodinger/Strichartz.lean`](../../TauCeti/Analysis/PDE/Schrodinger/Strichartz.lean). The excerpt contains what its proof needs: the dispersive estimate for the Schrödinger group ([`../../TauCeti/Analysis/PDE/Schrodinger/Dispersive.lean`](../../TauCeti/Analysis/PDE/Schrodinger/Dispersive.lean)), the Riesz–Thorin theorem ([`../../TauCeti/MeasureTheory/Integral/RieszThorin.lean`](../../TauCeti/MeasureTheory/Integral/RieszThorin.lean)), the Hardy–Littlewood–Sobolev inequality ([`../../TauCeti/MeasureTheory/Integral/RieszPotential/Basic.lean`](../../TauCeti/MeasureTheory/Integral/RieszPotential/Basic.lean)), and the $`TT^*`$ argument ([`../../TauCeti/Analysis/PDE/Strichartz/TTStar.lean`](../../TauCeti/Analysis/PDE/Strichartz/TTStar.lean)).

It is an excerpt, and not a dependency of the project, for two reasons. That version of Tau Ceti uses a later version of Mathlib than this project, and the files needed import several hundred others. The files keep their names and their copyright notices. The changes, which are also noted in each file, are that declarations that are not needed were deleted, the imports were adapted, and in [`../../TauCeti/Analysis/Fourier/L2Multiplier/Basic.lean`](../../TauCeti/Analysis/Fourier/L2Multiplier/Basic.lean) one lemma name was removed from a call of `simp`.

<a id="sec-strichartz"></a>

## 5. The Strichartz estimate

In this section $`(A,\phi)`$ is in caloric-temporal gauge (C-T) with initial data in Coulomb gauge ($`\underline{\mathrm{Coul}}`$), as in Section 7. With $`\mathbf D=\partial-iA`$,

```math
(i\partial_t+\Delta)u = 2iA^j\mathbf D_ju + \bigl(i\partial^jA_j - A_t - A^jA_j\bigr)u + \mathsf P u\,,
```

which is `paralin_expansion` in [`ShortTime/Expansion.lean`](ShortTime/Expansion.lean).

> <a id="st-8-4"></a>**Lemma 8.4 (Short time-scales).** Let $`(p,q)`$ be admissible and $`T\le T_0`$. For $`s\in(0,\underline s]`$, every interval $`[a,b]\subseteq[0,T]`$ with $`b-a\le s^{\frac12}`$ and every $`u\in C^\infty_tH^\infty_x`$,
>
> ```math
> \|u\|_{L^p_tL^q_x([a,b])} \lesssim \sup_{t\in[a,b]}\bigl\| (s^{\frac12}\mathbf D)^{(\le1)}u(t) \bigr\|_{L^2_x} + \|\mathsf N\|_{L^1_tL^2_x([a,b])}\,. \tag{8.5}
> ```
>
> The constant depends only on $`\lambda`$, $`\underline s`$, $`T_0`$, $`p`$ and $`q`$.

*Lean proof.* [`ShortTime.lean`](ShortTime.lean). `short_time_strichartz`. The estimate of the variable-coefficient terms is in [`ShortTime/Core.lean`](ShortTime/Core.lean); it uses Proposition 7.4. ∎

> <a id="st-8-1b"></a>**Proposition 8.1(b) (Strichartz estimate).** There is a constant $`C`$, depending only on $`\lambda`$, with the following property. Let $`(p,q)`$ be admissible and $`T\le T_0`$. For $`s\in(0,\underline s]`$ and every $`u\in C^\infty_tH^\infty_x`$,
>
> ```math
> s^{\frac1{2p}}\|u\|_{L^p_tL^q_x([0,T])} \lesssim \Bigl(\bigl\| (s^{\frac12}\mathbf D)^{(\le1)}u(0) \bigr\|_{L^2_x} + \bigl\| (s^{\frac12}\mathbf D)^{(\le1)}\mathsf N \bigr\|_{L^1_tL^2_x([0,T])}\Bigr)\exp\Bigl(C\int_0^T\mathcal C^\sharp(t,s)\,dt\Bigr)\,. \tag{8.2}
> ```
>
> The implicit constant depends only on $`\lambda`$, $`\underline s`$, $`T_0`$, $`p`$ and $`q`$.

*Lean proof.* [`Strichartz.lean`](Strichartz.lean). `para_strichartz`. The division of $`[0,T]`$ into intervals of length at most $`s^{\frac12}`$ is in [`Strichartz/Partition.lean`](Strichartz/Partition.lean). ∎

<a id="sec-differences"></a>

## 6. Differences from the paper

- (a) The solution $`u`$ of (Paralin) is in $`C^\infty_tH^\infty_x([0,T]\times\mathbb R^2)`$ at a fixed heat-time $`s`$. The paper does not specify the class. In Section 9, Proposition 8.1 is applied to covariant derivatives of $`\phi(s)`$. That these are in $`C^\infty_tH^\infty_x`$ for $`s\gt 0`$ is not proved here, and has to be shown there.
- (b) The energy estimate (8.1) is proved for the absolute value of the derivative.
- (c) In Lemma 8.4 the interval may be shorter than $`s^{\frac12}`$.
- (d) The dependence of the constants on $`\lambda`$ is stated, and the dependence on $`T`$ is through an upper bound $`T_0`$.
- (e) The range of $`s`$ is $`(0,\underline s]`$. The bound for $`A_t`$ in Section 7 has a logarithm that is not defined at $`s=0`$.
