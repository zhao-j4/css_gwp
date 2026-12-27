/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Linfty.Algebra

/-!
Excerpt of the file `TauCeti/Analysis/Fourier/L2Multiplier/Basic.lean` of the library Tau Ceti
(https://github.com/TauCetiProject/TauCeti, tag `v4.37.0-rc2`, commit `36c3a6a1a733`).
This file was changed: only the declarations needed in `strichartz/Classical.lean` are kept.
-/

public section

noncomputable section

open scoped ENNReal FourierTransform ComplexInnerProductSpace SchwartzMap InnerProduct Topology
  Convolution
open FourierTransform ContinuousLinearMap Filter

namespace MeasureTheory.Lp

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

variable (F) in
/-- The **Fourier multiplier** on `L²(E, F)` with symbol `m ∈ L^∞(E)`: the bounded operator
`f ↦ 𝓕⁻ (m • 𝓕 f)`, where `𝓕` is the Fourier transform on `L²`. -/
def fourierMultiplierCLM (m : Lp ℂ ∞ (volume : Measure E)) :
    Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E) :=
  fourierInvCLM ℂ (Lp F 2 (volume : Measure E)) ∘L
    (lsmul ℂ ℂ : ℂ →L[ℂ] F →L[ℂ] F).holderL volume ∞ 2 2 m ∘L
      fourierCLM ℂ (Lp F 2 (volume : Measure E))

variable (m m₁ m₂ : Lp ℂ ∞ (volume : Measure E)) (f : Lp F 2 (volume : Measure E))

theorem fourierMultiplierCLM_apply :
    fourierMultiplierCLM F m f = 𝓕⁻ (m • 𝓕 f : Lp F 2 (volume : Measure E)) := by
  rw [fourierMultiplierCLM, comp_apply, comp_apply, fourierCLM_apply, fourierInvCLM_apply]
  refine congrArg 𝓕⁻ (Lp.ext ?_)
  filter_upwards [(lsmul ℂ ℂ : ℂ →L[ℂ] F →L[ℂ] F).coeFn_holder (r := 2) m (𝓕 f),
    coeFn_lpSMul (r := 2) m (𝓕 f)] with x h₁ h₂
  simp [h₁, h₂]

/-- On the Fourier side, the multiplier with symbol `m` is multiplication by `m`. -/
@[simp]
theorem fourier_fourierMultiplierCLM :
    𝓕 (fourierMultiplierCLM F m f) = (m • 𝓕 f : Lp F 2 (volume : Measure E)) := by
  rw [fourierMultiplierCLM_apply, fourier_fourierInv_eq]

/-- For a bounded symbol given by a function `m`, the Fourier transform of `T_m f` is
`ξ ↦ m ξ • 𝓕 f ξ` almost everywhere. -/
theorem coeFn_fourier_fourierMultiplierCLM_toLp {m : E → ℂ} (hm : MemLp m ∞ volume) :
    𝓕 (fourierMultiplierCLM F (hm.toLp m) f) =ᵐ[volume] fun ξ ↦ m ξ • 𝓕 f ξ := by
  rw [fourier_fourierMultiplierCLM]
  filter_upwards [coeFn_lpSMul (r := 2) (hm.toLp m) (𝓕 f), hm.coeFn_toLp] with ξ h₁ h₂
  rw [h₁, Pi.smul_apply', h₂]

variable {m} in
/-- A bounded operator on `L²` is the multiplier with symbol `m` if and only if it acts as
multiplication by `m` on the Fourier side. -/
theorem eq_fourierMultiplierCLM_iff
    {T : Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E)} :
    T = fourierMultiplierCLM F m ↔ ∀ f, 𝓕 (T f) = (m • 𝓕 f : Lp F 2 (volume : Measure E)) := by
  refine ⟨fun h f ↦ h ▸ fourier_fourierMultiplierCLM m f, fun h ↦ ?_⟩
  ext1 f
  exact (fourierTransformₗᵢ E F).injective ((h f).trans (fourier_fourierMultiplierCLM m f).symm)

/-- The multiplier with symbol `m` changes the `L²` norm by at most the factor `‖m‖_∞`. -/
theorem norm_fourierMultiplierCLM_apply_le : ‖fourierMultiplierCLM F m f‖ ≤ ‖m‖ * ‖f‖ := by
  rw [← norm_fourier_eq, fourier_fourierMultiplierCLM, ← norm_fourier_eq f]
  exact Lp.norm_smul_le m (𝓕 f)

/-- **Plancherel bound** for Fourier multipliers: `‖T_m‖ ≤ ‖m‖_∞`. -/
theorem norm_fourierMultiplierCLM_le : ‖fourierMultiplierCLM (E := E) F m‖ ≤ ‖m‖ :=
  opNorm_le_bound _ (norm_nonneg m) (norm_fourierMultiplierCLM_apply_le m)

/-! ### Dependence on the symbol -/

variable {m} in
/-- A multiplier whose symbol is almost everywhere the constant `c` is multiplication by `c`. -/
theorem fourierMultiplierCLM_of_ae_eq_const {c : ℂ} (hm : m =ᵐ[volume] fun _ ↦ c) :
    fourierMultiplierCLM F m = c • ContinuousLinearMap.id ℂ (Lp F 2 (volume : Measure E)) := by
  ext1 f
  have : (m • 𝓕 f : Lp F 2 (volume : Measure E)) = c • 𝓕 f := by
    apply Lp.ext
    filter_upwards [coeFn_lpSMul (r := 2) m (𝓕 f), Lp.coeFn_smul c (𝓕 f), hm] with x h₁ h₂ h₃
    simp [h₁, h₂, h₃]
  simp [fourierMultiplierCLM_apply, this]

/-- The composition of two multipliers is the multiplier with the product symbol. -/
theorem fourierMultiplierCLM_compL_fourierMultiplierCLM :
    fourierMultiplierCLM F m₁ ∘L fourierMultiplierCLM F m₂ =
      fourierMultiplierCLM F (m₁ • m₂ : Lp ℂ ∞ (volume : Measure E)) := by
  refine eq_fourierMultiplierCLM_iff.2 fun f ↦ Lp.ext ?_
  simp only [comp_apply, fourier_fourierMultiplierCLM]
  filter_upwards [coeFn_lpSMul (r := 2) m₁ (m₂ • 𝓕 f : Lp F 2 (volume : Measure E)),
    coeFn_lpSMul (r := 2) m₂ (𝓕 f),
    coeFn_lpSMul (r := 2) (m₁ • m₂ : Lp ℂ ∞ (volume : Measure E)) (𝓕 f),
    coeFn_lpSMul (r := ∞) m₁ m₂] with x h₁ h₂ h₃ h₄
  -- With the `L^∞` algebra instances in scope, `smul_eq_mul` would rewrite
  -- the Hölder product `m₁ • m₂` to `m₁ * m₂`, so `h₃` and `h₄` would no longer match.
  simp [h₁, h₂, h₃, h₄, smul_smul, -smul_eq_mul]

/-- The adjoint of the multiplier with symbol `m` is the multiplier with the complex conjugate
symbol `star m`. In particular a real symbol gives a self-adjoint multiplier. -/
theorem adjoint_fourierMultiplierCLM :
    (fourierMultiplierCLM (E := E) F m)† = fourierMultiplierCLM F (star m) := by
  refine ((eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  rw [← inner_fourier_eq, fourier_fourierMultiplierCLM, ← inner_fourier_eq f,
    fourier_fourierMultiplierCLM, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lpSMul (r := 2) (star m) (𝓕 f), coeFn_lpSMul (r := 2) m (𝓕 g),
    Lp.coeFn_star m] with x h₁ h₂ h₃
  simp [h₁, h₂, h₃, inner_smul_left, inner_smul_right]

/-! ### Comparison with multipliers on Schwartz functions and tempered distributions -/

variable {g : E → ℂ}

/-- On Schwartz functions, the `L²` multiplier with a bounded symbol `g` of temperate growth is
the Schwartz-space multiplier `SchwartzMap.fourierMultiplierCLM F g`. -/
theorem _root_.SchwartzMap.toLp_fourierMultiplierCLM_eq (hg : g.HasTemperateGrowth)
    (hg' : MemLp g ∞) (f : 𝓢(E, F)) :
    fourierMultiplierCLM F (hg'.toLp g) (f.toLp 2) =
      (SchwartzMap.fourierMultiplierCLM F g f).toLp 2 := by
  have : (hg'.toLp g • 𝓕 (f.toLp 2) : Lp F 2 (volume : Measure E)) =
      (SchwartzMap.smulLeftCLM F g (𝓕 f)).toLp 2 := by
    apply Lp.ext
    filter_upwards [coeFn_lpSMul (r := 2) (hg'.toLp g) (𝓕 (f.toLp 2)), hg'.coeFn_toLp,
      (𝓕 f).coeFn_toLp two_ne_zero,
      (SchwartzMap.smulLeftCLM F g (𝓕 f)).coeFn_toLp two_ne_zero] with x h₁ h₂ h₃ h₄
    rw [SchwartzMap.toLp_fourier_eq] at h₁
    simp [h₁, h₂, h₃, h₄, SchwartzMap.smulLeftCLM_apply_apply hg]
  rw [fourierMultiplierCLM_apply, this, SchwartzMap.toLp_fourierInv_eq,
    SchwartzMap.fourierMultiplierCLM_apply]

/-! ### Schwartz symbols and convolution kernels -/

/-- The `L²` form of `SchwartzMap.fourierMultiplierCLM_apply_eq_integral`, before extending to
all of `L²` by density. -/
private theorem coeFn_fourierMultiplierCLM_toLp_toLp (σ : 𝓢(E, ℂ)) (φ : 𝓢(E, F)) :
    fourierMultiplierCLM F (σ.toLp ∞) (φ.toLp 2) =ᵐ[volume] fun x ↦ ∫ y, 𝓕⁻ σ (x - y) • φ y := by
  -- `σ.toLp ∞` is by definition the symbol `(σ.memLp ∞ _).toLp σ` of the comparison theorem.
  have h : fourierMultiplierCLM F (σ.toLp ∞) (φ.toLp 2) =
      (SchwartzMap.fourierMultiplierCLM F σ φ).toLp 2 :=
    SchwartzMap.toLp_fourierMultiplierCLM_eq σ.hasTemperateGrowth (σ.memLp ∞ ENNReal.top_ne_zero) φ
  rw [h]
  filter_upwards [SchwartzMap.coeFn_toLp (SchwartzMap.fourierMultiplierCLM F σ φ) two_ne_zero]
    with x hx
  rw [hx, SchwartzMap.fourierMultiplierCLM_apply_eq_integral]

/-- The `L²` multiplier with a Schwartz symbol `σ` is convolution with the Schwartz kernel
`𝓕⁻ σ`: for every `f ∈ L²`, `T_σ f x = ∫ 𝓕⁻ σ (x - y) • f y` for almost every `x`. The
integral converges for every `x`, since `y ↦ 𝓕⁻ σ (x - y)` lies in `L²`.

With `k x y = 𝓕⁻ σ (x - y) • id`, this is the kernel representation of `T_σ` that the
Calderón–Zygmund theorems take as hypothesis, valid at almost every point and not only off the
support of `f`. -/
theorem _root_.SchwartzMap.coeFn_fourierMultiplierCLM_toLp (σ : 𝓢(E, ℂ))
    (f : Lp F 2 (volume : Measure E)) :
    fourierMultiplierCLM F (σ.toLp ∞) f =ᵐ[volume] fun x ↦ ∫ y, 𝓕⁻ σ (x - y) • f y := by
  have hK : ∀ x, MemLp (fun y ↦ 𝓕⁻ σ (x - y)) 2 volume := fun x ↦
    ((𝓕⁻ σ).memLp 2 two_ne_zero volume).comp_measurePreserving (volume.measurePreserving_sub_left x)
  -- Approximate `f` by Schwartz functions `u n`; along a subsequence `T_σ (u n) → T_σ f` almost
  -- everywhere, while the kernel integrals converge at every point.
  obtain ⟨u, hu⟩ : ∃ u : ℕ → 𝓢(E, F), Tendsto (fun n ↦ (u n).toLp 2) atTop (𝓝 f) := by
    have := (SchwartzMap.denseRange_toLpCLM (E := E) (F := F) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top).closure_range ▸ Set.mem_univ f
    obtain ⟨v, hv, hvf⟩ := mem_closure_iff_seq_limit.1 this
    choose u hu using hv
    refine ⟨u, ?_⟩
    convert hvf using 2 with n
    exact hu n
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((fourierMultiplierCLM F (σ.toLp ∞)).continuous.tendsto f).comp hu)).exists_seq_tendsto_ae
  have hsch : ∀ᵐ x ∂(volume : Measure E), ∀ n : ℕ,
      fourierMultiplierCLM F (σ.toLp ∞) ((u n).toLp 2) x =
        ∫ y, 𝓕⁻ σ (x - y) • ((u n).toLp 2 : E → F) y := by
    refine ae_all_iff.2 fun n ↦ ?_
    filter_upwards [coeFn_fourierMultiplierCLM_toLp_toLp σ (u n)] with x hx
    rw [hx]
    refine integral_congr_ae ?_
    filter_upwards [SchwartzMap.coeFn_toLp (u n) two_ne_zero] with y hy
    rw [hy]
  filter_upwards [hae, hsch] with x hx hxs
  refine tendsto_nhds_unique hx ?_
  -- Pairing with `y ↦ 𝓕⁻ σ (x - y) ∈ L²` is continuous on `L²`.
  have hpair : ∀ g : Lp F 2 (volume : Measure E), (lsmul ℂ ℂ).lpPairing volume 2 2
      ((hK x).toLp _) g = ∫ y, 𝓕⁻ σ (x - y) • g y := fun g ↦ by
    rw [lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [(hK x).coeFn_toLp] with y hy
    rw [lsmul_apply, hy]
  simp only [Function.comp_apply, hxs, ← hpair]
  exact ((((lsmul ℂ ℂ).lpPairing volume 2 2 ((hK x).toLp _)).continuous.tendsto f).comp hu).comp
    hns.tendsto_atTop

/-- If the symbols `m i` are eventually bounded in `L^∞` uniformly in `i` along a countably
generated filter `l` and converge to `m₀` almost everywhere along `l`, then
`T_{m i} f → T_{m₀} f` in `L²` along `l` for every `f ∈ L²`. -/
theorem tendsto_fourierMultiplierCLM_apply {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {m : ι → Lp ℂ ∞ (volume : Measure E)} {m₀ : Lp ℂ ∞ (volume : Measure E)} {C : ℝ}
    (hC : ∀ᶠ i in l, ‖m i‖ ≤ C) (hm : ∀ᵐ ξ, Tendsto (fun i ↦ m i ξ) l (𝓝 (m₀ ξ)))
    (f : Lp F 2 (volume : Measure E)) :
    Tendsto (fun i ↦ fourierMultiplierCLM F (m i) f) l (𝓝 (fourierMultiplierCLM F m₀ f)) := by
  -- Reduce to sequences `s n → l`, so that the almost-everywhere statements below range over a
  -- countable index set.
  refine tendsto_iff_seq_tendsto.2 fun s hs ↦ ?_
  replace hC := hs.eventually hC
  replace hm := hm.mono fun ξ hξ ↦ hξ.comp hs
  simp only [Function.comp_def, fourierMultiplierCLM_apply] at hm ⊢
  refine ((fourierInvCLM ℂ (Lp F 2 (volume : Measure E))).continuous.tendsto _).comp ?_
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hmb : ∀ g : Lp ℂ ∞ (volume : Measure E), ∀ᵐ ξ, ‖g ξ‖ₑ ≤ ‖g‖ₑ := fun g ↦ by
    rw [Lp.eNorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable g)]
    exact ae_le_eLpNormEssSup
  -- Dominated convergence on the Fourier side, with dominating function `‖𝓕 f‖`.
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (by simp)
    (Eventually.of_forall fun n ↦ Lp.aestronglyMeasurable _) (Lp.memLp (𝓕 f))
    (C := C.toNNReal + ‖m₀‖₊) (hC.mono fun n hn ↦ ?_) ?_
  · filter_upwards [coeFn_lpSMul (r := 2) (m (s n)) (𝓕 f), coeFn_lpSMul (r := 2) m₀ (𝓕 f),
      hmb (m (s n)), hmb m₀] with ξ h₁ h₂ h₃ h₄
    rw [h₁, h₂, Pi.smul_apply', Pi.smul_apply', ← sub_smul, eNorm_smul, ENNReal.coe_add,
      ← eNorm_eq_nnNorm]
    gcongr
    exact eNorm_sub_le.trans (add_le_add (h₃.trans ((ofReal_norm (m (s n))).symm.trans_le
      (ENNReal.ofReal_le_ofReal hn))) h₄)
  · filter_upwards [ae_all_iff.2 fun n ↦ coeFn_lpSMul (r := 2) (m (s n)) (𝓕 f),
      coeFn_lpSMul (r := 2) m₀ (𝓕 f), hm] with ξ h₁ h₂ h₃
    simp only [h₁, h₂, Pi.smul_apply']
    exact h₃.smul_const _

end MeasureTheory.Lp

/-! ### Convolution with an integrable kernel -/

namespace TauCeti

open MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {k : E → ℝ}

end TauCeti
