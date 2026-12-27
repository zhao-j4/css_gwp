module

public import css_gwp.Conclusion.Distributional.Defs
public import css_gwp.Introduction.Topology
public import css_gwp.Caloric.ExtDefs
import css_gwp.Conservation.Defs
import css_gwp.Difference.WeakEnergy.Continuity
import css_gwp.Difference.WeakEnergy.Mollify
import css_gwp.Caloric.CoulombGauge
import css_gwp.Magnetic.Analysis.SobolevScalar.Mollify

/-!
# The right side of the Schrödinger equation as a functional on `H¹ ∩ L^∞`

`FEConfig.testPair lam X P R η dη` is the right side of the Schrödinger equation with electric
potential `P`, tested against a complex function `η` with gradient `dη`, which vanishes outside of
the ball of radius `R`. It is continuous in `(X, P, η, dη)` for the topologies of `𝔈`, `L²`,
`L^∞` and `L²`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- The terms of the Schrödinger equation which carry no derivative of the test function,
localised to the ball of radius `R`. -/
@[expose] noncomputable def FEConfig.testSource (lam : ℝ) (X : FEConfig) (P : Plane → ℝ) (R : ℝ) :
    Plane → ℂ :=
  (closedBall (0 : Plane) R).indicator fun x =>
    -(Complex.I * ∑ j, (X.a j x : ℂ) * X.Dφ j x) +
      ((lam / 2 * (1 - ‖X.φ x‖ ^ 2) + P x : ℝ) : ℂ) * X.φ x

/-- The right side of the Schrödinger equation tested against a complex function `η` with gradient
`dη`. -/
@[expose] noncomputable def FEConfig.testPair (lam : ℝ) (X : FEConfig) (P : Plane → ℝ) (R : ℝ)
    (η : Plane → ℂ) (dη : Fin 2 → Plane → ℂ) : ℂ :=
  (∑ j, ∫ x, -(X.Dφ j x) * dη j x) + ∫ x, X.testSource lam P R x * η x

private theorem weakTest_finite (R : ℝ) :
    IsFiniteMeasure (volume.restrict (closedBall (0 : Plane) R)) :=
  ⟨by simpa using measure_closedBall_lt_top⟩

private theorem weakTest_a (X : FEConfig) (R : ℝ) (j : Fin 2) :
    MemLp (fun x => (X.a j x : ℂ)) 2 (volume.restrict (closedBall (0 : Plane) R)) := by
  have := weakTest_finite R
  exact (((X.memLp_a j).ofReal (K := ℂ)).restrict _).mono_exponent (by norm_num)

private theorem weakTest_charge (lam : ℝ) (X : FEConfig) {P : Plane → ℝ}
    (hP : MemLp P 2 volume) :
    MemLp (fun x => ((lam / 2 * (1 - ‖X.φ x‖ ^ 2) + P x : ℝ) : ℂ)) 2 volume :=
  ((X.memLp_charge.const_mul (lam / 2)).add hP).ofReal

/-- The source term is integrable. -/
theorem FEConfig.integrable_testSource (lam : ℝ) (X : FEConfig) {P : Plane → ℝ}
    (hP : MemLp P 2 volume) (R : ℝ) : Integrable (X.testSource lam P R) := by
  have := weakTest_finite R
  refine (integrable_indicator_iff measurableSet_closedBall).2 ?_
  have h1 : IntegrableOn (fun x => ∑ j, (X.a j x : ℂ) * X.Dφ j x) (closedBall (0 : Plane) R) :=
    integrable_finsetSum _ fun j _ =>
      (weakTest_a X R j).integrable_mul ((X.memLp_Dφ j).restrict _)
  exact (h1.const_mul Complex.I).neg.add
    (((weakTest_charge lam X hP).restrict _).integrable_mul (X.memLp_restrict_φ _
      (isCompact_closedBall _ _)))

/-- On real test functions `testPair` is the right side of the Schrödinger equation. -/
theorem FEConfig.testPair_ofReal (lam : ℝ) (X : FEConfig) {P : Plane → ℝ}
    (hP : MemLp P 2 volume) {R : ℝ} {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : ∀ x, x ∉ closedBall (0 : Plane) R → ψ x = 0) :
    X.testPair lam P R (fun x => (ψ x : ℂ))
        (fun j x => ((fderiv ℝ ψ x (e j) : ℝ) : ℂ)) =
      X.covPair lam ψ + ∫ x, (P x : ℂ) * X.φ x * (ψ x : ℂ) := by
  have hψc : Continuous (fun x => (ψ x : ℂ)) := Complex.continuous_ofReal.comp hψ.continuous
  have hψs : HasCompactSupport (fun x => (ψ x : ℂ)) := SobolevScalar.hasCompactSupport_ofReal hc
  have hψ2 : MemLp (fun x => (ψ x : ℂ)) 2 volume := hψc.memLp_of_hasCompactSupport hψs
  obtain ⟨C, hC⟩ := hψc.bounded_above_of_compact_support hψs
  have hdψ : ∀ j, MemLp (fun x => ((fderiv ℝ ψ x (e j) : ℝ) : ℂ)) 2 volume := fun j =>
    (Complex.continuous_ofReal.comp ((hψ.continuous_fderiv (by simp)).clm_apply
      continuous_const)).memLp_of_hasCompactSupport
      (SobolevScalar.hasCompactSupport_ofReal (hc.fderiv_apply ℝ (e j)))
  have hD : ∀ j, Integrable (fun x => -(X.Dφ j x) * ((fderiv ℝ ψ x (e j) : ℝ) : ℂ)) :=
    fun j => (X.memLp_Dφ j).neg.integrable_mul (hdψ j)
  have hS : Integrable (fun x => X.testSource lam P R x * (ψ x : ℂ)) :=
    (X.integrable_testSource lam hP R).mul_bdd hψc.aestronglyMeasurable
      (Eventually.of_forall hC)
  have hφψ : MemLp (fun x => X.φ x * (ψ x : ℂ)) 2 volume := by
    have hK := X.memLp_restrict_φ _ (isCompact_closedBall (0 : Plane) R)
    have h1 : MemLp ((closedBall (0 : Plane) R).indicator X.φ) 2 volume :=
      (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).2 hK
    have e1 : (fun x => X.φ x * (ψ x : ℂ)) =
        fun x => (closedBall (0 : Plane) R).indicator X.φ x * (ψ x : ℂ) := by
      funext x
      by_cases hx : x ∈ closedBall (0 : Plane) R
      · rw [indicator_of_mem hx]
      · rw [hs x hx]
        simp
    rw [e1]
    refine (h1.norm.const_mul C).mono' (h1.aestronglyMeasurable.mul hψc.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  have hPi : Integrable (fun x => (P x : ℂ) * X.φ x * (ψ x : ℂ)) := by
    refine ((hP.ofReal (K := ℂ)).integrable_mul hφψ).congr (Eventually.of_forall fun x => ?_)
    simp [mul_assoc]
  have hsum := integrable_finsetSum Finset.univ fun j _ => hD j
  have hcov : Integrable (fun x => (∑ j, (-((fderiv ℝ ψ x (e j) : ℝ) : ℂ) * X.Dφ j x -
        Complex.I * (X.a j x : ℂ) * X.Dφ j x * (ψ x : ℂ))) +
      ((lam / 2 * (1 - ‖X.φ x‖ ^ 2) : ℝ) : ℂ) * X.φ x * (ψ x : ℂ)) := by
    refine ((hsum.add hS).sub hPi).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, FEConfig.testSource]
    by_cases hx : x ∈ closedBall (0 : Plane) R
    · rw [indicator_of_mem hx]
      simp only [Fin.sum_univ_two]
      push_cast
      ring
    · rw [indicator_of_notMem hx]
      simp only [hs x hx, Fin.sum_univ_two]
      push_cast
      ring
  unfold FEConfig.testPair FEConfig.covPair
  rw [← integral_finsetSum _ fun j _ => hD j, ← integral_add hsum hS, ← integral_add hcov hPi]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [FEConfig.testSource]
  by_cases hx : x ∈ closedBall (0 : Plane) R
  · rw [indicator_of_mem hx]
    simp only [Fin.sum_univ_two]
    push_cast
    ring
  · rw [indicator_of_notMem hx]
    simp only [hs x hx, Fin.sum_univ_two]
    push_cast
    ring

private theorem weakTest_norm_I (f : Plane → ℂ) (μ : Measure Plane) :
    eLpNorm (fun x => -Complex.I * f x) 1 μ = eLpNorm f 1 μ := by
  refine (eLpNorm_const_smul (-Complex.I) f 1 μ).trans ?_
  rw [eNorm_neg, show ‖Complex.I‖ₑ = 1 by simp [eNorm_eq_nnNorm], one_mul]

/-- The source term depends continuously on the configuration and on the potential, in `L¹`. -/
theorem tendsto_eLpNorm_testSource {ι : Type*} {l : Filter ι} {X : ι → FEConfig} {Y : FEConfig}
    (hX : Tendsto X l (𝓝 Y)) {P : ι → Plane → ℝ} {Q : Plane → ℝ} (hP : ∀ᶠ i in l, MemLp (P i) 2)
    (hQ : MemLp Q 2 volume)
    (hPQ : Tendsto (fun i => eLpNorm (fun x => P i x - Q x) 2 volume) l (𝓝 0))
    (lam R : ℝ) :
    Tendsto (fun i => eLpNorm (fun x => (X i).testSource lam (P i) R x -
      Y.testSource lam Q R x) 1 volume) l (𝓝 0) := by
  have := weakTest_finite R
  set μ : Measure Plane := volume.restrict (closedBall (0 : Plane) R) with hμ
  have hle : ∀ (f : Plane → ℂ) (p : ℝ≥0∞), eLpNorm f p μ ≤ eLpNorm f p volume := fun f p =>
    eLpNorm_mono_measure _ Measure.restrict_le_self
  have zero : ∀ {f g : ι → ℝ≥0∞}, Tendsto g l (𝓝 0) → (∀ᶠ i in l, f i ≤ g i) →
      Tendsto f l (𝓝 0) := fun hg h =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
      (Eventually.of_forall fun _ => zero_le) h
  -- the potentials
  have ha : ∀ j, Tendsto (fun i => eLpNorm (fun x => ((X i).a j x : ℂ) - (Y.a j x : ℂ)) 2 μ) l
      (𝓝 0) := by
    intro j
    have h4 : Tendsto (fun i => eLpNorm (fun x => (X i).a j x - Y.a j x) 4 μ) l (𝓝 0) :=
      zero (FEConfig.tendsto_eLpNorm_a hX j) (Eventually.of_forall fun i =>
        eLpNorm_mono_measure _ Measure.restrict_le_self)
    have h2 := tendsto_eLpNorm_of_exponent_le (p := 2) (q := 4) (μ := μ) (by norm_num) two_ne_zero
      (h := fun i x => (X i).a j x - Y.a j x)
      (Eventually.of_forall fun i =>
        (((X i).memLp_a j).sub (Y.memLp_a j)).aestronglyMeasurable.restrict) h4
    refine h2.congr fun i => ?_
    have hm := (((X i).memLp_a j).sub (Y.memLp_a j)).aestronglyMeasurable.restrict
      (s := closedBall (0 : Plane) R)
    simp only [← Complex.ofReal_sub]
    exact (eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hm) hm
      (Eventually.of_forall fun x => Complex.norm_real _)).symm
  have h1 : ∀ j, Tendsto (fun i => eLpNorm (fun x => ((X i).a j x : ℂ) * (X i).Dφ j x -
      (Y.a j x : ℂ) * Y.Dφ j x) 1 μ) l (𝓝 0) := fun j =>
    tendsto_eLpNorm_mul_sub (p := 2) (q := 2) le_rfl one_le_two (weakTest_a Y R j)
      ((Y.memLp_Dφ j).restrict _)
      (Eventually.of_forall fun i => (weakTest_a (X i) R j).aestronglyMeasurable)
      (Eventually.of_forall fun i => ((X i).memLp_Dφ j).aestronglyMeasurable.restrict) (ha j)
      (zero (FEConfig.tendsto_eLpNorm_Dφ hX j) (Eventually.of_forall fun i => hle _ _))
  -- the charge
  have hc : Tendsto (fun i => eLpNorm (fun x =>
      ((lam / 2 * (1 - ‖(X i).φ x‖ ^ 2) + P i x : ℝ) : ℂ) -
        ((lam / 2 * (1 - ‖Y.φ x‖ ^ 2) + Q x : ℝ) : ℂ)) 2 μ) l (𝓝 0) := by
    have h0 := (ENNReal.Tendsto.const_mul (a := ‖lam / 2‖ₑ) (FEConfig.tendsto_eLpNorm_normSq hX)
      (Or.inr (by simp))).add hPQ
    rw [mul_zero, add_zero] at h0
    refine zero h0 (hP.mono fun i hi => (hle _ _).trans ?_)
    have m1 : MemLp (fun x => ‖(X i).φ x‖ ^ 2 - ‖Y.φ x‖ ^ 2) 2 volume := by
      refine (Y.memLp_charge.sub (X i).memLp_charge).ae_eq (Eventually.of_forall fun x => ?_)
      simp only [Pi.sub_apply]
      ring
    have m2 := hi.sub hQ
    have e1 : (fun x => ((lam / 2 * (1 - ‖(X i).φ x‖ ^ 2) + P i x : ℝ) : ℂ) -
        ((lam / 2 * (1 - ‖Y.φ x‖ ^ 2) + Q x : ℝ) : ℂ)) =
        fun x => ((((-(lam / 2)) • (fun x => ‖(X i).φ x‖ ^ 2 - ‖Y.φ x‖ ^ 2)) +
          (P i - Q)) x : ℂ) := by
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      push_cast
      ring
    have m3 := (m1.const_smul (-(lam / 2))).add m2
    rw [e1, eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable
      m3.aestronglyMeasurable) m3.aestronglyMeasurable
      (Eventually.of_forall fun x => Complex.norm_real _)]
    refine (eLpNorm_add_le one_le_two).trans (le_of_eq ?_)
    rw [eLpNorm_const_smul, eNorm_neg]
    rfl
  have hφm : ∀ Z : FEConfig, MemLp Z.φ 2 μ := fun Z =>
    Z.memLp_restrict_φ _ (isCompact_closedBall _ _)
  have hφ : Tendsto (fun i => eLpNorm (fun x => (X i).φ x - Y.φ x) 2 μ) l (𝓝 0) := by
    have h4 := FEConfig.tendsto_eLpNorm_φ (s := closedBall (0 : Plane) R) hX
      measure_closedBall_lt_top.ne
    exact tendsto_eLpNorm_of_exponent_le (p := 2) (q := 4) (μ := μ) (by norm_num) two_ne_zero
      (h := fun i x => (X i).φ x - Y.φ x)
      (Eventually.of_forall fun i => ((hφm (X i)).sub (hφm Y)).aestronglyMeasurable) h4
  have h2 := tendsto_eLpNorm_mul_sub (p := 2) (q := 2) (r := 1) le_rfl one_le_two
    ((weakTest_charge lam Y hQ).restrict (closedBall (0 : Plane) R)) (hφm Y)
    (hP.mono fun i hi => (weakTest_charge lam (X i) hi).aestronglyMeasurable.restrict)
    (Eventually.of_forall fun i => (hφm (X i)).aestronglyMeasurable) hc hφ
  -- the sum
  have hsum := ((h1 0).add (h1 1)).add h2
  rw [add_zero, add_zero] at hsum
  refine zero hsum (hP.mono fun i hi => ?_)
  have e1 : (fun x => (X i).testSource lam (P i) R x - Y.testSource lam Q R x) =
      (closedBall (0 : Plane) R).indicator (fun x =>
        -Complex.I * (((X i).a 0 x : ℂ) * (X i).Dφ 0 x - (Y.a 0 x : ℂ) * Y.Dφ 0 x) +
        -Complex.I * (((X i).a 1 x : ℂ) * (X i).Dφ 1 x - (Y.a 1 x : ℂ) * Y.Dφ 1 x) +
        (((lam / 2 * (1 - ‖(X i).φ x‖ ^ 2) + P i x : ℝ) : ℂ) * (X i).φ x -
          ((lam / 2 * (1 - ‖Y.φ x‖ ^ 2) + Q x : ℝ) : ℂ) * Y.φ x)) := by
    funext x
    simp only [FEConfig.testSource]
    by_cases hx : x ∈ closedBall (0 : Plane) R
    · simp only [indicator_of_mem hx, Fin.sum_univ_two]
      ring
    · simp only [indicator_of_notMem hx, sub_zero]
  rw [e1, eLpNorm_indicator_eq_eLpNorm_restrict
    measurableSet_closedBall.nullMeasurableSet]
  refine (eLpNorm_add_le le_rfl).trans (add_le_add ((eLpNorm_add_le le_rfl).trans
    (add_le_add (le_of_eq ?_) (le_of_eq ?_))) le_rfl) <;>
  · exact weakTest_norm_I _ _

private theorem weakTest_tendsto_integral {ι : Type*} {l : Filter ι} {p q : ℝ≥0∞}
    [ENNReal.HolderTriple p q 1] (hq : 1 ≤ q) {a b : ι → Plane → ℂ} {a₀ b₀ : Plane → ℂ}
    (ha₀ : MemLp a₀ p volume) (hb₀ : MemLp b₀ q volume) (ham : ∀ᶠ i in l, MemLp (a i) p volume)
    (hbm : ∀ᶠ i in l, MemLp (b i) q volume)
    (ha : Tendsto (fun i => eLpNorm (fun x => a i x - a₀ x) p volume) l (𝓝 0))
    (hb : Tendsto (fun i => eLpNorm (fun x => b i x - b₀ x) q volume) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, a i x * b i x) l (𝓝 (∫ x, a₀ x * b₀ x)) := by
  refine tendsto_integral_of_L1' _ ?_ (tendsto_eLpNorm_mul_sub (p := p) (q := q) (r := 1) le_rfl
    hq ha₀ hb₀ (ham.mono fun i h => h.aestronglyMeasurable)
    (hbm.mono fun i h => h.aestronglyMeasurable) ha hb)
  filter_upwards [ham, hbm] with i h1 h2
  exact h1.integrable_mul h2

/-- `testPair` is continuous for the topologies of `𝔈`, `L²`, `L^∞` and `L²`. -/
theorem tendsto_testPair {ι : Type*} {l : Filter ι} {X : ι → FEConfig} {Y : FEConfig}
    (hX : Tendsto X l (𝓝 Y)) {P : ι → Plane → ℝ} {Q : Plane → ℝ} (hP : ∀ᶠ i in l, MemLp (P i) 2)
    (hQ : MemLp Q 2 volume)
    (hPQ : Tendsto (fun i => eLpNorm (fun x => P i x - Q x) 2 volume) l (𝓝 0))
    {η : ι → Plane → ℂ} {η₀ : Plane → ℂ} (hη : ∀ᶠ i in l, MemLp (η i) ⊤ volume)
    (hη₀ : MemLp η₀ ⊤ volume)
    (hηt : Tendsto (fun i => eLpNorm (fun x => η i x - η₀ x) ⊤ volume) l (𝓝 0))
    {dη : ι → Fin 2 → Plane → ℂ} {dη₀ : Fin 2 → Plane → ℂ}
    (hd : ∀ j, ∀ᶠ i in l, MemLp (dη i j) 2 volume) (hd₀ : ∀ j, MemLp (dη₀ j) 2 volume)
    (hdt : ∀ j, Tendsto (fun i => eLpNorm (fun x => dη i j x - dη₀ j x) 2 volume) l (𝓝 0))
    (lam R : ℝ) :
    Tendsto (fun i => (X i).testPair lam (P i) R (η i) (dη i)) l
      (𝓝 (Y.testPair lam Q R η₀ dη₀)) := by
  refine (tendsto_finsetSum _ fun j _ => ?_).add ?_
  · refine weakTest_tendsto_integral (p := 2) (q := 2) one_le_two (Y.memLp_Dφ j).neg (hd₀ j)
      (Eventually.of_forall fun i => ((X i).memLp_Dφ j).neg) (hd j) ?_ (hdt j)
    refine (FEConfig.tendsto_eLpNorm_Dφ hX j).congr fun i => ?_
    rw [← eLpNorm_neg]
    congr 1
    funext x
    simp only [Pi.neg_apply]
    ring
  · refine weakTest_tendsto_integral (p := 1) (q := ⊤) le_top
      (memLp_one_iff_integrable.2 (Y.integrable_testSource lam hQ R)) hη₀
      (hP.mono fun i hi => memLp_one_iff_integrable.2 ((X i).integrable_testSource lam hi R))
      hη (tendsto_eLpNorm_testSource hX hP hQ hPQ lam R) hηt

end Magnetic
