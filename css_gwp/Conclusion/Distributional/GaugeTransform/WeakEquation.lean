module

public import css_gwp.Conclusion.Distributional.GaugeTransform.WeakTest
import css_gwp.Difference.WeakEnergy.Continuity
import css_gwp.Magnetic.Analysis.WeakDeriv.Approx
import css_gwp.Magnetic.Analysis.SobolevScalar.Mollify

/-!
# The Schrödinger equation with test functions in `H¹ ∩ L^∞`

`integral_sub_eq_integral_testPair`: a finite-energy path which solves the Schrödinger equation
against smooth compactly supported test functions solves it, integrated in time, against complex
test functions in `H¹ ∩ L^∞` with compact support.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- `testPair` is continuous in time along a path in `C(I → 𝔈)` with potential in `C(I → L²)`,
for a fixed test function. -/
theorem continuousOn_testPair {a b : ℝ} {X : ℝ → FEConfig} {P : ℝ → Plane → ℝ}
    (hX : ContinuousOn X (Ioo a b)) (hP : ∀ s ∈ Ioo a b, MemLp (P s) 2 volume)
    (hPc : ∀ s ∈ Ioo a b, Tendsto (fun r => eLpNorm (fun x => P r x - P s x) 2 volume) (𝓝 s)
      (𝓝 0))
    {η : Plane → ℂ} (hη : MemLp η ⊤ volume) {dη : Fin 2 → Plane → ℂ}
    (hd : ∀ j, MemLp (dη j) 2 volume) (lam R : ℝ) :
    ContinuousOn (fun s => (X s).testPair lam (P s) R η dη) (Ioo a b) := by
  intro s hs
  refine ContinuousAt.continuousWithinAt ?_
  have hXs : Tendsto X (𝓝 s) (𝓝 (X s)) := hX.continuousAt (Ioo_mem_nhds hs.1 hs.2)
  exact tendsto_testPair hXs
    ((show ∀ᶠ r in 𝓝 s, r ∈ Ioo a b from Ioo_mem_nhds hs.1 hs.2).mono fun r hr => hP r hr)
    (hP s hs) (hPc s hs) (η := fun _ => η) (Eventually.of_forall fun _ => hη) hη
    (by simp) (dη := fun _ => dη) (fun j => Eventually.of_forall fun _ => hd j) hd
    (by simp) lam R

private theorem weakEq_bound {E : Type*} [NormedAddCommGroup E] {a b : ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) {f : ℝ → Plane → E} (hf : ∀ s ∈ Ioo a b, MemLp (f s) p volume)
    (hc : ∀ s ∈ Ioo a b, Tendsto (fun r => eLpNorm (fun x => f r x - f s x) p volume) (𝓝 s)
      (𝓝 0))
    {K : Set ℝ} (hK : IsCompact K) (hKs : K ⊆ Ioo a b) :
    ∃ C : ℝ≥0, ∀ s ∈ K, eLpNorm (f s) p volume ≤ C := by
  refine hK.induction_on (p := fun S => ∃ C : ℝ≥0, ∀ s ∈ S, eLpNorm (f s) p volume ≤ C)
    ⟨0, by simp⟩ (fun S T h ⟨C, hC⟩ => ⟨C, fun s hs => hC s (h hs)⟩)
    (fun S T ⟨C, hC⟩ ⟨D, hD⟩ => ⟨C + D, fun s hs => ?_⟩) fun x hx => ?_
  · rcases hs with hs | hs
    · exact (hC s hs).trans (by exact_mod_cast le_self_add)
    · exact (hD s hs).trans (by exact_mod_cast le_add_self)
  have hx' := hKs hx
  have hfin : eLpNorm (f x) p volume + 1 ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨(hf x hx').eLpNorm_ne_top, ENNReal.one_ne_top⟩
  refine ⟨{s | eLpNorm (fun y => f s y - f x y) p volume ≤ 1}, ?_,
    (eLpNorm (f x) p volume + 1).toNNReal, fun s hs => ?_⟩
  · exact nhdsWithin_le_nhds (ENNReal.tendsto_nhds_zero.1 (hc x hx') 1 one_pos)
  rw [ENNReal.coe_toNNReal hfin]
  have e1 : f s = (fun y => f s y - f x y) + f x := by
    funext y
    simp
  conv_lhs => rw [e1]
  refine (eLpNorm_add_le hp).trans ?_
  rw [add_comm]
  exact add_le_add le_rfl hs

private theorem weakEq_fderiv_moll {f g : Plane → ℂ} {v : Plane} (h : HasWeakDeriv univ v f g)
    (n : ℕ) (x : Plane) : fderiv ℝ (moll n f) x v = moll n g x := by
  set S : Set Plane := closedBall x 2 with hS
  have hSc : IsCompact S := isCompact_closedBall x 2
  have hr : (mollifierBump Plane n).rOut ≤ 1 / 2 := by
    simp only [mollifierBump]
    gcongr
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hfi : IntegrableOn f S := h.1.integrableOn_compact_subset (subset_univ _) hSc
  have hgi : IntegrableOn g S := h.2.1.integrableOn_compact_subset (subset_univ _) hSc
  have hsub : ∀ y ∈ ball x 1, closedBall y (mollifierBump Plane n).rOut ⊆ S := by
    intro y hy z hz
    rw [hS, mem_closedBall]
    rw [mem_closedBall] at hz
    rw [mem_ball] at hy
    linarith [dist_triangle z y x]
  have hev : moll n f =ᶠ[𝓝 x] moll n (S.indicator f) := by
    filter_upwards [ball_mem_nhds x one_pos] with y hy
    rw [moll_indicator_eq (ball_subset_closedBall.trans (hsub y hy)), moll_apply]
  have hx := hsub x (mem_ball_self one_pos)
  rw [hev.fderiv_eq, h.fderiv_moll_indicator hSc (subset_univ _) hx,
    moll_indicator_eq (ball_subset_closedBall.trans hx), moll_apply]

private theorem weakEq_norm_moll {η : Plane → ℂ} {M : ℝ} (hη : ∀ x, ‖η x‖ ≤ M) (n : ℕ)
    (x : Plane) : ‖moll n η x‖ ≤ M := by
  have hi : Integrable (fun y => mollifier n (x - y) : Plane → ℝ) :=
    ((contDiff_mollifier n).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_mollifier n)).comp_sub_left x
  rw [moll_apply]
  refine (norm_integral_le_of_norm_le (hi.mul_const M)
    (Eventually.of_forall fun y => ?_)).trans (le_of_eq ?_)
  · rw [norm_smul, Real.norm_of_nonneg (mollifier_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hη y) (mollifier_nonneg _ _)
  · rw [integral_mul_const, integral_sub_left_eq_self (mollifier n : Plane → ℝ) volume x,
      integral_mollifier, one_mul]

private theorem weakEq_supp_moll {η : Plane → ℂ} {R : ℝ}
    (hs : ∀ x, x ∉ closedBall (0 : Plane) R → η x = 0) (n : ℕ) (x : Plane)
    (hx : x ∉ closedBall (0 : Plane) (R + 1)) : moll n η x = 0 := by
  have hr : (mollifierBump Plane n).rOut ≤ 1 / 2 := by
    simp only [mollifierBump]
    gcongr
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [moll_apply]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : mollifier n (x - y) = 0
  · simp [hy]
  have h1 : x - y ∈ ball (0 : Plane) (mollifierBump Plane n).rOut := by
    rw [← support_mollifier]
    exact hy
  have h2 : y ∉ closedBall (0 : Plane) R := fun h => hx <| by
    rw [mem_closedBall] at h ⊢
    rw [mem_ball_zero_iff] at h1
    have h3 := dist_triangle x y 0
    rw [dist_eq_norm x y] at h3
    linarith
  simp [hs y h2]

/-- Splitting `testPair` into real and imaginary parts of the test function. -/
private theorem weakEq_testPair_add (lam : ℝ) (X : FEConfig) {P : Plane → ℝ}
    (hP : MemLp P 2 volume) (R : ℝ) {f g : Plane → ℂ} {df dg : Fin 2 → Plane → ℂ} {M : ℝ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (hfb : ∀ x, ‖f x‖ ≤ M) (hgb : ∀ x, ‖g x‖ ≤ M) (hdf : ∀ j, MemLp (df j) 2 volume)
    (hdg : ∀ j, MemLp (dg j) 2 volume) :
    X.testPair lam P R (fun x => f x + Complex.I * g x) (fun j x => df j x + Complex.I * dg j x) =
      X.testPair lam P R f df + Complex.I * X.testPair lam P R g dg := by
  have hS := X.integrable_testSource lam hP R
  have h1 : ∀ (u : Plane → ℂ), AEStronglyMeasurable u volume → (∀ x, ‖u x‖ ≤ M) →
      Integrable (fun x => X.testSource lam P R x * u x) := fun u hu hub =>
    hS.mul_bdd hu (Eventually.of_forall hub)
  have h2 : ∀ (u : Plane → ℂ), MemLp u 2 volume → ∀ j,
      Integrable (fun x => -(X.Dφ j x) * u x) := fun u hu j =>
    (X.memLp_Dφ j).neg.integrable_mul hu
  have e1 : ∀ j, ∫ x, -(X.Dφ j x) * (df j x + Complex.I * dg j x) =
      (∫ x, -(X.Dφ j x) * df j x) + Complex.I * ∫ x, -(X.Dφ j x) * dg j x := by
    intro j
    rw [← integral_const_mul, ← integral_add (h2 _ (hdf j) j) ((h2 _ (hdg j) j).const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    ring
  have e2 : ∫ x, X.testSource lam P R x * (f x + Complex.I * g x) =
      (∫ x, X.testSource lam P R x * f x) + Complex.I * ∫ x, X.testSource lam P R x * g x := by
    rw [← integral_const_mul, ← integral_add (h1 f hf hfb) ((h1 g hg hgb).const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    ring
  simp only [FEConfig.testPair, e1, e2, Fin.sum_univ_two]
  ring

/-- The Schrödinger equation against a smooth compactly supported complex test function. -/
private theorem weakEq_smooth {lam t : ℝ} {X : ℝ → FEConfig} {P : ℝ → Plane → ℝ}
    (hP : MemLp (P t) 2 volume)
    (heq : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      HasDerivAt (fun r => ∫ x, (X r).φ x * (ψ x : ℂ))
        (Complex.I * ((X t).covPair lam ψ + ∫ x, (P t x : ℂ) * (X t).φ x * (ψ x : ℂ))) t)
    {ξ : Plane → ℂ} (hξ : ContDiff ℝ ∞ ξ) {R : ℝ}
    (hs : ∀ x, x ∉ closedBall (0 : Plane) R → ξ x = 0) :
    HasDerivAt (fun r => ∫ x, (X r).φ x * ξ x)
      (Complex.I * (X t).testPair lam (P t) R ξ (fun j x => fderiv ℝ ξ x (e j))) t := by
  have hξc : HasCompactSupport ξ := HasCompactSupport.intro (isCompact_closedBall _ _) hs
  obtain ⟨M, hM⟩ := hξ.continuous.bounded_above_of_compact_support hξc
  set u : Plane → ℝ := fun x => (ξ x).re with hu
  set v : Plane → ℝ := fun x => (ξ x).im with hv
  have hus : ContDiff ℝ ∞ u := Complex.reCLM.contDiff.comp hξ
  have hvs : ContDiff ℝ ∞ v := Complex.imCLM.contDiff.comp hξ
  have huc : HasCompactSupport u := hξc.comp_left Complex.zero_re
  have hvc : HasCompactSupport v := hξc.comp_left Complex.zero_im
  have huz : ∀ x, x ∉ closedBall (0 : Plane) R → u x = 0 := fun x hx => by simp [hu, hs x hx]
  have hvz : ∀ x, x ∉ closedBall (0 : Plane) R → v x = 0 := fun x hx => by simp [hv, hs x hx]
  have hsplit : ξ = fun x => (u x : ℂ) + Complex.I * (v x : ℂ) := by
    funext x
    rw [mul_comm]
    exact (Complex.re_add_im (ξ x)).symm
  have hd : ∀ j, (fun x => fderiv ℝ ξ x (e j)) = fun x =>
      ((fderiv ℝ u x (e j) : ℝ) : ℂ) + Complex.I * ((fderiv ℝ v x (e j) : ℝ) : ℂ) := by
    intro j
    funext x
    have hdx : DifferentiableAt ℝ ξ x := hξ.differentiable (by simp) x
    have h1 : fderiv ℝ u x = Complex.reCLM.comp (fderiv ℝ ξ x) :=
      (Complex.reCLM.hasFDerivAt.comp x hdx.hasFDerivAt).fderiv
    have h2 : fderiv ℝ v x = Complex.imCLM.comp (fderiv ℝ ξ x) :=
      (Complex.imCLM.hasFDerivAt.comp x hdx.hasFDerivAt).fderiv
    rw [h1, h2, mul_comm]
    exact (Complex.re_add_im (fderiv ℝ ξ x (e j))).symm
  have hcpl : ∀ (w : Plane → ℝ), ContDiff ℝ ∞ w → HasCompactSupport w →
      Continuous (fun x => (w x : ℂ)) ∧ ∀ j, MemLp
        (fun x => ((fderiv ℝ w x (e j) : ℝ) : ℂ)) 2 volume := fun w hw hwc =>
    ⟨Complex.continuous_ofReal.comp hw.continuous, fun j =>
      (Complex.continuous_ofReal.comp ((hw.continuous_fderiv (by simp)).clm_apply
        continuous_const)).memLp_of_hasCompactSupport
        (SobolevScalar.hasCompactSupport_ofReal (hwc.fderiv_apply ℝ (e j)))⟩
  have hint : ∀ (w : Plane → ℝ), ContDiff ℝ ∞ w → HasCompactSupport w → ∀ r,
      Integrable (fun x => (X r).φ x * (w x : ℂ)) := by
    intro w hw hwc r
    have hφ : LocallyIntegrable (X r).φ := locallyIntegrableOn_univ.1
      ((X r).weak_Dφ 0).2.1
    have h := hφ.integrable_smul_left_of_hasCompactSupport hw.continuous hwc
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp [mul_comm]
  have htp := weakEq_testPair_add lam (X t) hP R (f := fun x => (u x : ℂ))
    (g := fun x => (v x : ℂ)) (df := fun j x => ((fderiv ℝ u x (e j) : ℝ) : ℂ))
    (dg := fun j x => ((fderiv ℝ v x (e j) : ℝ) : ℂ)) (M := M)
    (hcpl u hus huc).1.aestronglyMeasurable (hcpl v hvs hvc).1.aestronglyMeasurable
    (fun x => by
      rw [Complex.norm_real]
      exact (Complex.abs_re_le_norm _).trans (hM x))
    (fun x => by
      rw [Complex.norm_real]
      exact (Complex.abs_im_le_norm _).trans (hM x))
    (hcpl u hus huc).2 (hcpl v hvs hvc).2
  have hfun : (fun r => ∫ x, (X r).φ x * ξ x) = fun r =>
      (∫ x, (X r).φ x * (u x : ℂ)) + Complex.I * ∫ x, (X r).φ x * (v x : ℂ) := by
    funext r
    rw [← integral_const_mul, ← integral_add (hint u hus huc r) ((hint v hvs hvc r).const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [congrFun hsplit x]
    ring
  have h := (heq u hus huc).add ((heq v hvs hvc).const_mul Complex.I)
  rw [← (X t).testPair_ofReal lam hP hus huc huz, ← (X t).testPair_ofReal lam hP hvs hvc hvz] at h
  rw [hfun]
  refine h.congr_deriv ?_
  rw [show (X t).testPair lam (P t) R ξ (fun j x => fderiv ℝ ξ x (e j)) =
    (X t).testPair lam (P t) R (fun x => (u x : ℂ) + Complex.I * (v x : ℂ)) (fun j x =>
      ((fderiv ℝ u x (e j) : ℝ) : ℂ) + Complex.I * ((fderiv ℝ v x (e j) : ℝ) : ℂ)) by
    rw [← hsplit]
    congr 1
    funext j
    exact hd j, htp]
  ring

/-- **The Schrödinger equation in `H¹ ∩ L^∞`.** If a path in `C(I → 𝔈)` solves the Schrödinger
equation with electric potential `P ∈ C(I → L²)` against smooth compactly supported test
functions, then it solves it, integrated in time, against every complex test function in
`H¹ ∩ L^∞` with compact support. -/
theorem integral_sub_eq_integral_testPair {lam a b : ℝ} {X : ℝ → FEConfig}
    {P : ℝ → Plane → ℝ} (hX : ContinuousOn X (Ioo a b)) (hP : ∀ s ∈ Ioo a b, MemLp (P s) 2 volume)
    (hPc : ∀ s ∈ Ioo a b, Tendsto (fun r => eLpNorm (fun x => P r x - P s x) 2 volume) (𝓝 s)
      (𝓝 0))
    (heq : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ t ∈ Ioo a b,
      HasDerivAt (fun r => ∫ x, (X r).φ x * (ψ x : ℂ))
        (Complex.I * ((X t).covPair lam ψ + ∫ x, (P t x : ℂ) * (X t).φ x * (ψ x : ℂ))) t)
    {η : Plane → ℂ} {dη : Fin 2 → Plane → ℂ} {M R : ℝ} (hη : ∀ x, ‖η x‖ ≤ M)
    (hsupp : ∀ x, x ∉ closedBall (0 : Plane) R → η x = 0)
    (hw : ∀ j, HasWeakDeriv univ (e j) η (dη j)) (hdη : ∀ j, MemLp (dη j) 2 volume)
    {r t : ℝ} (hr : r ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    (∫ x, (X r).φ x * η x) - ∫ x, (X t).φ x * η x =
      Complex.I * ∫ s in t..r, (X s).testPair lam (P s) (R + 1) η dη := by
  have hsub : uIcc t r ⊆ Ioo a b := Set.OrdConnected.uIcc_subset ordConnected_Ioo ht hr
  have hηl : LocallyIntegrable η := locallyIntegrableOn_univ.1 (hw 0).1
  have hηm : AEStronglyMeasurable η volume := hηl.aestronglyMeasurable
  have hηtop : MemLp η ⊤ volume := memLp_top_of_bound hηm M (Eventually.of_forall hη)
  set ξ : ℕ → Plane → ℂ := fun n => moll n η with hξ
  set dξ : ℕ → Fin 2 → Plane → ℂ := fun n j => moll n (dη j) with hdξ
  have hξs : ∀ n, ContDiff ℝ ∞ (ξ n) := fun n => contDiff_moll n hηl
  have hξb : ∀ n x, ‖ξ n x‖ ≤ M := fun n x => weakEq_norm_moll hη n x
  have hξz : ∀ n x, x ∉ closedBall (0 : Plane) (R + 1) → ξ n x = 0 := fun n x hx =>
    weakEq_supp_moll hsupp n x hx
  have hξd : ∀ n, (fun j x => fderiv ℝ (ξ n) x (e j)) = dξ n := fun n => by
    funext j x
    exact weakEq_fderiv_moll (hw j) n x
  have hdξm : ∀ n j, MemLp (dξ n j) 2 volume := fun n j =>
    memLp_moll one_le_two ENNReal.ofNat_ne_top n (hdη j)
  have hξtop : ∀ n, MemLp (ξ n) ⊤ volume := fun n =>
    memLp_top_of_bound (hξs n).continuous.aestronglyMeasurable M (Eventually.of_forall (hξb n))
  have hae : ∀ᵐ x, Tendsto (fun n => ξ n x) atTop (𝓝 (η x)) := ae_tendsto_moll hηl
  -- the identity for the mollified test functions
  have hn : ∀ n, (∫ x, (X r).φ x * ξ n x) - ∫ x, (X t).φ x * ξ n x =
      Complex.I * ∫ s in t..r, (X s).testPair lam (P s) (R + 1) (ξ n) (dξ n) := by
    intro n
    have hd : ∀ s ∈ uIcc t r, HasDerivAt (fun r => ∫ x, (X r).φ x * ξ n x)
        (Complex.I * (X s).testPair lam (P s) (R + 1) (ξ n) (dξ n)) s := by
      intro s hs
      have h := weakEq_smooth (lam := lam) (t := s) (X := X) (P := P) (hP s (hsub hs))
        (fun ψ h1 h2 => heq ψ h1 h2 s (hsub hs)) (hξs n) (hξz n)
      rwa [hξd n] at h
    have hcont := continuousOn_testPair hX hP hPc (hξtop n) (hdξm n) lam (R + 1)
    rw [← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuousOn_const.mul (hcont.mono hsub)).intervalIntegrable)).symm
  -- the limit of the left side
  have hL : ∀ s, Tendsto (fun n => ∫ x, (X s).φ x * ξ n x) atTop (𝓝 (∫ x, (X s).φ x * η x)) := by
    intro s
    have hφ : LocallyIntegrable (X s).φ := locallyIntegrableOn_univ.1 ((X s).weak_Dφ 0).2.1
    have hb : Integrable ((closedBall (0 : Plane) (R + 1)).indicator
        fun x => ‖(X s).φ x‖ * M) :=
      (integrable_indicator_iff measurableSet_closedBall).2
        ((hφ.integrableOn_isCompact (isCompact_closedBall _ _)).norm.mul_const M)
    refine tendsto_integral_of_dominated_convergence _
      (fun n => hφ.aestronglyMeasurable.mul (hξs n).continuous.aestronglyMeasurable) hb
      (fun n => Eventually.of_forall fun x => ?_)
      (hae.mono fun x hx => hx.const_mul _)
    by_cases hx : x ∈ closedBall (0 : Plane) (R + 1)
    · rw [indicator_of_mem hx, norm_mul]
      exact mul_le_mul_of_nonneg_left (hξb n x) (norm_nonneg _)
    · simp [indicator_of_notMem hx, hξz n x hx]
  -- the limit of the right side, at each time
  have hR : ∀ s ∈ Ioo a b, Tendsto (fun n => (X s).testPair lam (P s) (R + 1) (ξ n) (dξ n))
      atTop (𝓝 ((X s).testPair lam (P s) (R + 1) η dη)) := by
    intro s hs
    refine (tendsto_finsetSum _ fun j _ => ?_).add ?_
    · have hm := tendsto_eLpNorm_moll_sub one_le_two ENNReal.ofNat_ne_top (hdη j)
      have h1 := tendsto_eLpNorm_mul_sub (p := 2) (q := 2) (r := 1) (μ := volume) le_rfl
        one_le_two (l := atTop) (a := fun _ x => -(X s).Dφ j x) (b := fun n => dξ n j)
        ((X s).memLp_Dφ j).neg (hdη j)
        (Eventually.of_forall fun _ => ((X s).memLp_Dφ j).neg.aestronglyMeasurable)
        (Eventually.of_forall fun n => (hdξm n j).aestronglyMeasurable)
        (by simp [Pi.neg_apply]) hm
      exact tendsto_integral_of_L1' _
        (Eventually.of_forall fun n => ((X s).memLp_Dφ j).neg.integrable_mul (hdξm n j)) h1
    · have hS := (X s).integrable_testSource lam (hP s hs) (R + 1)
      refine tendsto_integral_of_dominated_convergence
        (fun x => ‖(X s).testSource lam (P s) (R + 1) x‖ * M)
        (fun n => hS.aestronglyMeasurable.mul (hξs n).continuous.aestronglyMeasurable)
        (hS.norm.mul_const M) (fun n => Eventually.of_forall fun x => ?_)
        (hae.mono fun x hx => hx.const_mul _)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hξb n x) (norm_nonneg _)
  -- a uniform bound on the time interval
  have hK : IsCompact (uIcc t r) := isCompact_uIcc
  have hD : ∀ j, ∃ C : ℝ≥0, ∀ s ∈ uIcc t r, eLpNorm ((X s).Dφ j) 2 volume ≤ C := fun j =>
    weakEq_bound one_le_two (fun s _ => (X s).memLp_Dφ j) (fun s hs =>
      FEConfig.tendsto_eLpNorm_Dφ (hX.continuousAt (Ioo_mem_nhds hs.1 hs.2)) j) hK hsub
  have hG : ∃ C : ℝ≥0, ∀ s ∈ uIcc t r,
      eLpNorm ((X s).testSource lam (P s) (R + 1)) 1 volume ≤ C :=
    weakEq_bound le_rfl (fun s hs => memLp_one_iff_integrable.2
      ((X s).integrable_testSource lam (hP s hs) (R + 1))) (fun s hs =>
      tendsto_eLpNorm_testSource (hX.continuousAt (Ioo_mem_nhds hs.1 hs.2))
        ((show ∀ᶠ q in 𝓝 s, q ∈ Ioo a b from Ioo_mem_nhds hs.1 hs.2).mono fun q hq => hP q hq)
        (hP s hs) (hPc s hs) lam (R + 1)) hK hsub
  choose CD hCD using hD
  obtain ⟨CG, hCG⟩ := hG
  set B : ℝ := (∑ j, (CD j : ℝ) * (eLpNorm (dη j) 2 volume).toReal) + M * CG with hB
  have hM : 0 ≤ M := (norm_nonneg _).trans (hη 0)
  have hbound : ∀ n, ∀ s ∈ uIcc t r,
      ‖(X s).testPair lam (P s) (R + 1) (ξ n) (dξ n)‖ ≤ B := by
    intro n s hs
    have hS := (X s).integrable_testSource lam (hP s (hsub hs)) (R + 1)
    refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ => ?_)) ?_)
    · have h1 : ‖∫ x, -(X s).Dφ j x * dξ n j x‖ₑ ≤ (CD j : ℝ≥0∞) * eLpNorm (dη j) 2 volume := by
        refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
        have hm : AEStronglyMeasurable (fun x => -(X s).Dφ j x * dξ n j x) volume :=
          ((X s).memLp_Dφ j).aestronglyMeasurable.neg.mul (hdξm n j).aestronglyMeasurable
        rw [← eLpNorm_one_eq_lintegral_eNorm hm]
        refine (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
          (φ := fun x => -(X s).Dφ j x) (f := dξ n j)
          ((X s).memLp_Dφ j).aestronglyMeasurable.neg (hdξm n j).aestronglyMeasurable).trans ?_
        refine mul_le_mul' ?_ (eLpNorm_moll_le one_le_two ENNReal.ofNat_ne_top n (hdη j))
        exact (eLpNorm_neg ((X s).Dφ j) 2 volume).le.trans (hCD j s hs)
      have h2 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (hdη j).eLpNorm_ne_top) h1
      rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] at h2
    · have h1 : ∫ x, ‖(X s).testSource lam (P s) (R + 1) x‖ ≤ CG := by
        rw [integral_norm_eq_lintegral_eNorm hS.aestronglyMeasurable,
          ← eLpNorm_one_eq_lintegral_eNorm hS.aestronglyMeasurable]
        exact ENNReal.toReal_le_coe_of_le_coe (hCG s hs)
      refine (norm_integral_le_of_norm_le (hS.norm.mul_const M)
        (Eventually.of_forall fun x => ?_)).trans ?_
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hξb n x) (norm_nonneg _)
      · rw [integral_mul_const, mul_comm M]
        exact mul_le_mul_of_nonneg_right h1 hM
  have hRlim : Tendsto (fun n => ∫ s in t..r, (X s).testPair lam (P s) (R + 1) (ξ n) (dξ n))
      atTop (𝓝 (∫ s in t..r, (X s).testPair lam (P s) (R + 1) η dη)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
      intervalIntegrable_const (Eventually.of_forall fun s hs => ?_)
    · have hcont := continuousOn_testPair hX hP hPc (hξtop n) (hdξm n) lam (R + 1)
      exact ((hcont.mono hsub).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · exact Eventually.of_forall fun s hs => hbound n s (uIoc_subset_uIcc hs)
    · exact hR s (hsub (uIoc_subset_uIcc hs))
  refine tendsto_nhds_unique ((hL r).sub (hL t)) ?_
  refine (hRlim.const_mul Complex.I).congr fun n => (hn n).symm

end Magnetic
