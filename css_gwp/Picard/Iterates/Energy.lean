module

public import css_gwp.Picard.Growth
public import css_gwp.Picard.Fields.Step
public import css_gwp.Picard.ConnBounds
import css_gwp.Picard.Path.Slices

/-!
# The energies of the Picard iterates (Appendix C)

Finiteness of the covariant energies of affine data, the linear growth of the magnetic energy in a
real form, and the Grönwall argument which bounds it uniformly along the iteration.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic.Iterates

variable {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ}

/-- The background configuration is an affine datum. -/
theorem datum_self : IsAffineDatum X₀ X₀.a X₀.φ := by
  have hz : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Plane → F),
      Hinf fun x => f x - f x := by
    intro F _ _ f
    simp only [sub_self]
    have h0 : ∀ J : List (Fin 2), iterD e J (fun _ : Plane => (0 : F)) = fun _ => 0 := by
      intro J
      induction J with
      | nil => rfl
      | cons j J ih =>
        funext x
        rw [iterD_cons, ih, fderiv_fun_const]
        rfl
    refine ⟨contDiff_const, fun J => ?_⟩
    rw [h0]
    exact MemLp.zero
  exact ⟨fun k => hz (X₀.a k), hz X₀.φ⟩

/-- One term of a gradient norm is at most the norm. -/
theorem le_gradNorm_of_length {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : List (Fin 2)} {n : ℕ} (h : L.length = n) (p : ℝ≥0∞) (f : Plane → F) :
    eLpNorm (iterD e L f) p volume ≤ gradNorm n p f := by
  subst h
  exact AffineBounds.term_le_gradNorm L p f

/-- A function in `H^∞` has finite `H^N` norms. -/
theorem hNorm_lt_top {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Plane → F}
    (hf : Hinf f) (N : ℕ) : hNorm N f < ⊤ :=
  ENNReal.sum_lt_top.2 fun _ _ => ENNReal.sum_lt_top.2 fun _ _ => (hf.2 _).eLpNorm_lt_top

/-- The covariant energies of affine data are finite. -/
theorem covEnergy_lt_top (hX : IsBackground X₀) (hI : IsAffineDatum X₀ aI φI) (N : ℕ) :
    covEnergy N (conn aI) φI < ⊤ := by
  have hp := hI.path 1
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hρ : MemLp (fun x => (1 - ‖φI x‖ ^ 2) / 2) 2 volume :=
    Growth.memLp_rho one_pos hX hp h0
  have h1 : MemLp (fun x => 1 - ‖φI x‖ ^ 2) 2 volume := by
    have e1 : (fun x => 1 - ‖φI x‖ ^ 2) = fun x => (2 : ℝ) • ((1 - ‖φI x‖ ^ 2) / 2) := by
      funext x
      rw [smul_eq_mul]
      ring
    rw [e1]
    exact hρ.const_smul (2 : ℝ)
  have hG : Hinf (gaussTension φI (curv (conn aI) (e 0) (e 1))) := hI.hinf_gaussI hX
  rw [covEnergy]
  refine ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.pow_lt_top h1.eLpNorm_lt_top,
    ENNReal.sum_lt_top.2 fun n _ => ENNReal.pow_lt_top ?_⟩,
    ENNReal.sum_lt_top.2 fun n hn => ENNReal.pow_lt_top ?_⟩
  · exact ENNReal.sum_lt_top.2 fun _ _ => (hG.2 _).eLpNorm_lt_top
  · refine ENNReal.sum_lt_top.2 fun J _ => ?_
    have hne : List.ofFn J ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [List.length_ofFn, List.length_nil] at this
      have := (Finset.mem_Icc.1 hn).1
      omega
    exact (Growth.memLp_jet one_pos hX hp hne h0).eLpNorm_lt_top

/-- A Grönwall inequality for one step of the iteration: an exponential bound of the previous
energy passes to the next one, with the same constants. -/
theorem gronwall_step {T C c A : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hA : 2 * (c + C * c * T) ≤ A) {y w : ℝ → ℝ} (hy : ContinuousOn y (Icc 0 T))
    (hw : ContinuousOn w (Icc 0 T)) (hwA : ∀ s ∈ Icc 0 T, w s ≤ A * Real.exp ((4 * C + 4) * s))
    (h : ∀ t ∈ Icc 0 T, y t ≤ c + C * ∫ s in (0 : ℝ)..t, (y s + w s + c)) :
    ∀ t ∈ Icc 0 T, y t ≤ A * Real.exp ((4 * C + 4) * t) := by
  intro t ht
  set μ : ℝ := 4 * C + 4 with hμ
  have hμ0 : 0 < μ := by positivity
  have hA0 : 0 ≤ A := le_trans (by positivity) hA
  have hzc : ContinuousOn (fun s => y s * Real.exp (-(μ * s))) (Icc 0 T) :=
    hy.mul (by fun_prop)
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht⟩ hzc
  set Z : ℝ := y u * Real.exp (-(μ * u)) with hZ
  have hyZ : ∀ s ∈ Icc 0 T, y s ≤ Z * Real.exp (μ * s) := by
    intro s hs
    have h1 : y s * Real.exp (-(μ * s)) ≤ Z := hmax hs
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (μ * s)).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h2
  suffices hZA : Z ≤ A from (hyZ t ht).trans
    (mul_le_mul_of_nonneg_right hZA (Real.exp_pos _).le)
  rcases lt_or_ge Z 0 with hZ0 | hZ0
  · exact hZ0.le.trans hA0
  have hu0 : 0 ≤ u := hu.1
  have hsub : uIcc 0 u ⊆ Icc 0 T := by
    rw [uIcc_of_le hu0]
    exact Icc_subset_Icc le_rfl hu.2
  have hint : ∫ s in (0 : ℝ)..u, (y s + w s + c) ≤
      ∫ s in (0 : ℝ)..u, ((Z + A) * Real.exp (μ * s) + c) := by
    refine intervalIntegral.integral_mono_on hu0
      (((hy.add hw).add continuousOn_const).mono hsub).intervalIntegrable
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
    have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hu.2⟩
    have := hyZ s hs'
    have := hwA s hs'
    linarith
  have hexp : ∫ s in (0 : ℝ)..u, Real.exp (μ * s) = (Real.exp (μ * u) - 1) / μ := by
    rw [intervalIntegral.integral_comp_mul_left (fun s => Real.exp s) hμ0.ne', integral_exp,
      mul_zero, Real.exp_zero, smul_eq_mul, inv_mul_eq_div]
  have hval : ∫ s in (0 : ℝ)..u, ((Z + A) * Real.exp (μ * s) + c) =
      (Z + A) * ((Real.exp (μ * u) - 1) / μ) + c * u := by
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul, hexp,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm u c]
  have hyu : y u ≤ c + C * ((Z + A) * (Real.exp (μ * u) / μ) + c * T) := by
    refine (h u hu).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hC))
    refine hint.trans (hval.le.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hu.2 hc)))
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by linarith) hμ0.le) (add_nonneg hZ0 hA0)
  have he1 : Real.exp (-(μ * u)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]
    positivity
  have he2 : Real.exp (μ * u) * Real.exp (-(μ * u)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hZle : Z ≤ (c + C * c * T) + C / μ * (Z + A) := by
    have h1 := mul_le_mul_of_nonneg_right hyu (Real.exp_pos (-(μ * u))).le
    rw [← hZ] at h1
    refine h1.trans ?_
    have h2 : (c + C * ((Z + A) * (Real.exp (μ * u) / μ) + c * T)) * Real.exp (-(μ * u))
        = (c + C * c * T) * Real.exp (-(μ * u)) +
          C / μ * (Z + A) * (Real.exp (μ * u) * Real.exp (-(μ * u))) := by ring
    rw [h2, he2, mul_one]
    exact add_le_add (mul_le_of_le_one_right (by positivity) he1) le_rfl
  have hCμ : C / μ ≤ 1 / 4 := by
    rw [div_le_iff₀ hμ0, hμ]
    linarith
  have h3 : C / μ * (Z + A) ≤ 1 / 4 * (Z + A) :=
    mul_le_mul_of_nonneg_right hCμ (add_nonneg hZ0 hA0)
  linarith

/-- `magEnergy_growth` in terms of the real valued energies. -/
theorem en_growth {lam T : ℝ} (hT : 0 < T) {N : ℕ} {a adf acf : Pot} {φ ψ : HPlane → ℂ}
    (h : IterationStep lam T X₀ aI φI a φ adf acf ψ) {C : ℝ≥0}
    (hg : ∀ t ∈ Icc 0 T, magEnergy N ((hat adf acf).at t) (sl ψ t) ≤ covEnergy N (conn aI) φI +
        C * ∫⁻ s in Ioo 0 t, (magEnergy N ((hat adf acf).at s) (sl ψ s) +
          magEnergy N (a.at s) (sl φ s) + covEnergy N (conn aI) φI)) :
    ∀ t ∈ Icc 0 T, Growth.en (hat adf acf) ψ N t ≤ (covEnergy N (conn aI) φI).toReal +
      C * ∫ s in (0 : ℝ)..t, (Growth.en (hat adf acf) ψ N s + Growth.en a φ N s +
        (covEnergy N (conn aI) φI).toReal) := by
  intro t ht
  set c : ℝ≥0∞ := covEnergy N (conn aI) φI with hc
  have hct : c ≠ ⊤ := (covEnergy_lt_top h.back h.datum N).ne
  set y : ℝ → ℝ := Growth.en (hat adf acf) ψ N with hy
  set w : ℝ → ℝ := Growth.en a φ N with hw
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hcont : ContinuousOn (fun s => y s + w s + c.toReal) (Icc 0 t) :=
    (((Growth.continuousOn_en hT h.back h.path_hat N).add
      (Growth.continuousOn_en hT h.back h.path N)).add continuousOn_const).mono hsub
  have hnn : ∀ s, 0 ≤ y s + w s + c.toReal := fun s =>
    add_nonneg (add_nonneg (Growth.en_nonneg _ _ _ _) (Growth.en_nonneg _ _ _ _))
      ENNReal.toReal_nonneg
  have hI : ∫⁻ s in Ioo 0 t, (magEnergy N ((hat adf acf).at s) (sl ψ s) +
      magEnergy N (a.at s) (sl φ s) + c) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..t, (y s + w s + c.toReal)) := by
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal
        ((hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
        (Eventually.of_forall hnn)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hs' : s ∈ Icc 0 T := hsub (Ioo_subset_Icc_self hs)
    rw [Growth.magEnergy_eq hT h.back h.path_hat N hs',
      Growth.magEnergy_eq hT h.back h.path N hs',
      ENNReal.ofReal_add (add_nonneg (Growth.en_nonneg _ _ _ _) (Growth.en_nonneg _ _ _ _))
        ENNReal.toReal_nonneg,
      ENNReal.ofReal_add (Growth.en_nonneg _ _ _ _) (Growth.en_nonneg _ _ _ _),
      ENNReal.ofReal_toReal hct]
  have h1 := hg t ht
  have hint0 : 0 ≤ ∫ s in (0 : ℝ)..t, (y s + w s + c.toReal) :=
    intervalIntegral.integral_nonneg ht.1 fun s _ => hnn s
  have hcr : c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hct).symm
  have hr0 : 0 ≤ c.toReal := ENNReal.toReal_nonneg
  rw [hI, Growth.magEnergy_eq hT h.back h.path_hat N ht] at h1
  generalize c.toReal = r at h1 hint0 hcr hr0 ⊢
  rw [hcr, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
    ← ENNReal.ofReal_add hr0 (mul_nonneg C.coe_nonneg hint0),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg hr0 (mul_nonneg C.coe_nonneg hint0))] at h1
  exact h1

end Magnetic.Iterates
