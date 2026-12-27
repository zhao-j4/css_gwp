module

public import css_gwp.Magnetic.Heat.HeatKernel
public import css_gwp.Magnetic.Analysis.H1Density
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The heat propagator `e^{tΔ}` on `ℝ²`

`HeatAdm f` (`e^{-⟨x⟩} f ∈ L¹`) is the single admissibility condition under which `heat t f` is
defined, smooth and solves the heat equation for `t > 0`. It holds for `f ∈ L^q`, bounded `f`,
their sums, and `f` of finite weighted `L²` norm.

All quantitative bounds go through the positive operator `heatL` and the two inequalities
`‖heat t f x‖ₑ ≤ heatL t ‖f‖ₑ x`, `‖∂_j heat t f x‖ₑ ≤ 2 t^{-1/2} heatL (2t) ‖f‖ₑ x`.
-/

public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff

namespace Magnetic.Heat

/-! ### Admissible functions -/

/-- `e^{-√(1+|x|²)} f` is integrable. -/
@[expose] def HeatAdm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Plane → F) : Prop :=
  Integrable (fun y => wt 1 y • f y) volume

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Plane → F}

theorem HeatAdm.aestronglyMeasurable (hf : HeatAdm f) : AEStronglyMeasurable f volume := by
  have h : AEStronglyMeasurable (fun y => (wt 1 y)⁻¹ • (wt 1 y • f y)) volume :=
    ((continuous_wt 1).inv₀ fun y => (wt_pos 1 y).ne').aestronglyMeasurable.smul
      (Integrable.aestronglyMeasurable hf)
  refine h.congr (Eventually.of_forall fun y => ?_)
  exact inv_smul_smul₀ (wt_pos 1 y).ne' _

theorem HeatAdm.add (hf : HeatAdm f) (hg : HeatAdm g) : HeatAdm (f + g) := by
  unfold HeatAdm at *
  simpa only [Pi.add_apply, smul_add] using! Integrable.add hf hg

theorem HeatAdm.sub (hf : HeatAdm f) (hg : HeatAdm g) : HeatAdm (f - g) := by
  unfold HeatAdm at *
  simpa only [Pi.sub_apply, smul_sub] using! Integrable.sub hf hg

theorem HeatAdm.const_smul (hf : HeatAdm f) (c : ℝ) : HeatAdm (c • f) := by
  refine (Integrable.smul c hf).congr (Eventually.of_forall fun y => ?_)
  exact smul_comm _ _ _

theorem HeatAdm.clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (hf : HeatAdm f)
    (L : F →L[ℝ] G) : HeatAdm (fun x => L (f x)) := by
  unfold HeatAdm at *
  simpa only [map_smul] using L.integrable_comp hf

theorem heatAdm_of_memLp {q : ℝ≥0∞} (hq : 1 ≤ q) (hf : MemLp f q volume) : HeatAdm f := by
  have : ENNReal.HolderConjugate (ENNReal.conjExponent q) q :=
    have := ENNReal.HolderConjugate.conjExponent hq
    ENNReal.HolderConjugate.symm
  have h1 : ENNReal.conjExponent q ≠ 0 := by
    simp [ENNReal.conjExponent]
  unfold HeatAdm
  rw [← memLp_one_iff_integrable]
  exact MemLp.smul (r := 1) (memLp_wt one_pos h1) hf

theorem heatAdm_of_bound (hf : AEStronglyMeasurable f volume) {K : ℝ}
    (hK : ∀ᵐ y, ‖f y‖ ≤ K) : HeatAdm f :=
  heatAdm_of_memLp le_top (memLp_top_of_bound hf K hK)

/-! ### Definition by derivatives of the kernel -/

/-- `∫ kern P t (x - y) • f y`; `P = 1` is `heat`. -/
@[expose] noncomputable def heatOp (P : MvPolynomial (Fin 3) ℝ) (f : Plane → F) (t : ℝ)
    (x : Plane) : F :=
  ∫ y, kern P t (x - y) • f y

/-- `(∂_j G_t) * f`; equal to `∂_j heat t f` for admissible `f` (`fderiv_heat_apply`). -/
@[expose] noncomputable def dheat (j : Fin 2) (t : ℝ) (f : Plane → F) (x : Plane) : F :=
  ∫ y, dHeatKernel j t (x - y) • f y

theorem heatOp_one (f : Plane → F) (t : ℝ) (x : Plane) : heatOp 1 f t x = heat t f x := by
  simp [heatOp, heat, kern_one]

theorem heatOp_kernDx_one (j : Fin 2) (f : Plane → F) (t : ℝ) (x : Plane) :
    heatOp (kernDx j 1) f t x = dheat j t f x := by
  simp [heatOp, dheat, kern_kernDx_one]

theorem integrable_kern_smul (hf : HeatAdm f) (P : MvPolynomial (Fin 3) ℝ) {t : ℝ} (ht : 0 < t)
    (x : Plane) : Integrable (fun y => kern P t (x - y) • f y) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_kern_le_wt P (b := t) (R := ‖x‖) ht
  refine (hf.norm.const_mul C).mono' (((continuous_kern P t).comp
    (continuous_const.sub continuous_id)).aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (wt_pos _ _).le, ← mul_assoc, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC t ⟨le_rfl, le_rfl⟩ x y le_rfl) (norm_nonneg _)

theorem integrable_heatKernel_smul (hf : HeatAdm f) {t : ℝ} (ht : 0 < t) (x : Plane) :
    Integrable (fun y => heatKernel t (x - y) • f y) := by
  simpa only [kern_one] using integrable_kern_smul hf 1 ht x

theorem integrable_dHeatKernel_smul (hf : HeatAdm f) (j : Fin 2) {t : ℝ} (ht : 0 < t)
    (x : Plane) : Integrable (fun y => dHeatKernel j t (x - y) • f y) := by
  simpa only [kern_kernDx_one] using integrable_kern_smul hf (kernDx j 1) ht x

/-! ### Linearity -/

theorem heat_add (hf : HeatAdm f) (hg : HeatAdm g) {t : ℝ} (ht : 0 < t) (x : Plane) :
    heat t (f + g) x = heat t f x + heat t g x := by
  simp only [heat, Pi.add_apply, smul_add]
  exact integral_add (integrable_heatKernel_smul hf ht x) (integrable_heatKernel_smul hg ht x)

theorem heat_sub (hf : HeatAdm f) (hg : HeatAdm g) {t : ℝ} (ht : 0 < t) (x : Plane) :
    heat t (f - g) x = heat t f x - heat t g x := by
  simp only [heat, Pi.sub_apply, smul_sub]
  exact integral_sub (integrable_heatKernel_smul hf ht x) (integrable_heatKernel_smul hg ht x)

theorem heat_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] (c : 𝕜)
    (f : Plane → F) (t : ℝ) (x : Plane) : heat t (c • f) x = c • heat t f x := by
  simp only [heat, Pi.smul_apply, smul_comm _ c]
  exact integral_smul c _

theorem heat_neg (f : Plane → F) (t : ℝ) (x : Plane) : heat t (-f) x = -heat t f x := by
  simp only [heat, Pi.neg_apply, smul_neg]
  exact integral_neg _

theorem heat_clm [CompleteSpace F] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (hf : HeatAdm f) (L : F →L[ℝ] G) {t : ℝ} (ht : 0 < t) (x : Plane) :
    heat t (fun y => L (f y)) x = L (heat t f x) := by
  simp only [heat, ← map_smul]
  exact L.integral_comp_comm (integrable_heatKernel_smul hf ht x)

theorem heat_const [CompleteSpace F] (c : F) {t : ℝ} (ht : 0 < t) (x : Plane) :
    heat t (fun _ => c) x = c := by
  simp only [heat]
  rw [integral_smul_const, integral_heatKernel_sub ht, one_smul]

/-! ### Smoothness -/

theorem hasFDerivAt_heatOp [CompleteSpace F] (hf : HeatAdm f) (P : MvPolynomial (Fin 3) ℝ)
    {q : ℝ × Plane} (hq : 0 < q.1) :
    HasFDerivAt (fun q : ℝ × Plane => heatOp P f q.1 q.2)
      ((ContinuousLinearMap.fst ℝ ℝ Plane).smulRight (heatOp (kernDt P) f q.1 q.2)
        + ∑ j : Fin 2, ((EuclideanSpace.proj (𝕜 := ℝ) j).comp
          (ContinuousLinearMap.snd ℝ ℝ Plane)).smulRight (heatOp (kernDx j P) f q.1 q.2)) q := by
  set D : MvPolynomial (Fin 3) ℝ → ℝ × Plane → Plane → ℝ :=
    fun Q p y => kern Q p.1 (p.2 - y) with hD
  set F' : ℝ × Plane → Plane → ℝ × Plane →L[ℝ] F := fun p y =>
    (ContinuousLinearMap.fst ℝ ℝ Plane).smulRight (D (kernDt P) p y • f y)
      + ∑ j : Fin 2, ((EuclideanSpace.proj (𝕜 := ℝ) j).comp
          (ContinuousLinearMap.snd ℝ ℝ Plane)).smulRight (D (kernDx j P) p y • f y) with hF'
  set r : ℝ := min (q.1 / 2) 1 with hr
  have hr0 : 0 < r := lt_min (half_pos hq) one_pos
  have hmem : ∀ p ∈ ball q r, p.1 ∈ Icc (q.1 / 2) (q.1 + 1) ∧ ‖p.2‖ ≤ ‖q.2‖ + 1 := by
    intro p hp
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at hp
    have h1 : |p.1 - q.1| < r := by rw [← Real.dist_eq]; exact hp.1
    have h2 : ‖p.2 - q.2‖ < r := by rw [← dist_eq_norm]; exact hp.2
    have h3 : r ≤ q.1 / 2 := min_le_left _ _
    have h4 : r ≤ 1 := min_le_right _ _
    rw [abs_lt] at h1
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    have := norm_le_norm_add_norm_sub' p.2 q.2
    linarith
  have ha : 0 < q.1 / 2 := half_pos hq
  obtain ⟨C0, hC00, hC0⟩ := exists_abs_kern_le_wt (kernDt P) (b := q.1 + 1) (R := ‖q.2‖ + 1) ha
  choose C hC0' hC using fun j : Fin 2 =>
    exists_abs_kern_le_wt (kernDx j P) (b := q.1 + 1) (R := ‖q.2‖ + 1) ha
  have hmeas : ∀ (Q : MvPolynomial (Fin 3) ℝ) (p : ℝ × Plane),
      AEStronglyMeasurable (fun y => D Q p y • f y) volume := fun Q p =>
    ((continuous_kern Q p.1).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.smul hf.aestronglyMeasurable
  have key : HasFDerivAt (fun p => ∫ y, D P p y • f y) (∫ y, F' q y) q := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := F')
      (bound := fun y => (C0 * ‖(ContinuousLinearMap.fst ℝ ℝ Plane)‖ + ∑ j : Fin 2, C j *
        ‖(EuclideanSpace.proj (𝕜 := ℝ) j).comp (ContinuousLinearMap.snd ℝ ℝ Plane)‖)
        * ‖wt 1 y • f y‖)
      (ball_mem_nhds q hr0) (Eventually.of_forall (hmeas P))
      (integrable_kern_smul hf P hq q.2) ?_ ?_ (hf.norm.const_mul _) ?_
    · have hsr : ∀ L : ℝ × Plane →L[ℝ] ℝ, Continuous fun v : F => L.smulRight v := fun L =>
        (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × Plane) F L).continuous
      exact ((hsr _).comp_aestronglyMeasurable (hmeas _ q)).add
        (Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
          (hsr _).comp_aestronglyMeasurable (hmeas _ q))
    · refine Eventually.of_forall fun y p hp => ?_
      obtain ⟨h1, h2⟩ := hmem p hp
      have hb : ∀ (L : ℝ × Plane →L[ℝ] ℝ) (Q : MvPolynomial (Fin 3) ℝ) (c : ℝ),
          |kern Q p.1 (p.2 - y)| ≤ c * wt 1 y →
          ‖L.smulRight (D Q p y • f y)‖ ≤ c * ‖L‖ * ‖wt 1 y • f y‖ := by
        intro L Q c hc
        rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_smul,
          Real.norm_of_nonneg (wt_pos 1 y).le, Real.norm_eq_abs]
        calc ‖L‖ * (|D Q p y| * ‖f y‖) ≤ ‖L‖ * (c * wt 1 y * ‖f y‖) := by
              gcongr
          _ = _ := by ring
      rw [add_mul, Finset.sum_mul]
      refine (norm_add_le _ _).trans (add_le_add (hb _ _ _ (hC0 _ h1 _ _ h2)) ?_)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hb _ _ _ (hC j _ h1 _ _ h2))
    · refine Eventually.of_forall fun y p hp => ?_
      have hp1 : 0 < p.1 := ha.trans_le (hmem p hp).1.1
      have h0 := hasFDerivAt_kern P (q := p - (0, y)) (by simpa using hp1)
      have h1 := h0.comp p ((hasFDerivAt_id p).sub_const (0, y))
      have h2 : HasFDerivAt (fun p : ℝ × Plane => kern P p.1 (p.2 - y))
          (kern (kernDt P) p.1 (p.2 - y) • ContinuousLinearMap.fst ℝ ℝ Plane
            + ∑ j : Fin 2, kern (kernDx j P) p.1 (p.2 - y) •
              (EuclideanSpace.proj (𝕜 := ℝ) j).comp (ContinuousLinearMap.snd ℝ ℝ Plane)) p := by
        refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
        · rw [ContinuousLinearMap.comp_id]
          simp only [Prod.fst_sub, Prod.snd_sub, sub_zero]
        · simp only [Function.comp_apply, id, Prod.fst_sub, Prod.snd_sub, sub_zero]
      have h := h2.smul_const (f y)
      refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp [hF', hD, Fin.sum_univ_two, add_smul, smul_smul, mul_comm]
  have hint : ∀ (L : ℝ × Plane →L[ℝ] ℝ) (Q : MvPolynomial (Fin 3) ℝ),
      Integrable (fun y => L.smulRight (D Q q y • f y)) ∧
      ∫ y, L.smulRight (D Q q y • f y) = L.smulRight (heatOp Q f q.1 q.2) := by
    intro L Q
    have hi := integrable_kern_smul hf Q hq q.2
    exact ⟨(ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × Plane) F L).integrable_comp hi,
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × Plane) F L).integral_comp_comm hi⟩
  refine key.congr_fderiv ?_
  rw [hF']
  simp only
  rw [integral_add (hint _ _).1 (integrable_finsetSum _ fun j _ => (hint _ _).1),
    integral_finsetSum _ fun j _ => (hint _ _).1, (hint _ _).2]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => (hint _ _).2)

theorem contDiffOn_heatOp [CompleteSpace F] (hf : HeatAdm f) (P : MvPolynomial (Fin 3) ℝ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Plane => heatOp P f q.1 q.2) (Ioi 0 ×ˢ univ) := by
  have hU : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set Plane)) := isOpen_Ioi.prod isOpen_univ
  rw [contDiffOn_infty]
  intro n
  induction n generalizing P with
  | zero =>
    exact contDiffOn_zero.2 fun q hq =>
      (hasFDerivAt_heatOp hf P hq.1).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun q hq => (hasFDerivAt_heatOp hf P hq.1).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    refine ContDiffOn.congr ?_ fun q hq => (hasFDerivAt_heatOp hf P hq.1).fderiv
    have hsr : ∀ (L : ℝ × Plane →L[ℝ] ℝ) (u : ℝ × Plane → F),
        ContDiffOn ℝ n u (Ioi 0 ×ˢ univ) →
        ContDiffOn ℝ n (fun q => L.smulRight (u q)) (Ioi 0 ×ˢ univ) := fun L u hu =>
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × Plane) F L).contDiff.comp_contDiffOn hu
    exact (hsr _ _ (ih _)).add (ContDiffOn.sum fun j _ => hsr _ _ (ih _))

/-- `(t, x) ↦ heat t f x` is `C^∞` on `(0, ∞) × ℝ²`. -/
theorem contDiffOn_heat [CompleteSpace F] (hf : HeatAdm f) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Plane => heat q.1 f q.2) (Ioi 0 ×ˢ univ) := by
  simpa only [heatOp_one] using contDiffOn_heatOp hf 1

/-- `(t, x) ↦ ∂_j heat t f x = dheat j t f x` is `C^∞` on `(0, ∞) × ℝ²`. -/
theorem contDiffOn_dheat [CompleteSpace F] (hf : HeatAdm f) (j : Fin 2) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Plane => dheat j q.1 f q.2) (Ioi 0 ×ˢ univ) := by
  simpa only [heatOp_kernDx_one] using contDiffOn_heatOp hf (kernDx j 1)

theorem hasFDerivAt_heatOp_space [CompleteSpace F] (hf : HeatAdm f)
    (P : MvPolynomial (Fin 3) ℝ) {t : ℝ} (ht : 0 < t) (x : Plane) :
    HasFDerivAt (heatOp P f t)
      (∑ j : Fin 2, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (heatOp (kernDx j P) f t x)) x := by
  have h := (hasFDerivAt_heatOp hf P (q := (t, x)) ht).comp x (hasFDerivAt_prodMk_right t x)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [Fin.sum_univ_two]

theorem hasFDerivAt_heat [CompleteSpace F] (hf : HeatAdm f) {t : ℝ} (ht : 0 < t) (x : Plane) :
    HasFDerivAt (heat t f)
      (∑ j : Fin 2, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (dheat j t f x)) x := by
  have h := hasFDerivAt_heatOp_space hf 1 ht x
  simp only [heatOp_kernDx_one] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => (heatOp_one f t y).symm)

/-- `∂_j heat t f = (∂_j G_t) * f`. -/
theorem fderiv_heat_apply [CompleteSpace F] (hf : HeatAdm f) {t : ℝ} (ht : 0 < t) (x : Plane)
    (j : Fin 2) : fderiv ℝ (heat t f) x (e j) = dheat j t f x := by
  rw [(hasFDerivAt_heat hf ht x).fderiv]
  fin_cases j <;> simp [e, Fin.sum_univ_two]

theorem differentiable_heat [CompleteSpace F] (hf : HeatAdm f) {t : ℝ} (ht : 0 < t) :
    Differentiable ℝ (heat t f) := fun x => (hasFDerivAt_heat hf ht x).differentiableAt

theorem contDiff_heat [CompleteSpace F] (hf : HeatAdm f) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (heat t f) := by
  refine contDiffOn_univ.1 ((contDiffOn_heat hf).comp (s := univ)
    (contDiff_prodMk_right t).contDiffOn fun x _ => ⟨ht, mem_univ _⟩)

theorem continuous_heat [CompleteSpace F] (hf : HeatAdm f) {t : ℝ} (ht : 0 < t) :
    Continuous (heat t f) := (contDiff_heat hf ht).continuous

theorem continuous_dheat [CompleteSpace F] (hf : HeatAdm f) (j : Fin 2) {t : ℝ} (ht : 0 < t) :
    Continuous (dheat j t f) :=
  continuous_iff_continuousAt.2 fun x => by
    have h := (hasFDerivAt_heatOp_space hf (kernDx j 1) ht x).continuousAt
    exact h.congr (Eventually.of_forall fun y => heatOp_kernDx_one j f t y)

/-- **The heat equation** `∂_t heat t f = Δ heat t f`. -/
theorem hasDerivAt_heat_time [CompleteSpace F] (hf : HeatAdm f) {t : ℝ} (ht : 0 < t)
    (x : Plane) : HasDerivAt (fun s => heat s f x)
      (∑ j, fderiv ℝ (fun y => fderiv ℝ (heat t f) y (e j)) x (e j)) t := by
  have h := (HasFDerivAt.comp (g := fun q : ℝ × Plane => heatOp 1 f q.1 q.2)
    (f := fun s : ℝ => (s, x)) t (hasFDerivAt_heatOp hf 1 (q := (t, x)) ht)
    (hasFDerivAt_prodMk_left t x)).hasDerivAt
  have h' : HasDerivAt (fun s => heat s f x) (heatOp (kernDt 1) f t x) t := by
    refine (h.congr_deriv (by simp [Fin.sum_univ_two])).congr_of_eventuallyEq
      (Eventually.of_forall fun s => (heatOp_one f s x).symm)
  refine h'.congr_deriv ?_
  have hj : ∀ j : Fin 2, (fun y => fderiv ℝ (heat t f) y (e j)) = heatOp (kernDx j 1) f t :=
    fun j => funext fun y => by rw [fderiv_heat_apply hf ht, heatOp_kernDx_one]
  have hsum : heatOp (kernDt 1) f t x = ∑ j : Fin 2, heatOp (kernDx j (kernDx j 1)) f t x := by
    unfold heatOp
    rw [← integral_finsetSum _ fun j _ => integrable_kern_smul hf _ ht x]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [← Finset.sum_smul, kernDt_one]
    congr 1
    simp only [kern, map_sum, Finset.sum_mul]
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hj, (hasFDerivAt_heatOp_space hf _ ht x).fderiv]
  fin_cases j <;> simp [e, Fin.sum_univ_two]

/-! ### Derivative transfer -/

/-- `∂_j e^{tΔ} f = e^{tΔ} g` when `g` is the weak derivative `∂_j f`. -/
theorem fderiv_heat_of_hasWeakPartial [CompleteSpace F] {j : Fin 2} (hf : HeatAdm f)
    (hg : HeatAdm g) (hw : HasWeakPartial j f g) {t : ℝ} (ht : 0 < t) (x : Plane) :
    fderiv ℝ (heat t f) x (e j) = heat t g x := by
  rw [fderiv_heat_apply hf ht]
  set ψ : ℕ → Plane → ℝ := fun n y => cutoffFn n y * heatKernel t (x - y) with hψ
  obtain ⟨Cc, hCc0, hCc⟩ := exists_norm_fderiv_cutoffFn_le
  obtain ⟨C0, hC00, hC0⟩ := exists_abs_kern_le_wt 1 (b := t) (R := ‖x‖) ht
  obtain ⟨C1, hC10, hC1⟩ := exists_abs_kern_le_wt (kernDx j 1) (b := t) (R := ‖x‖) ht
  have hG : ∀ y, |heatKernel t (x - y)| ≤ C0 * wt 1 y := fun y => by
    simpa only [kern_one] using hC0 t ⟨le_rfl, le_rfl⟩ x y le_rfl
  have hdG : ∀ y, |dHeatKernel j t (x - y)| ≤ C1 * wt 1 y := fun y => by
    simpa only [kern_kernDx_one] using hC1 t ⟨le_rfl, le_rfl⟩ x y le_rfl
  have hsub : Continuous fun y : Plane => x - y := continuous_const.sub continuous_id
  have hψs : ∀ n, ContDiff ℝ ∞ (ψ n) := fun n =>
    (cutoffFn_contDiff n).mul ((contDiff_heatKernel t).comp (contDiff_const.sub contDiff_id))
  have hψc : ∀ n, HasCompactSupport (ψ n) := fun n => (cutoffFn_hasCompactSupport n).mul_right
  have hψd : ∀ n y, fderiv ℝ (ψ n) y (e j)
      = cutoffFn n y * (-dHeatKernel j t (x - y))
        + fderiv ℝ (cutoffFn n) y (e j) * heatKernel t (x - y) := by
    intro n y
    have h1 : HasFDerivAt (fun y => heatKernel t (x - y))
        ((fderiv ℝ (heatKernel t) (x - y)).comp (-ContinuousLinearMap.id ℝ Plane)) y :=
      (((contDiff_heatKernel t).differentiable (by simp)) (x - y)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).const_sub x)
    have h2 := ((((cutoffFn_contDiff n).differentiable (by simp)) y).hasFDerivAt).mul h1
    rw [show ψ n = cutoffFn n * fun y => heatKernel t (x - y) from rfl, h2.fderiv]
    simp only [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id, add_apply, smul_apply,
      neg_apply, smul_eq_mul, fderiv_heatKernel ht]
    ring
  have hev : ∀ y : Plane, ∀ᶠ n : ℕ in atTop, ψ n y = heatKernel t (x - y) ∧
      fderiv ℝ (ψ n) y (e j) = -dHeatKernel j t (x - y) := by
    intro y
    filter_upwards [eventually_ge_atTop ⌈‖y‖⌉₊] with n hn
    have hy : ‖y‖ < (n : ℝ) + 1 := by
      have h1 : ‖y‖ ≤ (⌈‖y‖⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈‖y‖⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h1 : cutoffFn n y = 1 := cutoffFn_eq_one hy.le
    have h2 : fderiv ℝ (cutoffFn n) y = 0 := by
      have : cutoffFn n =ᶠ[𝓝 y] fun _ => 1 := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
        exact cutoffFn_eq_one (le_of_lt hz)
      rw [this.fderiv_eq]
      exact fderiv_const_apply _
    refine ⟨by simp [hψ, h1], ?_⟩
    rw [hψd, h1, h2]
    simp
  have hR : Tendsto (fun n => ∫ y, ψ n y • g y) atTop (𝓝 (∫ y, heatKernel t (x - y) • g y)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => C0 * ‖wt 1 y • g y‖)
      (fun n => (hψs n).continuous.aestronglyMeasurable.smul hg.aestronglyMeasurable)
      (hg.norm.const_mul _) (fun n => Eventually.of_forall fun y => ?_)
      (Eventually.of_forall fun y => ?_)
    · rw [norm_smul, norm_smul, Real.norm_of_nonneg (wt_pos 1 y).le, ← mul_assoc, hψ]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [norm_mul, Real.norm_of_nonneg (cutoffFn_nonneg n y), Real.norm_eq_abs]
      exact (mul_le_mul (cutoffFn_le_one n y) (hG y) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    · exact tendsto_const_nhds.congr' ((hev y).mono fun n h => by simp only [h.1])
  have hL : Tendsto (fun n => ∫ y, fderiv ℝ (ψ n) y (e j) • f y) atTop
      (𝓝 (∫ y, (-dHeatKernel j t (x - y)) • f y)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => (C1 + Cc * C0) * ‖wt 1 y • f y‖)
      (fun n => ((((hψs n).continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable).smul hf.aestronglyMeasurable)
      (hf.norm.const_mul _) (fun n => Eventually.of_forall fun y => ?_)
      (Eventually.of_forall fun y => ?_)
    · rw [norm_smul, norm_smul, Real.norm_of_nonneg (wt_pos 1 y).le, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [hψd, add_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_neg, Real.norm_of_nonneg (cutoffFn_nonneg n y), Real.norm_eq_abs]
        exact (mul_le_mul (cutoffFn_le_one n y) (hdG y) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      · rw [norm_mul, Real.norm_eq_abs (heatKernel _ _), mul_assoc]
        refine mul_le_mul ?_ (hG y) (abs_nonneg _) hCc0
        have h1 := (fderiv ℝ (cutoffFn n) y).le_opNorm (e j)
        rw [norm_e_eq, mul_one] at h1
        refine h1.trans ((hCc n y).trans (div_le_self hCc0 ?_))
        have := Nat.cast_nonneg (α := ℝ) n
        linarith
    · exact tendsto_const_nhds.congr' ((hev y).mono fun n h => by simp only [h.2])
  have heq : ∀ n, ∫ y, fderiv ℝ (ψ n) y (e j) • f y = -∫ y, ψ n y • g y := fun n =>
    hw.2.2 (ψ n) (hψs n) (hψc n)
  have h := tendsto_nhds_unique (hL.congr heq) hR.neg
  simp only [neg_smul, integral_neg, neg_inj] at h
  exact h

/-- `∂_j e^{tΔ} f = e^{tΔ} ∂_j f` for `C¹` functions `f` with `f`, `∇f` bounded. -/
theorem fderiv_heat_of_contDiff [CompleteSpace F] (h1f : ContDiff ℝ 1 f) {K K' : ℝ}
    (hK : ∀ y, ‖f y‖ ≤ K) (hK' : ∀ y, ‖fderiv ℝ f y‖ ≤ K') {t : ℝ} (ht : 0 < t) (x : Plane)
    (j : Fin 2) :
    fderiv ℝ (heat t f) x (e j) = heat t (fun y => fderiv ℝ f y (e j)) x := by
  have hf : Differentiable ℝ f := h1f.differentiable one_ne_zero
  have hflip : ∀ (u : Plane → F) (x : Plane), heat t u x = ∫ z, heatKernel t z • u (x - z) := by
    intro u x
    unfold heat
    rw [← integral_sub_left_eq_self (fun z => heatKernel t z • u (x - z)) volume x]
    simp only [sub_sub_cancel]
  have hmeas : ∀ x : Plane,
      AEStronglyMeasurable (fun z => heatKernel t z • f (x - z)) volume := fun x =>
    (continuous_heatKernel t).aestronglyMeasurable.smul
      (hf.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable (fun z => heatKernel t z • fderiv ℝ f (x - z)) volume :=
    (continuous_heatKernel t).aestronglyMeasurable.smul
      ((h1f.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hbound : Integrable (fun z => heatKernel t z * K') := (integrable_heatKernel ht).mul_const _
  have hint' : Integrable (fun z => heatKernel t z • fderiv ℝ f (x - z)) := by
    refine hbound.mono' hmeas' (Eventually.of_forall fun z => ?_)
    rw [norm_smul, Real.norm_of_nonneg (heatKernel_nonneg ht.le z)]
    exact mul_le_mul_of_nonneg_left (hK' _) (heatKernel_nonneg ht.le z)
  have key : HasFDerivAt (fun x => ∫ z, heatKernel t z • f (x - z))
      (∫ z, heatKernel t z • fderiv ℝ f (x - z)) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := fun x z => heatKernel t z • fderiv ℝ f (x - z))
      (bound := fun z => heatKernel t z * K') (ball_mem_nhds x one_pos)
      (Eventually.of_forall hmeas) ?_ hmeas' (Eventually.of_forall fun z y _ => ?_) hbound
      (Eventually.of_forall fun z y _ => ?_)
    · refine ((integrable_heatKernel ht).mul_const K).mono' (hmeas x)
        (Eventually.of_forall fun z => ?_)
      rw [norm_smul, Real.norm_of_nonneg (heatKernel_nonneg ht.le z)]
      exact mul_le_mul_of_nonneg_left (hK _) (heatKernel_nonneg ht.le z)
    · rw [norm_smul, Real.norm_of_nonneg (heatKernel_nonneg ht.le z)]
      exact mul_le_mul_of_nonneg_left (hK' _) (heatKernel_nonneg ht.le z)
    · have h := (hf (y - z)).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const z)
      rw [ContinuousLinearMap.comp_id] at h
      exact h.const_smul (heatKernel t z)
  have heq : heat t f = fun x => ∫ z, heatKernel t z • f (x - z) := funext (hflip f)
  rw [heq, key.fderiv, ContinuousLinearMap.integral_apply hint', hflip]
  rfl

/-! ### Semigroup -/

/-- `e^{tΔ} e^{sΔ} = e^{(t+s)Δ}`. -/
theorem heat_heat [CompleteSpace F] (hf : HeatAdm f) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    heat t (heat s f) = heat (t + s) f := by
  funext x
  set Φ : Plane × Plane → F :=
    fun q => (heatKernel t (x - q.1) * heatKernel s (q.1 - q.2)) • f q.2 with hΦ
  have hm : AEStronglyMeasurable Φ (volume.prod volume) := by
    refine AEStronglyMeasurable.smul ?_ hf.aestronglyMeasurable.comp_snd
    exact (((continuous_heatKernel t).comp (continuous_const.sub continuous_fst)).mul
      ((continuous_heatKernel s).comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable
  have hi : Integrable Φ (volume.prod volume) := by
    refine ⟨hm, ?_⟩
    have h := integrable_heatKernel_smul hf (add_pos ht hs) x
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hm.eNorm]
    refine lt_of_le_of_lt (le_of_eq ?_) h.hasFiniteIntegral
    refine lintegral_congr fun y => ?_
    simp only [hΦ, eNorm_smul]
    rw [lintegral_mul_const' _ _ eNorm_ne_top,
      Real.eNorm_of_nonneg (heatKernel_nonneg (add_pos ht hs).le _),
      ← lintegral_heatKernel_mul_heatKernel ht hs x y]
    congr 1
    refine lintegral_congr fun z => ?_
    rw [Real.eNorm_of_nonneg (mul_nonneg (heatKernel_nonneg ht.le _)
      (heatKernel_nonneg hs.le _)), ENNReal.ofReal_mul (heatKernel_nonneg ht.le _)]
  have h1 : heat t (heat s f) x = ∫ z, ∫ y, Φ (z, y) := by
    unfold heat
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hΦ, ← smul_smul]
    rw [integral_smul]
  rw [h1, integral_integral_swap (by exact hi)]
  unfold heat
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [hΦ]
  rw [integral_smul_const, integral_heatKernel_mul_heatKernel ht hs]

/-! ### Scaling -/

private lemma integral_scale [CompleteSpace F] {t : ℝ} (ht : 0 < t) (u : Plane → F) :
    ∫ z, u z = t • ∫ w, u (Real.sqrt t • w) := by
  rw [Measure.integral_comp_smul volume u (Real.sqrt t)]
  have h : (Module.finrank ℝ Plane) = 2 := by simp
  rw [h, Real.sq_sqrt ht.le, abs_of_pos (inv_pos.2 ht), smul_inv_smul₀ ht.ne']

private lemma heatKernel_sqrt_smul {t : ℝ} (ht : 0 < t) (w : Plane) :
    heatKernel t (Real.sqrt t • w) = t⁻¹ * heatKernel 1 w := by
  unfold heatKernel
  have h : ‖Real.sqrt t • w‖ ^ 2 = t * ‖w‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ht.le]
  have hpi := Real.pi_pos
  rw [h, ← mul_assoc]
  congr 1
  · field_simp
  · congr 1; field_simp

/-- `heat t f x = ∫ G₁(w) f(x - √t w) dw`. -/
theorem heat_eq_integral_scaled [CompleteSpace F] (f : Plane → F) {t : ℝ} (ht : 0 < t)
    (x : Plane) : heat t f x = ∫ w, heatKernel 1 w • f (x - Real.sqrt t • w) := by
  unfold heat
  rw [← integral_sub_left_eq_self (fun y => heatKernel t (x - y) • f y) volume x]
  simp only [sub_sub_cancel]
  rw [integral_scale ht, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [heatKernel_sqrt_smul ht, smul_smul]
  rw [mul_inv_cancel_left₀ ht.ne']

end Magnetic.Heat
