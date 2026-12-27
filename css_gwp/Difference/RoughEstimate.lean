module

public import css_gwp.Difference.Defs
public import css_gwp.Strichartz.Defs
public import css_gwp.Difference.RoughEstimate.Bounds
public import css_gwp.Difference.RoughEstimate.Pointwise
import css_gwp.Difference.RoughEstimate.Localised

/-!
# The estimate of the source in the localised energy inequality (Section 10)

`cutSq_source_le`: for two finite-energy configurations and a cut-off `η` with `|∇η| ≤ δ ≤ 1`, the
right side of the localised energy inequality is bounded by half of the dissipation and
`C (1 + |log(y + δ)|) (y + δ)`, where `y = ∫ η² (|φ - φ'|² + |A - A'|²) ≤ 1`.

The bounds for the localised differences `η |φ - φ'|`, `η |A - A'|` are in
`css_gwp.Difference.RoughEstimate.Localised`. Here we estimate the products, sum the terms of the
pointwise majorant of the source and absorb the dissipation.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal ContDiff ComplexConjugate

public noncomputable section

namespace Magnetic

open RoughC

/-! ### The product inequality -/

/-- The statement of the product inequality with constant `Cp`, as given by `exists_product_le`. -/
private def ProductBound (Cp : ℝ≥0) : Prop :=
  ∀ (f h : Plane → ℂ) (g : Fin 2 → Plane → ℂ),
    MemLp f 2 volume → MemLp f 4 volume → MemLp h 2 volume → (∀ j, MemLp (g j) 2 volume) →
    (∀ j, HasWeakPartial j h (g j)) → ∀ ε : ℝ, 0 < ε → ε ≤ 2 →
    eLpNorm (fun x => f x * h x) 2 volume ≤ Cp * (eLpNorm f 2 volume * (eLpNorm h 2 volume +
        ENNReal.ofReal (√(1 + Real.log (2 / ε))) * ∑ j, eLpNorm (g j) 2 volume) +
      eLpNorm f 4 volume * ENNReal.ofReal (√ε) * ∑ j, eLpNorm (g j) 2 volume)

/-- The logarithm of the product inequality at `ε = √Y` is controlled by `1 + |log Y|`. -/
private lemma sqrt_one_add_log_le {Y : ℝ} (hY : 0 < Y) :
    √(1 + Real.log (2 / √Y)) ≤ 2 * √(1 + |Real.log Y|) := by
  have h2 : Real.log (2 / √Y) = Real.log 2 - Real.log Y / 2 := by
    rw [Real.log_div two_ne_zero (Real.sqrt_pos.2 hY).ne', Real.log_sqrt hY.le]
  have h3 : 1 + Real.log (2 / √Y) ≤ 2 ^ 2 * (1 + |Real.log Y|) := by
    have h4 := Real.log_le_sub_one_of_pos (zero_lt_two (α := ℝ))
    have h5 := neg_le_abs (Real.log Y)
    have h6 := abs_nonneg (Real.log Y)
    rw [h2]
    linarith
  refine (Real.sqrt_le_sqrt h3).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq zero_le_two]

/-- The product inequality at `ε = √Y`: if `‖f‖₂ ≤ √Y` and `‖f‖₄ ≤ K Y^{1/4}`, then
`‖f h‖₂ ≤ Cp √Y (‖h‖₂ + (2 + K) √(1 + |log Y|) ‖∇h‖₂)`. -/
private lemma nb_mul_of_product {Cp : ℝ≥0} (hCp : ProductBound Cp) {Y K ah G : ℝ} (hY0 : 0 < Y)
    (hY2 : Y ≤ 2) (hK : 0 ≤ K) {f h : Plane → ℝ} {g : Fin 2 → Plane → ℝ} (hf : NB f (√Y))
    (hf4 : eLpNorm f 4 volume ≤ ENNReal.ofReal (K * √(√Y))) (hh : MemLp h 2 volume)
    (hg2 : ∀ j, MemLp (g j) 2 volume)
    (hgw : ∀ j, HasWeakPartial j (fun x => (h x : ℂ)) (fun x => (g j x : ℂ))) (hah : 0 ≤ ah)
    (hG : 0 ≤ G) (hhle : eLpNorm h 2 volume ≤ ENNReal.ofReal ah)
    (hgle : ∑ j, eLpNorm (g j) 2 volume ≤ ENNReal.ofReal G) :
    NB (fun x => f x * |h x|) (Cp * (√Y * (ah + (2 + K) * √(1 + |Real.log Y|) * G))) := by
  have hf4m : MemLp f 4 volume :=
    (memLp_iff_eLpNorm_of_ne_zero four_ne_zero).2 (hf4.trans_lt ENNReal.ofReal_lt_top)
  have hsY0 : 0 < √Y := Real.sqrt_pos.2 hY0
  have hsY : √Y ≤ 2 := (Real.sqrt_le_left zero_le_two).2 (by linarith)
  have h1 := hCp (fun x => (f x : ℂ)) (fun x => (h x : ℂ)) (fun j x => (g j x : ℂ))
    (SobolevScalar.memLp_complex_ofReal hf.memLp) (SobolevScalar.memLp_complex_ofReal hf4m)
    (SobolevScalar.memLp_complex_ofReal hh)
    (fun j => SobolevScalar.memLp_complex_ofReal (hg2 j)) hgw (√Y) hsY0 hsY
  have e1 : eLpNorm (fun x => (f x : ℂ) * (h x : ℂ)) 2 volume =
      eLpNorm (fun x => f x * |h x|) 2 volume := by
    refine eLpNorm_congr_norm_ae
      ((SobolevScalar.memLp_complex_ofReal hf.memLp).aestronglyMeasurable.fun_mul
        (SobolevScalar.memLp_complex_ofReal hh).aestronglyMeasurable)
      (hf.aesm.fun_mul hh.aestronglyMeasurable.norm) (Eventually.of_forall fun x => ?_)
    simp
  simp only [e1, SobolevScalar.eLpNorm_complex_ofReal hf.aesm,
    SobolevScalar.eLpNorm_complex_ofReal hh.aestronglyMeasurable,
    fun j => SobolevScalar.eLpNorm_complex_ofReal (hg2 j).aestronglyMeasurable] at h1
  set L := 1 + |Real.log Y| with hLdef
  set s : ℝ := √(1 + Real.log (2 / √Y)) with hs
  have hs2 : s ≤ 2 * √L := sqrt_one_add_log_le hY0
  have hsL : 1 ≤ √L := Real.one_le_sqrt.2 (le_add_of_nonneg_right (abs_nonneg _))
  have h2 : eLpNorm (fun x => f x * |h x|) 2 volume ≤
      ENNReal.ofReal (Cp * (√Y * (ah + s * G) + K * √(√Y) * √(√Y) * G)) := by
    refine h1.trans ?_
    rw [ENNReal.ofReal_mul Cp.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_add hah (by positivity),
      ENNReal.ofReal_mul (Real.sqrt_nonneg _ : 0 ≤ s),
      ENNReal.ofReal_mul (by positivity : 0 ≤ K * √(√Y) * √(√Y)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ K * √(√Y))]
    gcongr
    exact hf.le
  refine NB.intro (hf.aesm.fun_mul hh.aestronglyMeasurable.norm)
    (fun x => mul_nonneg (hf.nonneg x) (abs_nonneg _)) (by positivity)
    (h2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ Cp.coe_nonneg)))
  rw [mul_assoc K, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
  have h3 : s * G ≤ 2 * √L * G := mul_le_mul_of_nonneg_right hs2 hG
  have h4 : K * G ≤ K * √L * G :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK hsL) hG
  have h5 := mul_le_mul_of_nonneg_left (add_le_add h3 h4) (Real.sqrt_nonneg Y)
  linear_combination h5

/-- The bounds in `L²` and `L⁴` for the localised differences `η |φ - φ'|` and `η |A_k - A'_k|`,
with `s = √y` and `q ~ y^{1/4}`. -/
private structure Localised (X X' : FEConfig) (η : Plane → ℝ) (s q : ℝ) : Prop where
  /-- `‖η |φ - φ'|‖₂ ≤ s`. -/
  phi : NB (fun x => η x * ‖X.φ x - X'.φ x‖) s
  /-- `‖η |A_k - A'_k|‖₂ ≤ s`. -/
  a : ∀ k, NB (fun x => η x * |X.a k x - X'.a k x|) s
  /-- `‖η |φ - φ'|‖₄ ≤ q`. -/
  phi4 : eLpNorm (fun x => η x * ‖X.φ x - X'.φ x‖) 4 volume ≤ ENNReal.ofReal q
  /-- `‖η |A_k - A'_k|‖₄ ≤ q`. -/
  a4 : ∀ k, eLpNorm (fun x => η x * |X.a k x - X'.a k x|) 4 volume ≤ ENNReal.ofReal q

/-- The localised differences: `L²` bounds from `cutSq η ≤ Y`, and `L⁴` bounds by interpolation
with the gradient bounds. -/
private lemma localised {X X' : FEConfig} {M δ Cl Y : ℝ} {η : Plane → ℝ} (hη : CutoffData η δ)
    (hCl : L4Bound Cl) (hCl0 : 0 ≤ Cl) (bX : Bounds X M) (bX' : Bounds X' M) (hM : 0 ≤ M)
    (hY0 : 0 ≤ Y) (hY2 : Y ≤ 2) (hY : cutSq η X X' ≤ Y)
    {a : Fin 2 → Fin 2 → ℝ} (ha0 : ∀ j k, 0 ≤ a j k) (haM : ∀ j k, a j k ≤ M + M)
    (haE : ∀ j k, eLpNorm (fun x => η x * (X.da j k x - X'.da j k x)) 2 volume =
      ENNReal.ofReal (a j k)) :
    Localised X X' η (√Y)
      (Cl * √((32 + 2 * M + 2 * M + 4 + 2 * M * (Cl * M)) + 10 * M) * √(√Y)) := by
  set N : ℝ := (32 + 2 * M + 2 * M + 4 + 2 * M * (Cl * M)) + 10 * M with hN
  have hN0 : 0 ≤ N := by positivity
  have hsY : √Y ≤ 2 := (Real.sqrt_le_left zero_le_two).2 (by linarith)
  obtain ⟨hF, hFk⟩ := nb_cut_diff hη bX bX' hM hY0 hY
  obtain ⟨g, hg2, hgw, hgle⟩ := exists_grad_cut_phi hη hCl hCl0 bX bX' hM hsY hFk
  refine ⟨hF, hFk, hCl.apply_real hN0 hF.memLp hF.le hg2 hgw hgle, fun k => ?_⟩
  -- the signed difference `η (A_k - A'_k)` has the same norms
  have hm : AEStronglyMeasurable (fun x => η x * (X.a k x - X'.a k x)) volume :=
    hη.smooth.continuous.aestronglyMeasurable.mul (aesm_diff_a X X' k)
  have hsigned : ∀ p : ℝ≥0∞, eLpNorm (fun x => η x * (X.a k x - X'.a k x)) p volume =
      eLpNorm (fun x => η x * |X.a k x - X'.a k x|) p volume := fun p => by
    rw [← eLpNorm_norm _ hm]
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hη.mem _).1]
  have h2 : eLpNorm (fun x => η x * (X.a k x - X'.a k x)) 2 volume ≤ ENNReal.ofReal (√Y) :=
    (hsigned 2).trans_le (hFk k).le
  obtain ⟨g, hg2, hgw, hgle⟩ := exists_grad_cut_a hη bX bX' hM k (fun j => ha0 j k)
    (fun j => haE j k)
  rw [← hsigned]
  refine hCl.apply_real hN0 ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    (h2.trans_lt ENNReal.ofReal_lt_top)) h2 hg2 hgw fun j => (hgle j).trans
      (ENNReal.ofReal_le_ofReal ?_)
  have h4 : 8 * M * √δ ≤ 8 * M :=
    mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.2 hη.le_one)
  have h5 : 0 ≤ 32 + 2 * M + 2 * M + 4 + 2 * M * (Cl * M) := by positivity
  rw [hN]
  linarith [haM j k]

/-- `‖(η |φ - φ'|) (η |A_k - A'_k|)‖₂`, with the dissipation of `A_k` on the right. -/
private lemma nb_diff_prod {X X' : FEConfig} {M δ K Y : ℝ} {Cp : ℝ≥0} {η : Plane → ℝ}
    (hη : CutoffData η δ) (hCp : ProductBound Cp) (bX : Bounds X M) (bX' : Bounds X' M)
    (hM : 0 ≤ M) (hY0 : 0 < Y) (hY2 : Y ≤ 2) (hK : 0 ≤ K)
    (loc : Localised X X' η (√Y) (K * √(√Y))) (k : Fin 2) {a : Fin 2 → ℝ} (ha0 : ∀ j, 0 ≤ a j)
    (haE : ∀ j, eLpNorm (fun x => η x * (X.da j k x - X'.da j k x)) 2 volume =
      ENNReal.ofReal (a j)) :
    NB (fun x => (η x * ‖X.φ x - X'.φ x‖) * (η x * |X.a k x - X'.a k x|))
      (Cp * (√Y * (√Y + (2 + K) * √(1 + |Real.log Y|) * (16 * M * √δ + (a 0 + a 1))))) := by
  have hm : AEStronglyMeasurable (fun x => η x * (X.a k x - X'.a k x)) volume :=
    hη.smooth.continuous.aestronglyMeasurable.mul (aesm_diff_a X X' k)
  have habs : ∀ x, |η x * (X.a k x - X'.a k x)| = η x * |X.a k x - X'.a k x| := fun x => by
    rw [abs_mul, abs_of_nonneg (hη.mem x).1]
  have h2 : eLpNorm (fun x => η x * (X.a k x - X'.a k x)) 2 volume ≤ ENNReal.ofReal (√Y) := by
    rw [← eLpNorm_norm _ hm]
    simp only [Real.norm_eq_abs, habs]
    exact (loc.a k).le
  obtain ⟨g, hg2, hgw, hgle⟩ := exists_grad_cut_a hη bX bX' hM k ha0 haE
  have h := nb_mul_of_product hCp hY0 hY2 hK loc.phi loc.phi4
    ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (h2.trans_lt ENNReal.ofReal_lt_top)) hg2 hgw
    (Real.sqrt_nonneg _) (add_nonneg (by positivity : 0 ≤ 16 * M * √δ)
      (add_nonneg (ha0 0) (ha0 1))) h2 (by
      rw [Fin.sum_univ_two]
      refine (add_le_add (hgle 0) (hgle 1)).trans_eq ?_
      rw [← ENNReal.ofReal_add (add_nonneg (by positivity) (ha0 0))
        (add_nonneg (by positivity) (ha0 1))]
      congr 1
      ring)
  simpa only [habs] using h

/-- `‖f height‖₂` for a localised difference `f`, by the product inequality applied to the
height. -/
private lemma nb_mul_height {Z : FEConfig} {M K Y : ℝ} {Cp : ℝ≥0} (hCp : ProductBound Cp)
    (bZ : Bounds Z M) (hM : 0 ≤ M) (hY0 : 0 < Y) (hY2 : Y ≤ 2) (hK : 0 ≤ K) {f : Plane → ℝ}
    (hf : NB f (√Y)) (hf4 : eLpNorm f 4 volume ≤ ENNReal.ofReal (K * √(√Y))) :
    NB (fun x => f x * height Z x)
      (Cp * (√Y * (M + (2 + K) * √(1 + |Real.log Y|) * (M + M)))) := by
  choose dg hdg hdgm hdgle using exists_deriv_height Z
  have h := nb_mul_of_product hCp hY0 hY2 hK hf hf4 (memLp_height Z) hdgm
    (fun j => SobolevScalar.hasWeakPartial_complex_ofReal (hdg j)) hM (add_nonneg hM hM)
    (nb_height bZ hM).le (by
      rw [Fin.sum_univ_two, ENNReal.ofReal_add hM hM]
      exact add_le_add ((hdgle 0).trans (bZ.Dφ 0)) ((hdgle 1).trans (bZ.Dφ 1)))
  simpa only [abs_of_nonneg (height_nonneg Z _)] using h

/-! ### The sum of the terms -/

/-- The pointwise integrand on the right side of the localised energy inequality. -/
private def srcIntegrand (X X' : FEConfig) (η : Plane → ℝ) (x : Plane) : ℝ :=
  η x ^ 2 * (‖X.φ x - X'.φ x‖ * (∑ k, |X.a k x - X'.a k x|) *
      (∑ j, (‖X.Dφ j x‖ + ‖X'.Dφ j x‖)) +
    ‖X.φ x - X'.φ x‖ * (∑ k, |X.a k x - X'.a k x|) ^ 2 * (1 + ‖X.φ x‖ + ‖X'.φ x‖) +
    (‖X.φ x - X'.φ x‖ + ∑ k, |X.a k x - X'.a k x|) ^ 2 * (1 + ‖X.φ x‖ + ‖X'.φ x‖) ^ 2) +
  η x * ‖fderiv ℝ η x‖ * (‖X.φ x - X'.φ x‖ * (∑ j, ‖X.Dφ j x - X'.Dφ j x‖) +
    ‖X.φ x - X'.φ x‖ * (∑ k, |X.a k x - X'.a k x|) * (1 + ‖X.φ x‖ + ‖X'.φ x‖) +
    (∑ k, |X.a k x - X'.a k x|) * ∑ j, ∑ k, |X.da j k x - X'.da j k x|)

/-- The sum of the bounds of the terms: `β k` bounds the cubic term with `A_k`, `γ` the terms
with a height, and `s = √y`. -/
private def total (M R δ s γ : ℝ) (β : Fin 2 → ℝ) : ℝ :=
  β 0 * (M + M + (M + M)) + β 1 * (M + M + (M + M)) +
    18 * (25 * s ^ 2 + γ ^ 2 + γ ^ 2 + (25 * s ^ 2 + γ ^ 2 + γ ^ 2) +
      (25 * s ^ 2 + γ ^ 2 + γ ^ 2)) +
    δ * (s * (M + M + (M + M))) +
    δ * (s * (5 * (4 / √δ * (2 * M)) + 2 * M * R + 2 * M * R +
      (5 * (4 / √δ * (2 * M)) + 2 * M * R + 2 * M * R))) +
    δ * (s * (M + M + (M + M) + (M + M + (M + M))) +
      s * (M + M + (M + M) + (M + M + (M + M))))

/-- The integral of the source is bounded by the sum of the bounds of the terms of its pointwise
majorant, each estimated by the Cauchy–Schwarz inequality. -/
private lemma lintegral_srcIntegrand_le {X X' : FEConfig} {M δ Cl s q γ : ℝ} {η : Plane → ℝ}
    {β : Fin 2 → ℝ} (hη : CutoffData η δ) (hCl : L4Bound Cl) (hCl0 : 0 ≤ Cl) (bX : Bounds X M)
    (bX' : Bounds X' M) (hM : 0 ≤ M) (loc : Localised X X' η s q)
    (hfb : ∀ k, NB (fun x => (η x * ‖X.φ x - X'.φ x‖) * (η x * |X.a k x - X'.a k x|)) (β k))
    (hfg : ∀ Z : FEConfig, Bounds Z M → ∀ f : Plane → ℝ, NB f s →
      eLpNorm f 4 volume ≤ ENNReal.ofReal q → NB (fun x => f x * height Z x) γ) :
    ∫⁻ x, ENNReal.ofReal (srcIntegrand X X' η x) ≤
      ENNReal.ofReal (total M (Cl * M) δ s γ β) := by
  have hδ := hη.pos
  have hP : NB (fun x => ‖X.Dφ 0 x‖ + ‖X'.Dφ 0 x‖ + (‖X.Dφ 1 x‖ + ‖X'.Dφ 1 x‖))
      (M + M + (M + M)) :=
    ((nb_Dφ bX hM 0).add (nb_Dφ bX' hM 0)).add ((nb_Dφ bX hM 1).add (nb_Dφ bX' hM 1))
  have hQ : NB (fun x => |X.da 0 0 x| + |X'.da 0 0 x| + (|X.da 0 1 x| + |X'.da 0 1 x|) +
        (|X.da 1 0 x| + |X'.da 1 0 x| + (|X.da 1 1 x| + |X'.da 1 1 x|)))
      (M + M + (M + M) + (M + M + (M + M))) :=
    (((nb_da bX hM 0 0).add (nb_da bX' hM 0 0)).add
      ((nb_da bX hM 0 1).add (nb_da bX' hM 0 1))).add
    (((nb_da bX hM 1 0).add (nb_da bX' hM 1 0)).add
      ((nb_da bX hM 1 1).add (nb_da bX' hM 1 1)))
  -- the quartic terms
  have hT2 : ∀ f : Plane → ℝ, NB f s → eLpNorm f 4 volume ≤ ENNReal.ofReal q →
      LB (fun x => 25 * f x ^ 2 + (f x * height X x) ^ 2 + (f x * height X' x) ^ 2)
        (25 * s ^ 2 + γ ^ 2 + γ ^ 2) := fun f hf hf4 =>
    (((LB.sq hf).const_mul (by norm_num)).add (LB.sq (hfg X bX f hf hf4))).add
      (LB.sq (hfg X' bX' f hf hf4))
  -- the terms with the derivative of the cut-off
  have hT4 : ∀ k, NB (fun x => 5 * (ballInd δ x * |X.a k x - X'.a k x|) +
      |X.a k x - X'.a k x| * height X x + |X.a k x - X'.a k x| * height X' x)
      (5 * (4 / √δ * (2 * M)) + 2 * M * (Cl * M) + 2 * M * (Cl * M)) := fun k =>
    (((nb_ball_diff_a bX bX' hM hδ k).const_mul (by norm_num)).add
      (nb_diff_a_height hCl hCl0 bX bX' hM bX k)).add
      (nb_diff_a_height hCl hCl0 bX bX' hM bX' k)
  have htot := ((((LB.mul (hfb 0) hP).add (LB.mul (hfb 1) hP)).add
    ((((hT2 _ loc.phi loc.phi4).add (hT2 _ (loc.a 0) (loc.a4 0))).add
      (hT2 _ (loc.a 1) (loc.a4 1))).const_mul (by norm_num : (0 : ℝ) ≤ 18))).add
    ((LB.mul loc.phi hP).const_mul hδ.le)).add
    ((LB.mul loc.phi ((hT4 0).add (hT4 1))).const_mul hδ.le) |>.add
    (((LB.mul (loc.a 0) hQ).add (LB.mul (loc.a 1) hQ)).const_mul hδ.le)
  refine le_trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_) htot.le
  simp only [srcIntegrand, Fin.sum_univ_two]
  refine pointwise (hη.mem x).1 (norm_nonneg _) (hη.grad x) (norm_nonneg _) (abs_nonneg _)
    (abs_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_phi_le X x) (norm_phi_le X' x)
    (height_nonneg X x) (height_nonneg X' x) (norm_sub_le _ _) (by positivity) ?_
    (by positivity) ?_ hη.ballInd_eq_one (ballInd_nonneg δ x)
  · linarith [norm_sub_le (X.Dφ 0 x) (X'.Dφ 0 x), norm_sub_le (X.Dφ 1 x) (X'.Dφ 1 x)]
  · linarith [abs_sub (X.da 0 0 x) (X'.da 0 0 x), abs_sub (X.da 0 1 x) (X'.da 0 1 x),
      abs_sub (X.da 1 0 x) (X'.da 1 0 x), abs_sub (X.da 1 1 x) (X'.da 1 1 x)]

/-! ### The numerical inequalities

Here `L ≥ 1` stands for `1 + |log Y|`, and `Z = L Y`. -/

/-- The cubic term: `√Y (√Y + c √L (16 M √δ + b))` is at most `(1 + 16 M c) Z + c √Z b`. -/
private lemma cubic_le {M δ Y L Cp c b : ℝ} (hM : 0 ≤ M) (hY : 0 < Y) (hδ : δ ≤ Y)
    (hL : 1 ≤ L) (hCp : 0 ≤ Cp) (hc : 0 ≤ c) :
    Cp * (√Y * (√Y + c * √L * (16 * M * √δ + b))) ≤
      Cp * (1 + 16 * M * c) * (L * Y) + Cp * c * √(L * Y) * b := by
  have hsZ : √(L * Y) = √L * √Y := Real.sqrt_mul (by positivity) _
  have hsY2 : √Y * √Y = Y := Real.mul_self_sqrt hY.le
  have hsL : √L ≤ L := (Real.sqrt_le_left (by positivity)).2 (le_self_pow₀ hL two_ne_zero)
  have hYZ : Y ≤ L * Y := le_mul_of_one_le_left hY.le hL
  have h1 : √Y * (√L * √δ) ≤ L * Y := by
    calc √Y * (√L * √δ) ≤ √Y * (L * √Y) := by gcongr
      _ = L * (√Y * √Y) := by ring
      _ = L * Y := by rw [hsY2]
  have e : Cp * (√Y * (√Y + c * √L * (16 * M * √δ + b))) =
      Cp * (Y + 16 * M * c * (√Y * (√L * √δ)) + c * √(L * Y) * b) := by
    rw [hsZ]
    linear_combination Cp * hsY2
  have h2 : 16 * M * c * (√Y * (√L * √δ)) ≤ 16 * M * c * (L * Y) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  rw [e]
  have h3 := mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add hYZ h2) (c * √(L * Y) * b)) hCp
  refine h3.trans_eq ?_
  ring

/-- The height term: the square of `Cp √Y (M + c √L 2M)` is at most a multiple of `Z`. -/
private lemma height_sq_le {M Y L Cp c : ℝ} (hM : 0 ≤ M) (hY : 0 ≤ Y) (hL : 1 ≤ L)
    (hCp : 0 ≤ Cp) (hc : 0 ≤ c) :
    (Cp * (√Y * (M + c * √L * (M + M)))) ^ 2 ≤ (Cp * M * (1 + 2 * c)) ^ 2 * (L * Y) := by
  have hZ0 : 0 ≤ L * Y := by positivity
  have h1 : Cp * (√Y * (M + c * √L * (M + M))) ≤ Cp * M * (1 + 2 * c) * √(L * Y) := by
    have h2 : M + c * √L * (M + M) ≤ M * (1 + 2 * c) * √L := by
      have := le_mul_of_one_le_right hM (Real.one_le_sqrt.2 hL)
      linear_combination this
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg Y)) hCp
    refine h3.trans_eq ?_
    rw [Real.sqrt_mul (by positivity : 0 ≤ L)]
    ring
  refine (pow_le_pow_left₀ (by positivity) h1 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt hZ0]

/-- The total of the bounds is at most `c1 Z + c2 √Z ∑ a`. -/
private lemma total_le {M R δ Y L γ c1 c2 b0 b1 : ℝ} {β : Fin 2 → ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hδ0 : 0 < δ) (hδ : δ ≤ Y) (hY : Y ≤ 2) (hL : 1 ≤ L)
    (hβ0 : β 0 ≤ c1 * (L * Y) + c2 * √(L * Y) * b0)
    (hβ1 : β 1 ≤ c1 * (L * Y) + c2 * √(L * Y) * b1) {G : ℝ} (hγ : γ ^ 2 ≤ G * (L * Y)) :
    total M R δ (√Y) γ β ≤ (8 * M * c1 + 54 * (25 + 2 * G) + 8 * M + (80 * M + 16 * M * R) +
      32 * M) * (L * Y) + 4 * M * c2 * √(L * Y) * (b0 + b1) := by
  have hY0 : 0 < Y := hδ0.trans_le hδ
  have hsY : √Y ≤ 2 := (Real.sqrt_le_left zero_le_two).2 (by linarith)
  have hYZ : Y ≤ L * Y := le_mul_of_one_le_left hY0.le hL
  have hδs : δ * √Y ≤ 2 * (L * Y) := by
    have h1 : δ * √Y ≤ Y * 2 := mul_le_mul hδ hsY (Real.sqrt_nonneg _) hY0.le
    linarith
  have hδs' : δ * √Y * (4 / √δ) ≤ 4 * (L * Y) := by
    have hs0 : √δ ≠ 0 := (Real.sqrt_pos.2 hδ0).ne'
    have e : δ * √Y * (4 / √δ) = 4 * (√δ * √Y) := by
      have h := Real.mul_self_sqrt hδ0.le
      field_simp
      linear_combination (-1 : ℝ) * h
    have h1 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hδ) (Real.sqrt_nonneg Y)
    rw [Real.mul_self_sqrt hY0.le] at h1
    rw [e]
    linarith
  have h1 := add_le_add
    (mul_le_mul_of_nonneg_right hβ0 (by positivity : 0 ≤ M + M + (M + M)))
    (mul_le_mul_of_nonneg_right hβ1 (by positivity : 0 ≤ M + M + (M + M)))
  have h2 : 18 * (25 * √Y ^ 2 + γ ^ 2 + γ ^ 2 + (25 * √Y ^ 2 + γ ^ 2 + γ ^ 2) +
      (25 * √Y ^ 2 + γ ^ 2 + γ ^ 2)) ≤ 54 * (25 + 2 * G) * (L * Y) := by
    rw [Real.sq_sqrt hY0.le]
    linear_combination 1350 * hYZ + 108 * hγ
  have h3 : δ * (√Y * (M + M + (M + M))) ≤ 8 * M * (L * Y) := by
    have h := mul_le_mul_of_nonneg_left hδs (by positivity : 0 ≤ 4 * M)
    linear_combination h
  have h4 : δ * (√Y * (5 * (4 / √δ * (2 * M)) + 2 * M * R + 2 * M * R +
      (5 * (4 / √δ * (2 * M)) + 2 * M * R + 2 * M * R))) ≤
      (80 * M + 16 * M * R) * (L * Y) := by
    have h5 := mul_le_mul_of_nonneg_left hδs' (by positivity : 0 ≤ 20 * M)
    have h6 := mul_le_mul_of_nonneg_left hδs (by positivity : 0 ≤ 8 * M * R)
    linear_combination h5 + h6
  have h7 : δ * (√Y * (M + M + (M + M) + (M + M + (M + M))) +
      √Y * (M + M + (M + M) + (M + M + (M + M)))) ≤ 32 * M * (L * Y) := by
    have h := mul_le_mul_of_nonneg_left hδs (by positivity : 0 ≤ 16 * M)
    linear_combination h
  unfold total
  linear_combination h1 + h2 + h3 + h4 + h7

/-- Absorbing the dissipation: from `I ≤ c ≤ c1 Z + c2 √Z ∑ a` it follows that
`K I ≤ (∑ a²) / 2 + C (1 + K)² Z` with `C = c1 + 2 c2²`. -/
private lemma absorb_dissipation {I : ℝ≥0∞} {c c1 c2 Z : ℝ} {a : Fin 2 → Fin 2 → ℝ}
    (hI : I ≤ ENNReal.ofReal c)
    (hc : c ≤ c1 * Z + c2 * √Z * (a 0 0 + a 0 1 + (a 1 0 + a 1 1))) (ha0 : ∀ j k, 0 ≤ a j k)
    (hc1 : 0 ≤ c1) (hZ : 0 ≤ Z) (K : ℝ≥0) :
    K * I ≤ (∑ j, ∑ k, ENNReal.ofReal (a j k) ^ 2) / 2 +
      (c1 + 2 * c2 ^ 2).toNNReal * (1 + K) ^ 2 * ENNReal.ofReal Z := by
  have hD : (∑ j, ∑ k, ENNReal.ofReal (a j k) ^ 2) / 2 =
      ENNReal.ofReal ((a 0 0 ^ 2 + a 0 1 ^ 2 + (a 1 0 ^ 2 + a 1 1 ^ 2)) / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
    congr 1
    simp only [Fin.sum_univ_two, ← ENNReal.ofReal_pow (ha0 _ _)]
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hC0 : 0 ≤ c1 + 2 * c2 ^ 2 := by positivity
  have hfinal : ((c1 + 2 * c2 ^ 2).toNNReal : ℝ≥0∞) * (1 + K) ^ 2 * ENNReal.ofReal Z =
      ENNReal.ofReal ((c1 + 2 * c2 ^ 2) * (1 + (K : ℝ)) ^ 2 * Z) := by
    have e : (1 + (K : ℝ≥0∞)) = ENNReal.ofReal (1 + (K : ℝ)) := by
      rw [ENNReal.ofReal_add zero_le_one K.coe_nonneg, ENNReal.ofReal_one,
        ENNReal.ofReal_coe_nnreal]
    rw [ENNReal.ofReal_mul (mul_nonneg hC0 (sq_nonneg _)), ENNReal.ofReal_mul hC0,
      ENNReal.ofReal_pow (by positivity), e]
    rfl
  refine (mul_le_mul_right hI _).trans ?_
  rw [hD, hfinal, ← ENNReal.ofReal_add (by positivity)
    (mul_nonneg (mul_nonneg hC0 (sq_nonneg _)) hZ), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul K.coe_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (mul_le_mul_of_nonneg_left hc K.coe_nonneg).trans ?_
  exact absorb hc1 hZ K.coe_nonneg

/-- The estimate of the right side of the localised energy inequality (`cutSq_deriv`) for a cut-off
`0 ≤ η ≤ 1` with `|∇η| ≤ δ ≤ 1` supported in the ball of radius `4/δ`, as long as
`y = cutSq η ≤ 1`: at most half of the dissipation and `C (1 + |log(y + δ)|) (y + δ)`
(Section 10, proof of Theorem 10.8). -/
theorem cutSq_source_le (E : ℝ≥0) : ∃ C : ℝ≥0, ∀ (X X' : FEConfig) (η : Plane → ℝ) (δ : ℝ),
    X.higgsEnergy 1 + ∑ k, eLpNorm (X.a k) 4 volume + ∑ j, ∑ k, eLpNorm (X.da j k) 2 volume ≤ E →
    X'.higgsEnergy 1 + ∑ k, eLpNorm (X'.a k) 4 volume + ∑ j, ∑ k, eLpNorm (X'.da j k) 2 volume ≤
      E → ContDiff ℝ ∞ η → (∀ x, 0 ≤ η x ∧ η x ≤ 1) → 0 < δ → δ ≤ 1 →
    (∀ x, ‖fderiv ℝ η x‖ ≤ δ) → (∀ x, 4 / δ ≤ ‖x‖ → η x = 0) → cutSq η X X' ≤ 1 →
    ∀ K : ℝ≥0, K * ∫⁻ x, ENNReal.ofReal
          (η x ^ 2 * (‖X.φ x - X'.φ x‖ * (∑ k, |X.a k x - X'.a k x|) *
              (∑ j, (‖X.Dφ j x‖ + ‖X'.Dφ j x‖)) +
            ‖X.φ x - X'.φ x‖ * (∑ k, |X.a k x - X'.a k x|) ^ 2 * (1 + ‖X.φ x‖ + ‖X'.φ x‖) +
            (‖X.φ x - X'.φ x‖ + ∑ k, |X.a k x - X'.a k x|) ^ 2 * (1 + ‖X.φ x‖ + ‖X'.φ x‖) ^ 2) +
          η x * ‖fderiv ℝ η x‖ * (‖X.φ x - X'.φ x‖ * (∑ j, ‖X.Dφ j x - X'.Dφ j x‖) +
            ‖X.φ x - X'.φ x‖ * (∑ k, |X.a k x - X'.a k x|) * (1 + ‖X.φ x‖ + ‖X'.φ x‖) +
            (∑ k, |X.a k x - X'.a k x|) * ∑ j, ∑ k, |X.da j k x - X'.da j k x|)) ≤
      (∑ j, ∑ k, eLpNorm (fun x => η x * (X.da j k x - X'.da j k x)) 2 volume ^ 2) / 2 +
        C * (1 + K) ^ 2 * ENNReal.ofReal ((1 + |Real.log (cutSq η X X' + δ)|) *
          (cutSq η X X' + δ)) := by
  obtain ⟨Cp, hCp⟩ := exists_product_le
  obtain ⟨Cl, hCl0, hCl⟩ := exists_L4
  replace hCp : ProductBound Cp := hCp
  replace hCl : L4Bound Cl := hCl
  -- the constants
  set M : ℝ := 1 + 8 * E with hM
  have hM0 : 0 ≤ M := by positivity
  set R : ℝ := Cl * M with hR
  set K4 : ℝ := Cl * √((32 + 2 * M + 2 * M + 4 + 2 * M * R) + 10 * M) with hK4
  have hR0 : 0 ≤ R := mul_nonneg hCl0 hM0
  have hK40 : 0 ≤ K4 := mul_nonneg hCl0 (Real.sqrt_nonneg _)
  set G : ℝ := (Cp * M * (1 + 2 * (2 + K4))) ^ 2 with hG
  set c1 : ℝ := 8 * M * (Cp * (1 + 16 * M * (2 + K4))) + 54 * (25 + 2 * G) + 8 * M +
    (80 * M + 16 * M * R) + 32 * M with hc1
  set c2 : ℝ := 4 * M * (Cp * (2 + K4)) with hc2
  have hc10 : 0 ≤ c1 := by positivity
  refine ⟨(c1 + 2 * c2 ^ 2).toNNReal,
    fun X X' η δ hX hX' hη hη01 hδ hδ1 hgrad hsupp hy K => ?_⟩
  have bX : Bounds X M := bounds_of_le hX
  have bX' : Bounds X' M := bounds_of_le hX'
  have hcut : CutoffData η δ := ⟨hη, hη01, hδ, hδ1, hgrad, hsupp⟩
  set Y := cutSq η X X' + δ with hYdef
  set L := 1 + |Real.log Y| with hLdef
  have hy0 : 0 ≤ cutSq η X X' := integral_nonneg fun x => by
    have : 0 ≤ ∑ k, (X.a k x - X'.a k x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  have hY0 : 0 < Y := by linarith
  have hY2 : Y ≤ 2 := by linarith
  have hL1 : 1 ≤ L := le_add_of_nonneg_right (abs_nonneg _)
  -- Step 1: the dissipation `a j k = ‖η ∂_j (A_k - A'_k)‖₂`
  set a : Fin 2 → Fin 2 → ℝ := fun j k =>
    (eLpNorm (fun x => η x * (X.da j k x - X'.da j k x)) 2 volume).toReal with ha
  have ha0 : ∀ j k, 0 ≤ a j k := fun j k => ENNReal.toReal_nonneg
  have hdale : ∀ j k, eLpNorm (fun x => η x * (X.da j k x - X'.da j k x)) 2 volume ≤
      ENNReal.ofReal (M + M) := fun j k => by
    have hm : AEStronglyMeasurable (fun x => η x * (X.da j k x - X'.da j k x)) volume :=
      hη.continuous.aestronglyMeasurable.mul
        ((X.memLp_da j k).aestronglyMeasurable.sub (X'.memLp_da j k).aestronglyMeasurable)
    refine (eLpNorm_mono (g := fun x => X.da j k x - X'.da j k x) hm fun x => ?_).trans
      ((eLpNorm_sub_le (by norm_num)).trans ?_)
    · rw [norm_mul, Real.norm_of_nonneg (hη01 x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hη01 x).2
    · rw [ENNReal.ofReal_add hM0 hM0]
      exact add_le_add (bX.da j k) (bX'.da j k)
  have haE : ∀ j k, eLpNorm (fun x => η x * (X.da j k x - X'.da j k x)) 2 volume =
      ENNReal.ofReal (a j k) := fun j k =>
    (ENNReal.ofReal_toReal ((hdale j k).trans_lt ENNReal.ofReal_lt_top).ne).symm
  have haM : ∀ j k, a j k ≤ M + M := fun j k =>
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hdale j k)
  -- Step 2: `L²` and `L⁴` bounds of the localised differences
  have loc : Localised X X' η (√Y) (K4 * √(√Y)) :=
    localised hcut hCl hCl0 bX bX' hM0 hY0.le hY2 (by linarith) ha0 haM haE
  -- Step 3: the products, and the integral of the source
  have hint := lintegral_srcIntegrand_le hcut hCl hCl0 bX bX' hM0 loc
    (fun k => nb_diff_prod hcut hCp bX bX' hM0 hY0 hY2 hK40 loc k (fun j => ha0 j k)
      (fun j => haE j k))
    (fun Z bZ f hf hf4 => nb_mul_height hCp bZ hM0 hY0 hY2 hK40 hf hf4)
  -- Step 4: the numerical inequality
  have hcubic : ∀ b : ℝ,
      Cp * (√Y * (√Y + (2 + K4) * √L * (16 * M * √δ + b))) ≤
        Cp * (1 + 16 * M * (2 + K4)) * (L * Y) + Cp * (2 + K4) * √(L * Y) * b := fun b =>
    cubic_le hM0 hY0 (by linarith) hL1 Cp.coe_nonneg (by positivity)
  have hγ := height_sq_le (c := 2 + K4) hM0 hY0.le hL1 Cp.coe_nonneg (by positivity)
  -- Step 5: absorb the dissipation
  simp only [haE]
  refine absorb_dissipation (c1 := c1) (c2 := c2) hint ?_ ha0 hc10 (by positivity) K
  refine (total_le hM0 hR0 hδ (by linarith : δ ≤ Y) hY2 hL1 (hcubic (a 0 0 + a 1 0))
    (hcubic (a 0 1 + a 1 1)) hγ).trans_eq ?_
  rw [hc1, hc2]
  ring

end Magnetic
