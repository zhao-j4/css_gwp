module

public import css_gwp.Caloric.PicardStep.Source
import css_gwp.Caloric.PicardStep.Sup
import css_gwp.Caloric.GradientSmoothing.Tools
import css_gwp.Magnetic.Heat.Smoothing
import css_gwp.Magnetic.Heat.HeatBounds
import css_gwp.Magnetic.Heat.Strichartz
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import css_gwp.Magnetic.Covariant.IterD

/-!
# Bounds for the Duhamel integrand of the lower order terms
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

open Heat

variable {a : Fin 2 → Plane → ℝ} {p : ℝ≥0∞}

private lemma contDiff_w {u : Plane → ℂ} (hu : ContDiff ℝ ∞ u) (J : List (Fin 2)) :
    ContDiff ℝ ∞ (iterD e J u) :=
  contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ hu.contDiffOn e J)

/-! ### Minkowski's inequality -/

/-- Minkowski's integral inequality on `(0, s)`, for every `p ∈ [1, ∞]`. -/
theorem eLpNorm_le_lintegral_of_slices (hp : 1 ≤ p) {s : ℝ} {f : Plane → ℂ}
    {W : ℝ → Plane → ℂ} (hf : Continuous f)
    (hW : ContinuousOn (fun q : ℝ × Plane => W q.1 q.2) (Ioo 0 s ×ˢ univ))
    (h : ∀ x, ‖f x‖ₑ ≤ ∫⁻ r in Ioo 0 s, ‖W r x‖ₑ) {g : ℝ → ℝ≥0∞}
    (hg : ∀ r ∈ Ioo 0 s, eLpNorm (W r) p volume ≤ g r) :
    eLpNorm f p volume ≤ ∫⁻ r in Ioo 0 s, g r := by
  have hWc : ∀ r ∈ Ioo 0 s, Continuous (W r) := fun r hr =>
    hW.comp_continuous (g := fun q : ℝ × Plane => W q.1 q.2) (f := fun x => (r, x))
      (by fun_prop) fun _ => ⟨hr, mem_univ _⟩
  have hm : AEMeasurable (fun q : ℝ × Plane => ‖W q.1 q.2‖ₑ)
      ((volume.restrict (Ioo 0 s)).prod volume) := by
    have := (hW.aestronglyMeasurable (μ := volume.prod volume)
      (measurableSet_Ioo.prod MeasurableSet.univ)).eNorm
    rwa [← Measure.prod_restrict, Measure.restrict_univ] at this
  have hmono : ∫⁻ r in Ioo 0 s, eLpNorm (W r) p volume ≤ ∫⁻ r in Ioo 0 s, g r :=
    setLIntegral_mono' measurableSet_Ioo hg
  rcases eq_or_ne p ⊤ with rfl | hpt
  · rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x => ?_)
    exact (h x).trans ((setLIntegral_mono' measurableSet_Ioo fun r hr =>
      eNorm_le_eLpNorm_top (hWc r hr) x).trans hmono)
  rcases eq_or_lt_of_le hp with rfl | hp1
  · rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
    refine (lintegral_mono h).trans ?_
    rw [lintegral_lintegral_swap (by exact hm.prod_swap)]
    refine (setLIntegral_mono' measurableSet_Ioo fun r hr => ?_).trans hmono
    rw [eLpNorm_one_eq_lintegral_eNorm (hWc r hr).aestronglyMeasurable]
  set fn : ℕ → Plane → ℝ := fun n =>
    (Metric.closedBall (0 : Plane) n).indicator fun x => min ‖f x‖ n with hfn
  have hfm : ∀ n, AEStronglyMeasurable (fn n) volume := fun n =>
    (hf.norm.min continuous_const).aestronglyMeasurable.indicator
      Metric.isClosed_closedBall.measurableSet
  have hfle : ∀ n x, ‖fn n x‖ₑ ≤ ‖f x‖ₑ := by
    intro n x
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hfn]
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [Real.norm_of_nonneg (le_min (norm_nonneg _) (Nat.cast_nonneg n))]
    exact min_le_left _ _
  have hfL : ∀ n, MemLp (fn n) p volume := by
    intro n
    rw [hfn]
    refine (memLp_indicator_iff_restrict
      (MeasurableSet.nullMeasurableSet (measurableSet_closedBall (x := (0 : Plane))))).2 ?_
    have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : Plane) n)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    refine MemLp.of_bound (hf.norm.min continuous_const).aestronglyMeasurable n
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (le_min (norm_nonneg _) (Nat.cast_nonneg n))]
    exact min_le_right _ _
  have hb : ∀ n, eLpNorm (fn n) p volume ≤ ∫⁻ r in Ioo 0 s, g r := by
    intro n
    refine (eLpNorm_le_lintegral_eLpNorm (ν := volume.restrict (Ioo 0 s)) (W := W) hp1 hpt
      (hfL n) hm ?_ (Eventually.of_forall fun x => (hfle n x).trans (h x))).trans hmono
    exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr =>
      (hWc r hr).aestronglyMeasurable)
  have hlim : ∀ x, Tendsto (fun n => fn n x) atTop (𝓝 ‖f x‖) := by
    intro x
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨n0, hn0⟩ := exists_nat_ge (max ‖x‖ ‖f x‖)
    filter_upwards [eventually_ge_atTop n0] with n hn
    have hn' : (n0 : ℝ) ≤ n := by exact_mod_cast hn
    have hx : x ∈ Metric.closedBall (0 : Plane) n := by
      rw [mem_closedBall_zero_iff]
      exact (le_max_left _ _).trans (hn0.trans hn')
    simp only [hfn]
    rw [indicator_of_mem hx, min_eq_left ((le_max_right _ _).trans (hn0.trans hn'))]
  have := Lp.eLpNorm_lim_le_liminf_eLpNorm hfm (fun x => ‖f x‖)
    hf.norm.aestronglyMeasurable (Eventually.of_forall hlim) (p := p)
  rw [eLpNorm_norm _ hf.aestronglyMeasurable] at this
  exact this.trans (liminf_le_of_frequently_le' (Frequently.of_forall hb))

/-! ### Bounds for the source -/

/-- All derivatives of `u` are bounded if they all lie in `L^p`. -/
theorem bounded_iterD_of_eLpNorm (hp : 1 ≤ p) {w : Plane → ℂ} (hw : ContDiff ℝ ∞ w)
    (h : ∀ J, eLpNorm (iterD e J w) p volume < ⊤) (J : List (Fin 2)) :
    ∃ K : ℝ, ∀ y, ‖iterD e J w y‖ ≤ K := by
  obtain ⟨C, hC⟩ := exists_enorm_le_sum_eLpNorm_iterD hp
  set B : ℝ≥0∞ := C * (eLpNorm (iterD e J w) p volume + eLpNorm (iterD e (0 :: J) w) p volume +
    eLpNorm (iterD e (1 :: J) w) p volume + eLpNorm (iterD e (1 :: 0 :: J) w) p volume) with hB
  have hBt : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨(h _).ne, (h _).ne⟩,
      (h _).ne⟩, (h _).ne⟩)
  refine ⟨B.toReal, fun y => ?_⟩
  have h1 : ‖iterD e J w y‖ₑ ≤ B := by
    have := hC _ (contDiff_w hw J) y
    have e0 : ∀ I : List (Fin 2), iterD e I (iterD e J w) = iterD e (I ++ J) w := fun I =>
      (iterD_append e I J w).symm
    simpa only [e0, List.cons_append, List.nil_append] using this
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hBt] at h1
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 h1

/-- The hypothesis `‖∂_K u‖_p ≤ M r^{-|K|/2}` for `|K| ≤ n`. -/
@[expose] def SliceHyp (p : ℝ≥0∞) (n : ℕ) (r M : ℝ) (u : Plane → ℂ) : Prop :=
  ∀ K : List (Fin 2), K.length ≤ n →
    eLpNorm (iterD e K u) p volume ≤ ENNReal.ofReal (M * r ^ (-(K.length : ℝ) / 2))

private lemma flux_bounds (ha : ∀ k, MemLp (a k) 4 volume) (hp : 1 ≤ p) (I : List (Fin 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : Fin 2) (r : ℝ), 0 < r → ∀ (u : Plane → ℂ) (M : ℝ), 0 ≤ M →
      ContDiff ℝ ∞ u → SliceHyp p I.length r M u →
      eLpNorm (iterD e I fun y => bheat a j r y * u y) p volume ≤
          ENNReal.ofReal (C * M * r ^ (-(1 / 4) - (I.length : ℝ) / 2)) ∧
        eLpNorm (iterD e I fun y => bheat a j r y * bheat a j r y * u y) p volume ≤
          ENNReal.ofReal (C * M * r ^ (-(1 / 2) - (I.length : ℝ) / 2)) := by
  have h1 := fun j => eLpNorm_iterD_coef_mul_le hp I (coefB_bheat ha j)
  have h2 := fun j => eLpNorm_iterD_coef_mul_le hp I (coefB_bheat_sq ha j)
  choose C1 h10 h1 using h1
  choose C2 h20 h2 using h2
  set C := ∑ j : Fin 2, (C1 j + C2 j) with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ => add_nonneg (h10 j) (h20 j)
  have hle : ∀ j, C1 j + C2 j ≤ C := fun j =>
    Finset.single_le_sum (f := fun j => C1 j + C2 j) (fun j _ => add_nonneg (h10 j) (h20 j))
      (Finset.mem_univ j)
  refine ⟨C, hC0, fun j r hr u M hM hu h => ⟨?_, ?_⟩⟩
  · refine (h1 j r hr u M hM hu h).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_trans (le_add_of_nonneg_right (h20 j)) (hle j)) hM) (Real.rpow_nonneg hr.le _)
  · refine (h2 j r hr u M hM hu h).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_trans (le_add_of_nonneg_left (h10 j)) (hle j)) hM) (Real.rpow_nonneg hr.le _)

private lemma eLpNorm_two_terms (hp : 1 ≤ p) {f g : Fin 2 → Plane → ℂ}
    (_hf : ∀ j, Continuous (f j)) (_hg : ∀ j, Continuous (g j)) {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (h1 : ∀ j, eLpNorm (f j) p volume ≤ ENNReal.ofReal A)
    (h2 : ∀ j, eLpNorm (g j) p volume ≤ ENNReal.ofReal B) :
    eLpNorm (fun x => ∑ j, (-(2 * Complex.I) * f j x + -g j x)) p volume ≤
      ENNReal.ofReal (4 * A + 2 * B) := by
  have h : ∀ j, eLpNorm (fun x => -(2 * Complex.I) * f j x + -g j x) p volume ≤
      ENNReal.ofReal (2 * A + B) := by
    intro j
    refine (eLpNorm_add_le (f := fun x => -(2 * Complex.I) * f j x) (g := fun x => -g j x)
      hp).trans ?_
    rw [ENNReal.ofReal_add (by positivity) hB]
    refine add_le_add ?_ ?_
    · have : (fun x => -(2 * Complex.I) * f j x) = (-(2 * Complex.I)) • f j := rfl
      rw [this, eLpNorm_const_smul, show ‖-(2 * Complex.I)‖ₑ = ENNReal.ofReal 2 by
        rw [← ofReal_norm]; simp, ENNReal.ofReal_mul zero_le_two]
      exact mul_le_mul_right (h1 j) _
    · exact (eLpNorm_neg (g j) p volume).trans_le (h2 j)
  simp only [Fin.sum_univ_two]
  refine (eLpNorm_add_le (f := fun x => -(2 * Complex.I) * f 0 x + -g 0 x)
    (g := fun x => -(2 * Complex.I) * f 1 x + -g 1 x) hp).trans ?_
  refine (add_le_add (h 0) (h 1)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- `‖∂_I N(r)‖_p ≤ C M (r^{-3/4 - |I|/2} + r^{-1/2 - |I|/2})`. -/
theorem eLpNorm_iterD_srcSlice_le (ha : ∀ k, MemLp (a k) 4 volume) (hp : 1 ≤ p)
    (I : List (Fin 2)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ (u : Plane → ℂ) (M : ℝ), 0 ≤ M →
      ContDiff ℝ ∞ u → SliceHyp p (I.length + 1) r M u →
      eLpNorm (iterD e I (srcSlice a r u)) p volume ≤
        ENNReal.ofReal (C * M * (r ^ (-(3 / 4) - (I.length : ℝ) / 2) +
          r ^ (-(1 / 2) - (I.length : ℝ) / 2))) := by
  have h1 := fun j : Fin 2 => flux_bounds ha hp (I ++ [j])
  obtain ⟨C2, h20, h2⟩ := flux_bounds ha hp I
  choose C1 h10 h1 using h1
  set C := C1 0 + C1 1 + C2 with hC
  have hC0 : 0 ≤ C := add_nonneg (add_nonneg (h10 0) (h10 1)) h20
  refine ⟨4 * C, by positivity, fun r hr u M hM hu h => ?_⟩
  set A := C * M * r ^ (-(3 / 4) - (I.length : ℝ) / 2) with hA
  set B := C * M * r ^ (-(1 / 2) - (I.length : ℝ) / 2) with hB
  have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg hC0 hM) (Real.rpow_nonneg hr.le _)
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg hC0 hM) (Real.rpow_nonneg hr.le _)
  have hC1le : ∀ j, C1 j ≤ C := by
    intro j
    fin_cases j
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (h10 1)) h20
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (h10 0)) h20
  have hB' := fun j => (coefB_bheat ha j).smooth r hr
  rw [iterD_srcSlice ha hr hu I]
  refine (eLpNorm_two_terms (A := A) (B := B) hp
    (f := fun j => iterD e (I ++ [j]) fun y => bheat a j r y * u y)
    (g := fun j => iterD e I fun y => bheat a j r y * bheat a j r y * u y)
    (fun j => (contDiff_w ((hB' j).mul hu) _).continuous)
    (fun j => (contDiff_w (((hB' j).mul (hB' j)).mul hu) _).continuous) hA0 hB0
    (fun j => ?_) (fun j => ?_)).trans (ENNReal.ofReal_le_ofReal ?_)
  · have hl : (I ++ [j]).length = I.length + 1 := by simp
    refine ((h1 j j r hr u M hM hu (hl ▸ h)).1).trans (ENNReal.ofReal_le_ofReal ?_)
    have : r ^ (-(1 / 4) - ((I ++ [j]).length : ℝ) / 2) =
        r ^ (-(3 / 4) - (I.length : ℝ) / 2) := by
      rw [hl, Nat.cast_add, Nat.cast_one]; congr 1; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC1le j) hM)
      (Real.rpow_nonneg hr.le _)
  · refine ((h2 j r hr u M hM hu fun K hK => h K (hK.trans (Nat.le_succ _))).2).trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (add_nonneg (h10 0) (h10 1))) hM) (Real.rpow_nonneg hr.le _)
  · have : 4 * C * M * (r ^ (-(3 / 4) - (I.length : ℝ) / 2) +
        r ^ (-(1 / 2) - (I.length : ℝ) / 2)) = 4 * A + 4 * B := by
      rw [hA, hB]; ring
    rw [this]
    linarith

/-- The two bounds for `e^{tΔ} ∂_J N(r)`: derivatives on the data, or on the kernel. -/
theorem eLpNorm_heat_iterD_srcSlice_le (ha : ∀ k, MemLp (a k) 4 volume) (hp : 1 ≤ p)
    (J : List (Fin 2)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r t : ℝ, 0 < r → 0 < t →
      ∀ (u : Plane → ℂ) (M : ℝ), 0 ≤ M → ContDiff ℝ ∞ u →
      (∀ I, eLpNorm (iterD e I u) p volume < ⊤) → SliceHyp p J.length r M u →
      eLpNorm (heat t (iterD e J (srcSlice a r u))) p volume ≤
          ENNReal.ofReal (C * M * (t ^ (-(1 / 2) : ℝ) * r ^ (-(1 / 4) - (J.length : ℝ) / 2) +
            r ^ (-(1 / 2) - (J.length : ℝ) / 2))) ∧
        eLpNorm (heat t (iterD e J (srcSlice a r u))) p volume ≤
          ENNReal.ofReal (C * M * (t ^ (-((J.length : ℝ) + 1) / 2) * r ^ (-(1 / 4) : ℝ) +
            t ^ (-(J.length : ℝ) / 2) * r ^ (-(1 / 2) : ℝ))) := by
  obtain ⟨CJ, hJ0, hJ⟩ := flux_bounds ha hp J
  obtain ⟨C0, h00, h0⟩ := flux_bounds ha hp []
  obtain ⟨D1, hD1⟩ := eLpNorm_iterD_heat_le (F := ℂ) 1
  obtain ⟨D2, hD2⟩ := eLpNorm_iterD_heat_le (F := ℂ) (J.length + 1)
  obtain ⟨D3, hD3⟩ := eLpNorm_iterD_heat_le (F := ℂ) J.length
  set D : ℝ := D1 + D2 + D3 + 1 with hD
  set C := 4 * D * (CJ + C0) with hC
  have hD0 : 0 ≤ D := by positivity
  have hC' : 0 ≤ C := mul_nonneg (by positivity) (add_nonneg hJ0 h00)
  refine ⟨C, hC', fun r t hr ht u M hM hu hfin h => ?_⟩
  have hB := fun j => (coefB_bheat ha j).smooth r hr
  have hfs : ∀ j, ContDiff ℝ ∞ (fun y => bheat a j r y * u y) := fun j => (hB j).mul hu
  have hgs : ∀ j, ContDiff ℝ ∞ (fun y => bheat a j r y * bheat a j r y * u y) := fun j =>
    ((hB j).mul (hB j)).mul hu
  have hMI : ∀ n, ∃ M' : ℝ, 0 ≤ M' ∧ SliceHyp p n r M' u := by
    intro n
    set Mn : ℝ := ∑ k ∈ Finset.range (n + 1), ∑ K : Fin k → Fin 2,
      (eLpNorm (iterD e (List.ofFn K) u) p volume).toReal * r ^ ((k : ℝ) / 2) with hMn
    have hterm : ∀ (k : ℕ) (K : Fin k → Fin 2),
        0 ≤ (eLpNorm (iterD e (List.ofFn K) u) p volume).toReal * r ^ ((k : ℝ) / 2) :=
      fun k K => mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hr.le _)
    refine ⟨Mn, Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun K _ => hterm k K,
      fun K hK => ?_⟩
    have h1 : (eLpNorm (iterD e K u) p volume).toReal * r ^ ((K.length : ℝ) / 2) ≤ Mn := by
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun k => ∑ K : Fin k → Fin 2,
          (eLpNorm (iterD e (List.ofFn K) u) p volume).toReal * r ^ ((k : ℝ) / 2))
        (fun k _ => Finset.sum_nonneg fun K _ => hterm k K)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hK)))
      have := Finset.single_le_sum (f := fun K' : Fin K.length → Fin 2 =>
        (eLpNorm (iterD e (List.ofFn K') u) p volume).toReal * r ^ ((K.length : ℝ) / 2))
        (fun K' _ => hterm _ K') (Finset.mem_univ K.get)
      simpa only [List.ofFn_get] using this
    rw [← ENNReal.ofReal_toReal (hfin K).ne]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hr.le (-(K.length : ℝ) / 2))
    rwa [mul_assoc, ← Real.rpow_add hr, show (K.length : ℝ) / 2 + -(K.length : ℝ) / 2 = 0 by ring,
      Real.rpow_zero, mul_one] at h2
  have hfinf : ∀ (j : Fin 2) (I : List (Fin 2)),
      eLpNorm (iterD e I fun y => bheat a j r y * u y) p volume < ⊤ ∧
      eLpNorm (iterD e I fun y => bheat a j r y * bheat a j r y * u y) p volume < ⊤ := by
    intro j I
    obtain ⟨CI, -, hI⟩ := flux_bounds ha hp I
    obtain ⟨M', hM', h'⟩ := hMI I.length
    exact ⟨(hI j r hr u M' hM' hu h').1.trans_lt ENNReal.ofReal_lt_top,
      (hI j r hr u M' hM' hu h').2.trans_lt ENNReal.ofReal_lt_top⟩
  have hbf : ∀ (j : Fin 2) (I : List (Fin 2)), ∃ K : ℝ, ∀ y,
      ‖iterD e I (fun y => bheat a j r y * u y) y‖ ≤ K := fun j =>
    bounded_iterD_of_eLpNorm hp (hfs j) fun I => (hfinf j I).1
  have hbg : ∀ (j : Fin 2) (I : List (Fin 2)), ∃ K : ℝ, ∀ y,
      ‖iterD e I (fun y => bheat a j r y * bheat a j r y * u y) y‖ ≤ K := fun j =>
    bounded_iterD_of_eLpNorm hp (hgs j) fun I => (hfinf j I).2
  have hsplit : heat t (iterD e J (srcSlice a r u)) = fun x =>
      ∑ j, (-(2 * Complex.I) * heat t (iterD e (J ++ [j]) fun y => bheat a j r y * u y) x +
        -heat t (iterD e J fun y => bheat a j r y * bheat a j r y * u y) x) :=
    funext fun x => iterD_heat_srcSlice ha hr hu hbf hbg ht J x
  have hmf : ∀ (j : Fin 2) (I : List (Fin 2)),
      MemLp (iterD e I fun y => bheat a j r y * u y) p volume := fun j I =>
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2 (hfinf j I).1
  have hmg : ∀ (j : Fin 2) (I : List (Fin 2)),
      MemLp (iterD e I fun y => bheat a j r y * bheat a j r y * u y) p volume := fun j I =>
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2 (hfinf j I).2
  have hadm := fun (j : Fin 2) (I : List (Fin 2)) => heatAdm_of_memLp hp (hmf j I)
  have hadmg := fun (j : Fin 2) (I : List (Fin 2)) => heatAdm_of_memLp hp (hmg j I)
  have hcont : ∀ {w : Plane → ℂ}, HeatAdm w → Continuous (heat t w) := fun hw =>
    continuous_heat hw ht
  have hcomm : ∀ {w : Plane → ℂ}, ContDiff ℝ ∞ w → (∀ I, ∃ K : ℝ, ∀ y, ‖iterD e I w y‖ ≤ K) →
      ∀ I, iterD e I (heat t w) = heat t (iterD e I w) := fun hw hb I =>
    iterD_heat_comm hw hb ht I
  have hexp : ∀ n : ℕ, -((p⁻¹).toReal - (p⁻¹).toReal) - (n : ℝ) / 2 = -(n : ℝ) / 2 := by
    intro n; ring
  have hDle : ∀ (E : ℝ≥0), (E : ℝ) ≤ D → ∀ (x y : ℝ), 0 ≤ x → 0 ≤ y →
      (E : ℝ≥0∞) * ENNReal.ofReal x * ENNReal.ofReal y ≤ ENNReal.ofReal (D * x * y) := by
    intro E hE x y hx hy
    rw [show (E : ℝ≥0∞) = ENNReal.ofReal (E : ℝ) by rw [ENNReal.ofReal_coe_nnreal],
      ← ENNReal.ofReal_mul E.coe_nonneg, ← ENNReal.ofReal_mul (mul_nonneg E.coe_nonneg hx)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE hx) hy)
  have h1D : (1 : ℝ) ≤ D := by
    rw [hD]
    exact le_add_of_nonneg_left (by positivity)
  have hD1D : (D1 : ℝ) ≤ D := by
    have := D2.coe_nonneg; have := D3.coe_nonneg; rw [hD]; linarith
  have hD2D : (D2 : ℝ) ≤ D := by
    have := D1.coe_nonneg; have := D3.coe_nonneg; rw [hD]; linarith
  have hD3D : (D3 : ℝ) ≤ D := by
    have := D1.coe_nonneg; have := D2.coe_nonneg; rw [hD]; linarith
  have hfinal : ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y →
      (∀ j : Fin 2, eLpNorm (heat t (iterD e (J ++ [j]) fun y => bheat a j r y * u y)) p volume ≤
        ENNReal.ofReal (D * (CJ + C0) * M * X)) →
      (∀ j : Fin 2,
        eLpNorm (heat t (iterD e J fun y => bheat a j r y * bheat a j r y * u y)) p volume ≤
        ENNReal.ofReal (D * (CJ + C0) * M * Y)) →
      eLpNorm (heat t (iterD e J (srcSlice a r u))) p volume ≤
        ENNReal.ofReal (C * M * (X + Y)) := by
    intro X Y hX hY h1 h2
    have hk : 0 ≤ D * (CJ + C0) * M :=
      mul_nonneg (mul_nonneg hD0 (add_nonneg hJ0 h00)) hM
    rw [hsplit]
    refine (eLpNorm_two_terms (A := D * (CJ + C0) * M * X) (B := D * (CJ + C0) * M * Y) hp
      (f := fun j => heat t (iterD e (J ++ [j]) fun y => bheat a j r y * u y))
      (g := fun j => heat t (iterD e J fun y => bheat a j r y * bheat a j r y * u y))
      (fun j => hcont (hadm j _)) (fun j => hcont (hadmg j _)) (mul_nonneg hk hX)
      (mul_nonneg hk hY) h1 h2).trans (ENNReal.ofReal_le_ofReal ?_)
    have : C * M * (X + Y) = 4 * (D * (CJ + C0) * M * X) + 4 * (D * (CJ + C0) * M * Y) := by
      rw [hC]; ring
    rw [this]
    have := mul_nonneg hk hY
    linarith
  have hCJ : CJ ≤ CJ + C0 := le_add_of_nonneg_right h00
  have hC0C : C0 ≤ CJ + C0 := le_add_of_nonneg_left hJ0
  have hmono : ∀ (c z : ℝ), 0 ≤ c → c ≤ CJ + C0 → 0 ≤ z →
      D * (c * M * z) ≤ D * (CJ + C0) * M * z := by
    intro c z hc hcle hz
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcle hM) hz
    have := mul_le_mul_of_nonneg_left this hD0
    linarith
  have hr' : ∀ z : ℝ, 0 ≤ r ^ z := fun z => Real.rpow_nonneg hr.le z
  have ht' : ∀ z : ℝ, 0 ≤ t ^ z := fun z => Real.rpow_nonneg ht.le z
  -- the data bounds
  have hfJ := fun j => (hJ j r hr u M hM hu h).1
  have hgJ := fun j => (hJ j r hr u M hM hu h).2
  have hf0 := fun j => (h0 j r hr u M hM hu fun K hK => h K (hK.trans (Nat.zero_le _))).1
  have hg0 := fun j => (h0 j r hr u M hM hu fun K hK => h K (hK.trans (Nat.zero_le _))).2
  simp only [List.length_nil, Nat.cast_zero, zero_div, sub_zero] at hf0 hg0
  constructor
  · rw [mul_add, ← mul_add]
    refine hfinal _ _ (mul_nonneg (ht' _) (hr' _)) (hr' _) (fun j => ?_) (fun j => ?_)
    · -- one derivative on the kernel, `|J|` on the data
      have hw : ContDiff ℝ ∞ (iterD e J fun y => bheat a j r y * u y) := contDiff_w (hfs j) J
      have hwb : ∀ I, ∃ K : ℝ, ∀ y,
          ‖iterD e I (iterD e J fun y => bheat a j r y * u y) y‖ ≤ K := fun I => by
        rw [← iterD_append]
        exact hbf j _
      have e1 : heat t (iterD e (J ++ [j]) fun y => bheat a j r y * u y) =
          iterD e [j] (heat t (iterD e J fun y => bheat a j r y * u y)) := by
        rw [iterD_snoc_eq_cons (hfs j), hcomm hw hwb]
        rfl
      rw [e1]
      refine (hD1 [j] rfl p p _ t hp le_rfl (hmf j J) ht).trans ?_
      rw [hexp, Nat.cast_one]
      refine (mul_le_mul_right (hfJ j) _).trans ((hDle D1 hD1D _ _ (ht' _)
        (mul_nonneg (mul_nonneg hJ0 hM) (hr' _))).trans (ENNReal.ofReal_le_ofReal ?_))
      refine le_trans (le_of_eq ?_) (hmono CJ _ hJ0 hCJ (mul_nonneg (ht' _) (hr' _)))
      rw [show (-1 : ℝ) / 2 = -(1 / 2) by ring]
      ring
    · refine (eLpNorm_heat_le_self (hmg j J).aestronglyMeasurable ht hp).trans
        ((hgJ j).trans (ENNReal.ofReal_le_ofReal ?_))
      refine le_trans ?_ (hmono CJ _ hJ0 hCJ (hr' _))
      exact le_mul_of_one_le_left (mul_nonneg (mul_nonneg hJ0 hM) (hr' _)) h1D
  · rw [mul_add, ← mul_add]
    refine hfinal _ _ (mul_nonneg (ht' _) (hr' _)) (mul_nonneg (ht' _) (hr' _))
      (fun j => ?_) (fun j => ?_)
    · have e1 : heat t (iterD e (J ++ [j]) fun y => bheat a j r y * u y) =
          iterD e (J ++ [j]) (heat t fun y => bheat a j r y * u y) :=
        (hcomm (hfs j) (hbf j) _).symm
      rw [e1]
      have hm0 : MemLp (fun y => bheat a j r y * u y) p volume := hmf j []
      refine (hD2 (J ++ [j]) (by simp) p p _ t hp le_rfl hm0 ht).trans ?_
      rw [hexp, Nat.cast_add, Nat.cast_one]
      refine (mul_le_mul_right (hf0 j) _).trans ((hDle D2 hD2D _ _ (ht' _)
        (mul_nonneg (mul_nonneg h00 hM) (hr' _))).trans (ENNReal.ofReal_le_ofReal ?_))
      refine le_trans (le_of_eq ?_) (hmono C0 _ h00 hC0C (mul_nonneg (ht' _) (hr' _)))
      ring
    · have e1 : heat t (iterD e J fun y => bheat a j r y * bheat a j r y * u y) =
          iterD e J (heat t fun y => bheat a j r y * bheat a j r y * u y) :=
        (hcomm (hgs j) (hbg j) _).symm
      rw [e1]
      have hm0 : MemLp (fun y => bheat a j r y * bheat a j r y * u y) p volume := hmg j []
      refine (hD3 J rfl p p _ t hp le_rfl hm0 ht).trans ?_
      rw [hexp]
      refine (mul_le_mul_right (hg0 j) _).trans ((hDle D3 hD3D _ _ (ht' _)
        (mul_nonneg (mul_nonneg h00 hM) (hr' _))).trans (ENNReal.ofReal_le_ofReal ?_))
      refine le_trans (le_of_eq ?_) (hmono C0 _ h00 hC0C (mul_nonneg (ht' _) (hr' _)))
      ring

end Magnetic
