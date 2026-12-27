module

public import css_gwp.Strichartz.Classical.Paths
import css_gwp.Picard.Path.Slices
import css_gwp.Picard.Path.Sup
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# The test functions for the Strichartz estimate

Section 8 of the paper, Lemma 8.3. Let `u` be an `H^∞` path, `2 < a < ∞` and `2 ≤ b < ∞`.
If `v(t) = u(t, ·)` satisfies `|∫ ⟪v, G⟫ dt| ≤ C D ‖G‖_{L^{a'}_t L^{b'}_x}` for all bounded
`G : ℝ → L²` supported in `[0, T]`, then `‖u‖_{L^a_t L^b_x} ≤ C D`. The test function is
`G(t) = ‖v(t)‖_b^{a-b} |v(t)|^{b-2} v(t)`, restricted to the times where `‖v(t)‖_b ≥ δ`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

public section

namespace Magnetic

/-- A function into a second countable metric space is measurable if its distance to every point
is measurable. -/
private theorem classicalDual_measurable_of_dist {α E : Type*} [MeasurableSpace α]
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {f : α → E} (h : ∀ c : E, Measurable fun a => dist (f a) c) : Measurable f := by
  refine measurable_of_isOpen fun s hs => ?_
  set B : Set (Set E) := {t | ∃ c r, t = Metric.ball c r ∧ t ⊆ s} with hB
  have hU : ⋃₀ B = s := by
    refine subset_antisymm (sUnion_subset fun t ht => ?_) fun x hx => ?_
    · obtain ⟨c, r, _, hts⟩ := ht
      exact hts
    obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 hs x hx
    exact ⟨_, ⟨x, r, rfl, hrs⟩, Metric.mem_ball_self hr⟩
  obtain ⟨S, hSc, hSB, hSU⟩ : ∃ S : Set (Set E), S.Countable ∧ S ⊆ B ∧ ⋃₀ S = ⋃₀ B := by
    obtain ⟨S, h1, h2, h3⟩ := TopologicalSpace.isOpen_sUnion_countable B (by
      rintro t ⟨c, r, rfl, _⟩
      exact Metric.isOpen_ball)
    exact ⟨S, h1, h2, h3⟩
  rw [← hU, ← hSU, preimage_sUnion]
  refine MeasurableSet.biUnion hSc fun t ht => ?_
  obtain ⟨c, r, rfl, _⟩ := hSB ht
  exact h c measurableSet_Iio

/-- A jointly measurable function with square integrable slices is measurable into `L²`. -/
private theorem classicalDual_stronglyMeasurable_toLp {g : ℝ × Plane → ℂ}
    (hg : StronglyMeasurable g) (hm : ∀ t, MemLp (fun x => g (t, x)) 2 volume) :
    StronglyMeasurable fun t => (hm t).toLp (fun x => g (t, x)) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let : MeasurableSpace (Lp ℂ 2 (volume : Measure Plane)) := borel _
  have : BorelSpace (Lp ℂ 2 (volume : Measure Plane)) := ⟨rfl⟩
  refine Measurable.stronglyMeasurable (classicalDual_measurable_of_dist fun c => ?_)
  have h : (fun t => dist ((hm t).toLp (fun x => g (t, x))) c) =
      fun t => ((∫⁻ x, ‖g (t, x) - c x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)).toReal := by
    funext t
    rw [Lp.dist_def, eLpNorm_congr_ae ((hm t).coeFn_toLp.sub (EventuallyEq.refl _ c)),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        ((hm t).aestronglyMeasurable.sub (Lp.aestronglyMeasurable c))]
    rfl
  rw [h]
  refine ((Measurable.lintegral_prod_right ?_).pow_const _).ennreal_toReal
  exact ((hg.sub ((Lp.stronglyMeasurable c).comp_measurable measurable_snd)).eNorm).pow_const _

/-! ### The test function at a fixed time

Here `f` is the slice `u(t, ·)`, `N = ‖f‖_b` and the test function is `N^{a-b} |f|^{b-2} f`. -/

/-- Interpolation between `L²` and `L^∞`: `∫ |f|^c ≤ M^{c-2} M₂²` for `c ≥ 2`. -/
private theorem classicalDual_interpolate {f : Plane → ℂ} {M M2 : ℝ≥0∞} {c : ℝ}
    (hM : M ≠ ⊤) (hfm : AEStronglyMeasurable f volume) (hf : ∀ x, ‖f x‖ₑ ≤ M)
    (h2 : eLpNorm f 2 volume ≤ M2) (hc : 2 ≤ c) :
    ∫⁻ x, ‖f x‖ₑ ^ c ≤ M ^ (c - 2) * M2 ^ (2 : ℝ) := by
  have h2' : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ≤ M2 ^ (2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hfm,
      ENNReal.toReal_ofNat, one_div, ENNReal.rpow_inv_le_iff two_pos] at h2
    exact h2
  refine le_trans ?_ (mul_le_mul_right h2' (M ^ (c - 2)))
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) hM)]
  refine lintegral_mono fun x => ?_
  calc ‖f x‖ₑ ^ c = ‖f x‖ₑ ^ (c - 2) * ‖f x‖ₑ ^ (2 : ℝ) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_two, sub_add_cancel]
    _ ≤ M ^ (c - 2) * ‖f x‖ₑ ^ (2 : ℝ) :=
        mul_le_mul_left (ENNReal.rpow_le_rpow (hf x) (by linarith)) _

/-- `|A |z|^{b-2} z| = A |z|^{b-1}`. -/
private theorem classicalDual_enorm {A b : ℝ} (hA : 0 ≤ A) (hb : 2 ≤ b) (z : ℂ) :
    ‖((A * ‖z‖ ^ (b - 2) : ℝ) : ℂ) * z‖ₑ = ENNReal.ofReal A * ‖z‖ₑ ^ (b - 1) := by
  have hpow1 : ‖z‖ ^ (b - 2) * ‖z‖ = ‖z‖ ^ (b - 1) := by
    have := Real.rpow_add_one' (norm_nonneg z) (y := b - 2) (by linarith : b - 2 + 1 ≠ 0)
    rw [show b - 2 + 1 = b - 1 by ring] at this
    exact this.symm
  rw [← ofReal_norm, ← ofReal_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith), ← ENNReal.ofReal_mul hA,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg hA (Real.rpow_nonneg (norm_nonneg _) _)), mul_assoc, hpow1]

/-- `‖N^{a-b} |f|^{b-2} f‖_{L^{b'}} = N^{a-1}` if `N = ‖f‖_b > 0`. -/
private theorem classicalDual_eLpNorm_conj {f g : Plane → ℂ} {a b N : ℝ} (hb : 2 ≤ b)
    (hN : 0 < N) (hf : ∫⁻ x, ‖f x‖ₑ ^ b = ENNReal.ofReal (N ^ b))
    (hgm : AEStronglyMeasurable g volume)
    (hg : ∀ x, g x = ((N ^ (a - b) * ‖f x‖ ^ (b - 2) : ℝ) : ℂ) * f x) :
    eLpNorm g (ENNReal.ofReal (b / (b - 1))) volume = ENNReal.ofReal (N ^ (a - 1)) := by
  have hb0 : 0 < b := by linarith
  have hb1 : 0 < b - 1 := by linarith
  have hb' : 0 < b / (b - 1) := div_pos hb0 hb1
  have hA : 0 ≤ N ^ (a - b) := Real.rpow_nonneg hN.le _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (ENNReal.ofReal_pos.2 hb').ne' ENNReal.ofReal_ne_top hgm, ENNReal.toReal_ofReal hb'.le]
  have he : ∀ x, ‖g x‖ₑ ^ (b / (b - 1)) =
      ENNReal.ofReal (N ^ (a - b)) ^ (b / (b - 1)) * ‖f x‖ₑ ^ b := fun x => by
    rw [hg, classicalDual_enorm hA hb, ENNReal.mul_rpow_of_nonneg _ _ hb'.le,
      ← ENNReal.rpow_mul, mul_div_cancel₀ _ hb1.ne']
  simp_rw [he]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hb'.le ENNReal.ofReal_ne_top),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hb'.ne', ENNReal.rpow_one, hf, one_div_div,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hN.le _) (div_nonneg hb1.le hb0.le),
    ← ENNReal.ofReal_mul hA, ← Real.rpow_mul hN.le, mul_div_cancel₀ _ hb0.ne',
    ← Real.rpow_add hN, show a - b + (b - 1) = a - 1 by ring]

/-- The pairing of `f` with `N^{a-b} |f|^{b-2} f` is `N^a`. -/
private theorem classicalDual_pairing {f g : Plane → ℂ} {a b N : ℝ} (hb : 2 ≤ b) (hN : 0 < N)
    (hfc : Continuous f) (hf : ∫⁻ x, ‖f x‖ₑ ^ b = ENNReal.ofReal (N ^ b))
    (hg : ∀ x, g x = ((N ^ (a - b) * ‖f x‖ ^ (b - 2) : ℝ) : ℂ) * f x) :
    ∫ x, ⟪f x, g x⟫_ℂ = ((N ^ a : ℝ) : ℂ) := by
  have hb0 : 0 < b := by linarith
  have he : (fun x => ⟪f x, g x⟫_ℂ) = fun x => ((N ^ (a - b) * ‖f x‖ ^ b : ℝ) : ℂ) := by
    funext x
    rw [hg, RCLike.inner_apply, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, mul_assoc,
      ← Real.rpow_add_natCast' (norm_nonneg _) (by push_cast; linarith)]
    norm_num
  have hint : ∫ x, ‖f x‖ ^ b = N ^ b := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)
      (hfc.norm.rpow_const fun _ => Or.inr hb0.le).aestronglyMeasurable]
    have he : ∀ x, ENNReal.ofReal (‖f x‖ ^ b) = ‖f x‖ₑ ^ b := fun x => by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hb0.le]
    simp_rw [he]
    rw [hf, ENNReal.toReal_ofReal (Real.rpow_nonneg hN.le _)]
  rw [he, integral_complex_ofReal, integral_const_mul, hint, ← Real.rpow_add hN, sub_add_cancel]

/-! ### The test function in time -/

/-- The test function `N^{a-b} |w|^{b-2} w`, restricted to the times in `E`. -/
private noncomputable def classicalDualFun (E : Set ℝ) (N : ℝ → ℝ) (w : ℝ × Plane → ℂ)
    (a b : ℝ) : ℝ × Plane → ℂ :=
  (Prod.fst ⁻¹' E).indicator fun z =>
    ((N z.1 ^ (a - b) * ‖w z‖ ^ (b - 2) : ℝ) : ℂ) * w z

/-- For `δ ≤ N ≤ Nmax` on `E`, the test function is uniformly bounded in `L²`. -/
private theorem classicalDual_eLpNorm_two_le {E : Set ℝ} {N : ℝ → ℝ} {w : ℝ × Plane → ℂ}
    {a b δ Nmax : ℝ} {M M2 : ℝ≥0∞} (hb : 2 ≤ b) (hδ : 0 < δ) (hM : M ≠ ⊤) (hM2 : M2 ≠ ⊤)
    (hwc : Continuous w) (hwM : ∀ z, ‖w z‖ₑ ≤ M)
    (hE : ∀ t ∈ E, δ ≤ N t ∧ N t ≤ Nmax ∧ eLpNorm (fun x => w (t, x)) 2 volume ≤ M2)
    (hgm : StronglyMeasurable (classicalDualFun E N w a b)) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
      ∀ t, eLpNorm (fun x => classicalDualFun E N w a b (t, x)) 2 volume ≤ K := by
  refine ⟨(ENNReal.ofReal (max (δ ^ (a - b)) (Nmax ^ (a - b))) ^ (2 : ℝ) *
      (M ^ (2 * (b - 1) - 2) * M2 ^ (2 : ℝ))) ^ (1 / 2 : ℝ), ?_, fun t => ?_⟩
  · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg zero_le_two ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) hM)
        (ENNReal.rpow_ne_top_of_nonneg zero_le_two hM2)))
  by_cases ht : t ∈ E
  swap
  · have h0 : (fun x => classicalDualFun E N w a b (t, x)) = 0 := by
      funext x
      exact indicator_of_notMem (s := Prod.fst ⁻¹' E) ht _
    rw [h0, eLpNorm_zero]
    exact zero_le
  obtain ⟨hδN, hNN, h2⟩ := hE t ht
  have hN0 : 0 ≤ N t := hδ.le.trans hδN
  have hA : 0 ≤ N t ^ (a - b) := Real.rpow_nonneg hN0 _
  have hwx : AEStronglyMeasurable (fun x => w (t, x)) volume :=
    (hwc.comp (Continuous.prodMk_right t)).aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun x => classicalDualFun E N w a b (t, x)) volume :=
    (hgm.comp_measurable measurable_prodMk_left).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm,
    ENNReal.toReal_ofNat]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  have he : ∀ x, ‖classicalDualFun E N w a b (t, x)‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (N t ^ (a - b)) ^ (2 : ℝ) * ‖w (t, x)‖ₑ ^ (2 * (b - 1)) := fun x => by
    rw [show classicalDualFun E N w a b (t, x) =
        ((N t ^ (a - b) * ‖w (t, x)‖ ^ (b - 2) : ℝ) : ℂ) * w (t, x) from
        indicator_of_mem (s := Prod.fst ⁻¹' E) ht _,
      classicalDual_enorm hA hb, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
      ← ENNReal.rpow_mul, mul_comm (b - 1)]
  simp_rw [he]
  rw [lintegral_const_mul' _ _
    (ENNReal.rpow_ne_top_of_nonneg zero_le_two ENNReal.ofReal_ne_top)]
  refine mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) zero_le_two)
    (classicalDual_interpolate hM hwx (fun x => hwM _) h2 (by linarith))
  rcases le_total 0 (a - b) with hab' | hab'
  · exact le_max_of_le_right (Real.rpow_le_rpow hN0 hNN hab')
  · exact le_max_of_le_left (Real.rpow_le_rpow_of_nonpos hδ hδN hab')

/-- `‖1_E N^{a-1}‖_{L^{a'}} = (∫_E N^a)^{(a-1)/a}`. -/
private theorem classicalDual_eLpNorm_time {E : Set ℝ} {N : ℝ → ℝ} {a : ℝ} (ha : 1 < a)
    (hEm : MeasurableSet E) (hNm : Measurable N) (hN0 : ∀ t, 0 ≤ N t) :
    eLpNorm (E.indicator fun t => ENNReal.ofReal (N t ^ (a - 1)))
        (ENNReal.ofReal (a / (a - 1))) volume =
      (∫⁻ t in E, ENNReal.ofReal (N t ^ a)) ^ ((a - 1) / a) := by
  have ha1 : 0 < a - 1 := by linarith
  have ha' : 0 < a / (a - 1) := div_pos (by linarith) ha1
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 ha').ne'
      ENNReal.ofReal_ne_top
      (((hNm.pow_const _).ennreal_ofReal.indicator hEm).aestronglyMeasurable),
    ENNReal.toReal_ofReal ha'.le, one_div_div, ← lintegral_indicator hEm]
  congr 1
  refine lintegral_congr fun t => ?_
  rw [eNorm_eq_self]
  by_cases ht : t ∈ E
  · rw [indicator_of_mem ht, indicator_of_mem ht, ENNReal.ofReal_rpow_of_nonneg
      (Real.rpow_nonneg (hN0 t) _) ha'.le, ← Real.rpow_mul (hN0 t),
      mul_div_cancel₀ _ ha1.ne']
  · rw [indicator_of_notMem ht, indicator_of_notMem ht, ENNReal.zero_rpow_of_pos ha']

/-- If `I ≤ K I^{(a-1)/a}` with `I` finite, then `I^{1/a} ≤ K`. -/
private theorem classicalDual_absorb {I K : ℝ≥0∞} {a : ℝ} (ha : 1 < a) (hI : I ≠ ⊤)
    (h : I ≤ K * I ^ ((a - 1) / a)) : I ^ a⁻¹ ≤ K := by
  have ha0 : 0 < a := by linarith
  rcases eq_or_ne I 0 with hI0 | hI0
  · rw [hI0, ENNReal.zero_rpow_of_pos (inv_pos.2 ha0)]
    exact zero_le
  have hc0 : I ^ ((a - 1) / a) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hI0) hI).ne'
  have hct : I ^ ((a - 1) / a) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (div_nonneg (by linarith) ha0.le) hI
  refine (ENNReal.mul_le_mul_iff_left hc0 hct).1 ?_
  rw [← ENNReal.rpow_add _ _ hI0 hI,
    show a⁻¹ + (a - 1) / a = 1 by field_simp; ring, ENNReal.rpow_one]
  exact h

/-- The estimate on the set of times where `N ≥ δ`, obtained from the duality hypothesis with the
test function `N^{a-b} |u|^{b-2} u`. -/
private theorem classicalDual_truncated {T a b δ Nmax : ℝ} {u : HPlane → ℂ}
    {w : ℝ × Plane → ℂ} {N : ℝ → ℝ} {M M2 K₀ : ℝ≥0∞} (ha : 2 < a) (hb : 2 ≤ b) (hδ : 0 < δ)
    (hM : M ≠ ⊤) (hM2 : M2 ≠ ⊤) (hwc : Continuous w) (hwM : ∀ z, ‖w z‖ₑ ≤ M)
    (hNm : Measurable N) (hN0 : ∀ t, 0 ≤ N t)
    (hw : ∀ t ∈ Icc 0 T, (classicalPath T u t : Plane → ℂ) =ᵐ[volume] (fun x => w (t, x)) ∧
      eLpNorm (fun x => w (t, x)) 2 volume ≤ M2 ∧ N t ≤ Nmax ∧
      ∫⁻ x, ‖w (t, x)‖ₑ ^ b = ENNReal.ofReal (N t ^ b))
    (h : ∀ (G : ℝ → Lp ℂ 2 (volume : Measure Plane)) (M : ℝ), AEStronglyMeasurable G →
      (∀ t, ‖G t‖ ≤ M) → (∀ t ∉ Icc 0 T, G t = 0) →
      AEStronglyMeasurable (fun t => eLpNorm (G t) (ENNReal.ofReal (b / (b - 1))) volume) →
      ‖∫ t, ⟪classicalPath T u t, G t⟫_ℂ‖ₑ ≤ K₀ *
        eLpNorm (fun t => eLpNorm (G t) (ENNReal.ofReal (b / (b - 1))) volume)
          (ENNReal.ofReal (a / (a - 1))) volume) :
    (∫⁻ t in {t | t ∈ Icc 0 T ∧ δ ≤ N t}, ENNReal.ofReal (N t ^ a)) ^ a⁻¹ ≤ K₀ := by
  have ha0 : 0 < a := by linarith
  set E : Set ℝ := {t | t ∈ Icc 0 T ∧ δ ≤ N t} with hE
  have hEm : MeasurableSet E :=
    measurableSet_Icc.inter (measurableSet_le measurable_const hNm)
  have hNpos : ∀ t ∈ E, 0 < N t := fun t ht => hδ.trans_le ht.2
  set g := classicalDualFun E N w a b with hg
  have hgm : StronglyMeasurable g := by
    refine (Measurable.indicator ?_ (measurable_fst hEm)).stronglyMeasurable
    refine (Complex.measurable_ofReal.comp ?_).mul hwc.measurable
    exact ((hNm.comp measurable_fst).pow_const _).mul (hwc.measurable.norm.pow_const _)
  have hg0 : ∀ t ∉ E, (fun x => g (t, x)) = 0 := fun t ht => by
    funext x
    exact indicator_of_notMem (s := Prod.fst ⁻¹' E) ht _
  have hgE : ∀ t ∈ E, ∀ x, g (t, x) =
      ((N t ^ (a - b) * ‖w (t, x)‖ ^ (b - 2) : ℝ) : ℂ) * w (t, x) := fun t ht x =>
    indicator_of_mem (s := Prod.fst ⁻¹' E) ht _
  -- Step 1: the test function is a bounded, strongly measurable path in `L²`
  obtain ⟨K, hKfin, hgK⟩ := classicalDual_eLpNorm_two_le (a := a) (Nmax := Nmax) (M2 := M2)
    hb hδ hM hM2 hwc hwM (E := E) (fun t ht => ⟨ht.2, (hw t ht.1).2.2.1, (hw t ht.1).2.1⟩) hgm
  have hmem : ∀ t, MemLp (fun x => g (t, x)) 2 volume := fun t => by
    rw [memLp_iff, inhmgELpNorm_eq_eLpNorm one_le_two]
    exact (hgK t).trans_lt hKfin.lt_top
  set G : ℝ → Lp ℂ 2 (volume : Measure Plane) := fun t => (hmem t).toLp _ with hG
  have hGm : AEStronglyMeasurable G :=
    (classicalDual_stronglyMeasurable_toLp hgm hmem).aestronglyMeasurable
  have hGb : ∀ t, ‖G t‖ ≤ K.toReal := fun t => by
    rw [hG]
    dsimp only
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_mono hKfin (hgK t)
  have hG0 : ∀ t ∉ E, G t = 0 := fun t ht => by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    exact (hmem t).coeFn_toLp.trans (EventuallyEq.of_eq (hg0 t ht))
  -- Step 2: the mixed norm of the test function
  have hGr : (fun t => eLpNorm (G t) (ENNReal.ofReal (b / (b - 1))) volume) =
      E.indicator fun t => ENNReal.ofReal (N t ^ (a - 1)) := by
    funext t
    rw [eLpNorm_congr_ae (hmem t).coeFn_toLp]
    by_cases ht : t ∈ E
    swap
    · rw [hg0 t ht, eLpNorm_zero, indicator_of_notMem ht]
    rw [indicator_of_mem ht]
    exact classicalDual_eLpNorm_conj hb (hNpos t ht) (hw t ht.1).2.2.2
      (hmem t).aestronglyMeasurable (hgE t ht)
  set I := ∫⁻ t in E, ENNReal.ofReal (N t ^ a) with hI
  have hW : eLpNorm (fun t => eLpNorm (G t) (ENNReal.ofReal (b / (b - 1))) volume)
      (ENNReal.ofReal (a / (a - 1))) volume = I ^ ((a - 1) / a) := by
    rw [hGr]
    exact classicalDual_eLpNorm_time (by linarith) hEm hNm hN0
  -- Step 3: the pairing of `u` with the test function is `∫_E N^a`
  have hpair : ∀ t, ⟪classicalPath T u t, G t⟫_ℂ =
      ((E.indicator (fun t => N t ^ a) t : ℝ) : ℂ) := by
    intro t
    by_cases ht : t ∈ E
    swap
    · rw [hG0 t ht, inner_zero_right, indicator_of_notMem ht, Complex.ofReal_zero]
    rw [indicator_of_mem ht, L2.inner_def]
    have hae : (fun x => ⟪classicalPath T u t x, G t x⟫_ℂ) =ᵐ[volume]
        fun x => ⟪w (t, x), g (t, x)⟫_ℂ := by
      filter_upwards [(hw t ht.1).1, (hmem t).coeFn_toLp] with x h1 h2
      rw [h1, hG]
      dsimp only
      rw [h2]
    rw [integral_congr_ae hae]
    exact classicalDual_pairing hb (hNpos t ht) (hwc.comp (Continuous.prodMk_right t))
      (hw t ht.1).2.2.2 (hgE t ht)
  have hIfin : I ≠ ⊤ := by
    refine (setLIntegral_lt_top_of_le_nnreal (s := E) ?_ ⟨(Nmax ^ a).toNNReal, fun t ht => ?_⟩).ne
    · exact ((measure_mono (show E ⊆ Icc 0 T from fun t ht => ht.1)).trans_lt
        measure_Icc_lt_top).ne
    · exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hN0 t) (hw t ht.1).2.2.1 ha0.le)
  have hint : Integrable (E.indicator fun t => N t ^ a) := by
    rw [integrable_indicator_iff hEm]
    refine ⟨(hNm.pow_const a).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun t => Real.rpow_nonneg (hN0 t) _)]
    exact hIfin.lt_top
  have hpairI : ‖∫ t, ⟪classicalPath T u t, G t⟫_ℂ‖ₑ = I := by
    have h0 : ∀ t, 0 ≤ E.indicator (fun t => N t ^ a) t := fun t =>
      indicator_nonneg (fun t _ => Real.rpow_nonneg (hN0 t) _) t
    rw [integral_congr_ae (Eventually.of_forall hpair), integral_complex_ofReal, ← ofReal_norm,
      Complex.norm_real, Real.norm_of_nonneg (integral_nonneg h0),
      ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall h0), hI,
      ← lintegral_indicator hEm]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ E
    · rw [indicator_of_mem ht, indicator_of_mem ht]
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, ENNReal.ofReal_zero]
  -- Step 4: apply the hypothesis and absorb
  have hWm : AEStronglyMeasurable
      (fun t => eLpNorm (G t) (ENNReal.ofReal (b / (b - 1))) volume) := by
    rw [hGr]
    exact ((hNm.pow_const _).ennreal_ofReal.indicator hEm).aestronglyMeasurable
  have hfin := h G K.toReal hGm hGb (fun t ht => hG0 t fun h' => ht h'.1) hWm
  rw [hpairI, hW] at hfin
  exact classicalDual_absorb (by linarith) hIfin hfin

/-- Monotone convergence as `δ → 0`: it suffices to bound `∫_{N ≥ δ} N^a` for every `δ > 0`. -/
private theorem classicalDual_lintegral_le {s : Set ℝ} {N : ℝ → ℝ} {a : ℝ} {K : ℝ≥0∞}
    (ha : 0 < a) (hs : MeasurableSet s) (hNm : Measurable N) (hN0 : ∀ t, 0 ≤ N t)
    (key : ∀ δ : ℝ, 0 < δ →
      (∫⁻ t in {t | t ∈ s ∧ δ ≤ N t}, ENNReal.ofReal (N t ^ a)) ^ a⁻¹ ≤ K) :
    ∫⁻ t in s, ENNReal.ofReal (N t ^ a) ≤ K ^ a := by
  have hNa : Measurable fun t => ENNReal.ofReal (N t ^ a) := (hNm.pow_const a).ennreal_ofReal
  set E : ℕ → Set ℝ := fun n => {t | t ∈ s ∧ 1 / ((n : ℝ) + 1) ≤ N t} with hE
  have hEm : ∀ n, MeasurableSet (E n) := fun n =>
    hs.inter (measurableSet_le measurable_const hNm)
  have hmono : Monotone fun n => (E n).indicator fun t => ENNReal.ofReal (N t ^ a) := by
    intro n m hnm
    have hsub : E n ⊆ E m := fun t ht => by
      refine ⟨ht.1, le_trans ?_ ht.2⟩
      gcongr
    exact indicator_le_indicator_of_subset hsub fun _ => zero_le
  have hpt : ∀ t, s.indicator (fun t => ENNReal.ofReal (N t ^ a)) t =
      ⨆ n, (E n).indicator (fun t => ENNReal.ofReal (N t ^ a)) t := by
    intro t
    refine le_antisymm ?_ (iSup_le fun n =>
      indicator_le_indicator_of_subset (show E n ⊆ s from fun t ht => ht.1)
        (fun _ => zero_le) t)
    by_cases ht : t ∈ s
    swap
    · rw [indicator_of_notMem ht]
      exact zero_le
    rw [indicator_of_mem ht]
    rcases (hN0 t).eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow ha.ne', ENNReal.ofReal_zero]
      exact zero_le
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt h0
    refine le_iSup_of_le n ?_
    rw [indicator_of_mem (show t ∈ E n from ⟨ht, hn.le⟩)]
  rw [← lintegral_indicator hs, lintegral_congr hpt,
    lintegral_iSup (fun n => hNa.indicator (hEm n)) hmono]
  refine iSup_le fun n => ?_
  rw [lintegral_indicator (hEm n), ← ENNReal.rpow_inv_le_iff ha]
  exact key _ (by positivity)

/-- The test function argument for `‖u‖_{L^a_t L^b_x}`. -/
theorem classicalDual_test {T a b : ℝ} {u : HPlane → ℂ} (hT : 0 < T) (hu : HinfPath T u)
    (ha : 2 < a) (hb : 2 ≤ b)
    (C D : ℝ≥0∞)
    (h : ∀ (G : ℝ → Lp ℂ 2 (volume : Measure Plane)) (M : ℝ), AEStronglyMeasurable G →
      (∀ t, ‖G t‖ ≤ M) → (∀ t ∉ Icc 0 T, G t = 0) →
      AEStronglyMeasurable (fun t => eLpNorm (G t) (ENNReal.ofReal (b / (b - 1))) volume) →
      ‖∫ t, ⟪classicalPath T u t, G t⟫_ℂ‖ₑ ≤ C * D *
        eLpNorm (fun t => eLpNorm (G t) (ENNReal.ofReal (b / (b - 1))) volume)
          (ENNReal.ofReal (a / (a - 1))) volume) :
    mixedNorm (Ioo 0 T) (ENNReal.ofReal a) (ENNReal.ofReal b) u ≤ C * D := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  -- Step 1: the continuous extension `w` of `u` in time, bounded in `L^∞` and `L²`
  set w : ℝ × Plane → ℂ := fun z => u ((projIcc 0 T hT.le z.1 : ℝ), z.2) with hw
  have hwc : Continuous w := by
    refine hu.1.continuousOn.comp_continuous ?_ fun z => ⟨(projIcc 0 T hT.le z.1).2, mem_univ _⟩
    exact ((continuous_subtypeVal.comp continuous_projIcc).comp continuous_fst).prodMk
      continuous_snd
  have hws : ∀ t ∈ Icc 0 T, (fun x => w (t, x)) = sl u t := fun t ht => by
    funext x
    simp [hw, sl, projIcc_of_mem hT.le ht]
  obtain ⟨M, hM⟩ := hu.exists_norm_le hT
  obtain ⟨M2, hM2⟩ := hu.eLpNorm_slice_le hT
  have hwM : ∀ z, ‖w z‖ₑ ≤ ENNReal.ofReal M := fun z => by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hM _ ⟨(projIcc 0 T hT.le z.1).2, mem_univ _⟩)
  have hwx : ∀ t, Continuous fun x => w (t, x) := fun t =>
    hwc.comp (continuous_const.prodMk continuous_id)
  have hw2 : ∀ t ∈ Icc 0 T, eLpNorm (fun x => w (t, x)) 2 volume ≤ (M2 : ℝ≥0∞) := fun t ht => by
    rw [hws t ht]
    exact hM2 t ht
  -- Step 2: `J t = ‖u(t)‖_b^b` and `N t = ‖u(t)‖_b`
  set J : ℝ → ℝ≥0∞ := fun t => ∫⁻ x, ‖w (t, x)‖ₑ ^ b with hJ
  have hJm : Measurable J :=
    Measurable.lintegral_prod_right (hwc.measurable.eNorm.pow_const b)
  have hpow : ∀ t ∈ Icc 0 T,
      J t ≤ ENNReal.ofReal M ^ (b - 2) * (M2 : ℝ≥0∞) ^ (2 : ℝ) := fun t ht =>
    classicalDual_interpolate ENNReal.ofReal_ne_top (hwx t).aestronglyMeasurable
      (fun x => hwM _) (hw2 t ht) hb
  have hbound : ENNReal.ofReal M ^ (b - 2) * (M2 : ℝ≥0∞) ^ (2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg zero_le_two ENNReal.coe_ne_top)
  set N : ℝ → ℝ := fun t => (J t).toReal ^ b⁻¹ with hN
  have hNm : Measurable N := hJm.ennreal_toReal.pow_const _
  have hN0 : ∀ t, 0 ≤ N t := fun t => Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hNJ : ∀ t ∈ Icc 0 T, J t = ENNReal.ofReal (N t ^ b) := fun t ht => by
    rw [hN]
    dsimp only
    rw [Real.rpow_inv_rpow ENNReal.toReal_nonneg hb0.ne',
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top hbound (hpow t ht))]
  set Nmax : ℝ := ((ENNReal.ofReal M ^ (b - 2) * (M2 : ℝ≥0∞) ^ (2 : ℝ)).toReal) ^ b⁻¹ with hNmax
  have hNle : ∀ t ∈ Icc 0 T, N t ≤ Nmax := fun t ht =>
    Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hbound (hpow t ht))
      (inv_nonneg.2 hb0.le)
  -- Step 3: the estimate on the times where `N ≥ δ`, then `δ → 0`
  have hsup : ∫⁻ t in Icc 0 T, ENNReal.ofReal (N t ^ a) ≤ (C * D) ^ a :=
    classicalDual_lintegral_le ha0 measurableSet_Icc hNm hN0 fun δ hδ =>
      classicalDual_truncated (Nmax := Nmax) (M2 := (M2 : ℝ≥0∞)) ha hb hδ ENNReal.ofReal_ne_top
        ENNReal.coe_ne_top hwc hwM hNm hN0 (fun t ht =>
          ⟨(classicalPath_coeFn hT hu ht).trans (EventuallyEq.of_eq (hws t ht).symm),
            hw2 t ht, hNle t ht, hNJ t ht⟩) h
  -- Step 4: `N t` is the `L^b` norm of the slice `u(t, ·)`
  have hslice : ∀ t ∈ Ioo 0 T,
      eLpNorm (sl u t) (ENNReal.ofReal b) volume = ENNReal.ofReal (N t) := by
    intro t ht
    have htc := Ioo_subset_Icc_self ht
    rw [← hws t htc, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hb0).ne'
      ENNReal.ofReal_ne_top (hwx t).aestronglyMeasurable,
      ENNReal.toReal_ofReal hb0.le]
    change J t ^ (1 / b) = _
    rw [hNJ t htc, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hN0 t) _)
      (by positivity), ← Real.rpow_mul (hN0 t), mul_one_div_cancel hb0.ne', Real.rpow_one]
  have hae : (fun t => eLpNorm (sl u t) (ENNReal.ofReal b) volume) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t => ENNReal.ofReal (N t) :=
    (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hslice)
  unfold mixedNorm
  rw [eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (ENNReal.ofReal_pos.2 ha0).ne' ENNReal.ofReal_ne_top
    hNm.ennreal_ofReal.aestronglyMeasurable.restrict, ENNReal.toReal_ofReal ha0.le,
    one_div, ENNReal.rpow_inv_le_iff ha0]
  refine le_trans (le_of_eq ?_) ((lintegral_mono_set Ioo_subset_Icc_self).trans hsup)
  refine lintegral_congr fun t => ?_
  rw [eNorm_eq_self, ENNReal.ofReal_rpow_of_nonneg (hN0 t) ha0.le]

end Magnetic
