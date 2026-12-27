module

public import css_gwp.Caloric.Defs
import css_gwp.Caloric.Orthogonality.Schur
import css_gwp.Magnetic.MagneticFieldSmoothing
import css_gwp.Magnetic.Analysis.MagneticJet
import css_gwp.Magnetic.Covariant.Iterated

/-!
# Almost orthogonality

Paper, Section 3.2. For `r < s` the covariant derivative `𝐃^{(r)}` at heat-time `r` is written as
`𝐃^{(s)} - i (A(r) - A(s))`. The first part is integrated by parts onto the factor at heat-time
`s`; the second is estimated through `∂_s A_j = ∂^ℓ F_{ℓj}` (caloric gauge) and the smoothing of
the magnetic field. The double integral in heat-time is then bounded by Schur's test.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

open Ortho

/-! ### The connection in caloric gauge -/

private lemma caloric_fderiv_bound {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ}
    (hA : IsYMHeatFlow S A) (hc : IsCaloric S A) {z : HPlane} (hz : z ∈ slab S) (j : Fin 2)
    {M : ℝ} (hM : ∀ k, ‖fderiv ℝ (magField A) z (ex k)‖ ≤ M) :
    ‖fderiv ℝ (fun w => A w (ex j)) z es‖ ≤ M := by
  have h0 : fderiv ℝ (fun y => A y es) z = 0 := by
    have : (fun y => A y es) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_slab S).mem_nhds hz] with y hy using hc y hy
    rw [this.fderiv_eq, fderiv_fun_const, Pi.zero_apply]
  have h1 := hA.eq z hz j
  have h2 : curv A es (ex j) z = fderiv ℝ (fun w => A w (ex j)) z es := by
    simp [curv, h0]
  have hself : ∀ l : Fin 2, curv A (ex l) (ex l) = fun _ => 0 := fun l => by
    funext y; simp [curv]
  have hanti : curv A (ex 1) (ex 0) = fun y => -magField A y := by
    funext y; simp [magField, curv]
  have hmag : curv A (ex 0) (ex 1) = magField A := rfl
  rw [← h2, h1, Fin.sum_univ_two]
  fin_cases j
  · simp only [Fin.zero_eta, hself, hanti, fderiv_fun_const, Pi.zero_apply, zero_apply,
      zero_add, fderiv_fun_neg, neg_apply, norm_neg]
    exact hM 1
  · simp only [Fin.mk_one, hself, hmag, fderiv_fun_const, Pi.zero_apply, zero_apply, add_zero]
    exact hM 0

/-- In caloric gauge `|A_j(s) - A_j(r)| ≲ ‖F₀‖₂ log(s/r)`. -/
private lemma caloric_conn_diff : ∃ C : ℝ≥0, ∀ (S : ℝ) (A : HPlane → HPlane →L[ℝ] ℝ)
    (F₀ : Plane → ℝ) (M : ℝ), IsYMHeatFlow S A → IsCaloric S A → HasMagneticData S A F₀ →
    eLpNorm F₀ 2 volume ≤ ENNReal.ofReal M → 0 ≤ M → ∀ r s : ℝ, 0 < r → r ≤ s → s < S →
    ∀ (x : Plane) (j : Fin 2), ‖A (s, x) (ex j) - A (r, x) (ex j)‖ ≤ C * M * Real.log (s / r) := by
  obtain ⟨C, hC⟩ := magField_smoothing 1
  refine ⟨C, fun S A F₀ M hA hc hF hM hM0 r s hr hrs hsS x j => ?_⟩
  have hmag : ContDiffOn ℝ ∞ (magField A) (slab S) := contDiffOn_magField (isOpen_slab S) hA.smooth
  have hin : ∀ t ∈ Icc r s, ((t, x) : HPlane) ∈ slab S := fun t ht =>
    mem_slab.2 ⟨hr.trans_le ht.1, ht.2.trans_lt hsS⟩
  have hgrad : ∀ t ∈ Icc r s, ∀ k, ‖fderiv ℝ (magField A) (t, x) (ex k)‖ ≤ C * M / t := by
    intro t ht k
    have htm : t ∈ Ioo 0 S := mem_slab.1 (hin t ht)
    have ht0 : 0 < t := htm.1
    set g : Plane → ℂ := fun y => (fderiv ℝ (magField A) (t, y) (ex k) : ℂ) with hg
    have hgc : Continuous g := by
      have h1 : ContinuousOn (fun z => fderiv ℝ (magField A) z (ex k)) (slab S) :=
        (hmag.continuousOn_fderiv_of_isOpen (isOpen_slab S) (by simp)).clm_apply
          continuousOn_const
      exact Complex.continuous_ofReal.comp (continuous_slice_of_continuousOn_slab h1 htm)
    have hslice : (fun y => iterCovD 0 ex (List.ofFn fun _ : Fin 1 => k)
        (fun z => (magField A z : ℂ)) (t, y)) = g := by
      funext y
      have hd : DifferentiableAt ℝ (magField A) (t, y) :=
        (hmag.contDiffAt ((isOpen_slab S).mem_nhds (mem_slab.2 htm))).differentiableAt (by simp)
      have : fderiv ℝ (fun z => (magField A z : ℂ)) (t, y) =
          Complex.ofRealCLM.comp (fderiv ℝ (magField A) (t, y)) :=
        (Complex.ofRealCLM.hasFDerivAt.comp _ hd.hasFDerivAt).fderiv
      simp [iterCovD, covD, this, hg]
    have h1 : parNorm 0 (1 / 2 - ((⊤ : ℝ≥0∞)⁻¹).toReal) 1 ⊤ (fun z => (magField A z : ℂ)) t ≤
        C * eLpNorm F₀ 2 volume :=
      (le_supNorm htm).trans (hC ⊤ S A F₀ le_top hA hF)
    have h2 : ENNReal.ofReal t * eLpNorm g ⊤ volume ≤ ENNReal.ofReal (C * M) := by
      refine le_trans ?_ (le_trans h1 (le_of_le_of_eq (mul_le_mul_right hM _) ?_))
      · rw [parNorm]
        have he : (1 / 2 - ((⊤ : ℝ≥0∞)⁻¹).toReal + ((1 : ℕ) : ℝ) / 2) = 1 := by norm_num
        rw [he, Real.rpow_one]
        refine mul_le_mul_right ?_ _
        rw [← hslice]
        exact Finset.single_le_sum (f := fun J : Fin 1 → Fin 2 => eLpNorm
          (fun y => iterCovD 0 ex (List.ofFn J) (fun z => (magField A z : ℂ)) (t, y)) ⊤ volume)
          (a := fun _ => k) (fun _ _ => zero_le) (Finset.mem_univ fun _ => k)
      · rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C), ENNReal.ofReal_coe_nnreal]
    have h3 := (mul_le_mul_right (eNorm_le_eLpNorm_top_of_continuous hgc x) _).trans h2
    rw [← ofReal_norm, ← ENNReal.ofReal_mul ht0.le,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg C) hM0), hg, Complex.norm_real] at h3
    rw [le_div_iff₀ ht0, mul_comm]
    exact h3
  set d : ℝ → ℝ := fun t => fderiv ℝ (fun w => A w (ex j)) (t, x) es with hd
  have hAj : ContDiffOn ℝ ∞ (fun w => A w (ex j)) (slab S) := hA.smooth.clm_apply contDiffOn_const
  have hder : ∀ t ∈ uIcc r s, HasDerivAt (fun u => A (u, x) (ex j)) (d t) t := by
    intro t ht
    rw [uIcc_of_le hrs] at ht
    have h := ((hAj.contDiffAt ((isOpen_slab S).mem_nhds (hin t ht))).differentiableAt
      (by simp)).hasFDerivAt
    exact (h.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x)).hasDerivAt
  have hdc : ContinuousOn d (uIcc r s) := by
    rw [uIcc_of_le hrs]
    have h1 : ContinuousOn (fun z => fderiv ℝ (fun w => A w (ex j)) z es) (slab S) :=
      (hAj.continuousOn_fderiv_of_isOpen (isOpen_slab S) (by simp)).clm_apply continuousOn_const
    exact h1.comp (Continuous.prodMk_left x).continuousOn hin
  have h0 : (0 : ℝ) ∉ uIcc r s := by
    rw [uIcc_of_le hrs]
    exact fun h => absurd h.1 (not_le.2 hr)
  have hbi : IntervalIntegrable (fun t : ℝ => C * M * t⁻¹) volume r s :=
    (intervalIntegral.intervalIntegrable_inv (fun t ht (h : t = 0) => h0 (h ▸ ht))
      continuousOn_id).const_mul _
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hder hdc.intervalIntegrable]
  refine (intervalIntegral.norm_integral_le_of_norm_le hrs
    (Eventually.of_forall fun t ht => ?_) hbi).trans_eq ?_
  · have ht' : t ∈ Icc r s := Ioc_subset_Icc_self ht
    rw [← div_eq_mul_inv]
    exact caloric_fderiv_bound hA hc (hin t ht') j (hgrad t ht')
  · rw [intervalIntegral.integral_const_mul, integral_inv h0]

/-! ### The estimate at two fixed heat-times -/

private lemma eNorm_integral_conj_mul_le {u w : Plane → ℂ} (hu : AEStronglyMeasurable u volume)
    (hw : AEStronglyMeasurable w volume) :
    ‖∫ x, conj (u x) * w x‖ₑ ≤ eLpNorm u 2 volume * eLpNorm w 2 volume := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have h := cauchy_schwarz (μ := volume) hu.eNorm hw.eNorm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hu,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hw]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) h
  rw [eNorm_mul, RCLike.eNorm_conj]

/-- Integration by parts at a fixed heat-time, with the connection split into the part `a` that is
integrated by parts and the bounded remainder `b - a`. -/
private lemma eNorm_integral_split_le {u v : Plane → ℂ} {a b : Plane → ℝ} {k : Fin 2} {K : ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (ha : Continuous a) (hb : Continuous b)
    (hu2 : MemLp u 2 volume) (hv2 : MemLp v 2 volume)
    (hDu : MemLp (fun x => fderiv ℝ u x (e k) - Complex.I * (a x : ℂ) * u x) 2 volume)
    (hK : ∀ x, ‖a x - b x‖ ≤ K) :
    ‖∫ x, conj (u x) * (fderiv ℝ v x (e k) - Complex.I * (b x : ℂ) * v x)‖ₑ ≤
      eLpNorm (fun x => fderiv ℝ u x (e k) - Complex.I * (a x : ℂ) * u x) 2 volume *
          eLpNorm v 2 volume +
        ENNReal.ofReal K * (eLpNorm u 2 volume * eLpNorm v 2 volume) := by
  set Du : Plane → ℂ := fun x => fderiv ℝ u x (e k) - Complex.I * (a x : ℂ) * u x with hDudef
  set Dv : Plane → ℂ := fun x => fderiv ℝ v x (e k) - Complex.I * (b x : ℂ) * v x with hDvdef
  set w : Plane → ℂ := fun x => ((a x - b x : ℝ) : ℂ) * v x with hwdef
  by_cases hint : Integrable (fun x => conj (u x) * Dv x)
  swap
  · rw [integral_undef hint, eNorm_zero]
    exact zero_le
  have hwm : AEStronglyMeasurable w volume :=
    (Complex.continuous_ofReal.comp (ha.sub hb)).aestronglyMeasurable.mul hv2.aestronglyMeasurable
  have hwle : ∀ x, ‖w x‖ ≤ K * ‖v x‖ := fun x => by
    rw [hwdef, norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _)
  have hw2 : MemLp w 2 volume := hv2.of_le_mul hwm (Eventually.of_forall hwle)
  have hIw : Integrable (fun x => conj (u x) * w x) := hu2.star.integrable_mul hw2
  have hDa : Integrable (fun x => conj (u x) * (Dv x - Complex.I * w x)) := by
    refine (hint.sub (hIw.const_mul Complex.I)).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]; ring
  have hDuv : Integrable (fun x => conj (Du x) * v x) := hDu.star.integrable_mul hv2
  have huv : Integrable (fun x => conj (u x) * v x) := hu2.star.integrable_mul hv2
  have hf : ContDiff ℝ 1 (fun x => conj (u x) * v x) :=
    (Complex.conjCLE.toContinuousLinearMap.contDiff.comp hu).mul hv
  have hder : (fun x => fderiv ℝ (fun y => conj (u y) * v y) x (e k)) =
      fun x => conj (Du x) * v x + conj (u x) * (Dv x - Complex.I * w x) := by
    funext x
    have hux : DifferentiableAt ℝ u x := hu.differentiable one_ne_zero x
    have hvx : DifferentiableAt ℝ v x := hv.differentiable one_ne_zero x
    have hc : HasFDerivAt (fun y => conj (u y))
        ((Complex.conjCLE.toContinuousLinearMap).comp (fderiv ℝ u x)) x :=
      (Complex.conjCLE.hasFDerivAt (x := u x)).comp x hux.hasFDerivAt
    rw [fderiv_fun_mul hc.differentiableAt hvx, hc.fderiv]
    simp only [hDudef, hDvdef, hwdef, add_apply, smul_apply, smul_eq_mul, map_sub, map_mul,
      Complex.conj_I, Complex.conj_ofReal, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.ofReal_sub]
    ring
  have hweak : HasWeakDeriv univ (e k) (fun x => conj (u x) * v x)
      (fun x => conj (Du x) * v x + conj (u x) * (Dv x - Complex.I * w x)) := by
    rw [← hder]
    exact hasWeakDeriv_of_contDiffOn isOpen_univ hf.contDiffOn (e k)
  have hz := integral_eq_zero_of_hasWeakDeriv hweak huv (hDuv.add hDa)
  rw [integral_add hDuv hDa, add_eq_zero_iff_eq_neg'] at hz
  have hsum : ∫ x, conj (u x) * Dv x =
      -(∫ x, conj (Du x) * v x) + Complex.I * ∫ x, conj (u x) * w x := by
    rw [← hz, ← integral_const_mul, ← integral_add hDa (hIw.const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [hsum]
  refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [eNorm_neg]
    exact eNorm_integral_conj_mul_le hDu.aestronglyMeasurable hv2.aestronglyMeasurable
  · have hI : ‖Complex.I‖ₑ = 1 := by rw [← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one]
    rw [eNorm_mul, hI, one_mul]
    refine (eNorm_integral_conj_mul_le hu2.aestronglyMeasurable hwm).trans ?_
    refine (mul_le_mul_right (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hwm
      (Eventually.of_forall hwle) 2) _).trans_eq (by ring)

/-! ### Slices -/

private lemma contDiff_slice_one {S t : ℝ} {U : HPlane → ℂ} (hU : ContDiffOn ℝ 1 U (slab S))
    (ht : t ∈ Ioo 0 S) : ContDiff ℝ 1 fun y => U (t, y) := by
  rw [← contDiffOn_univ]
  exact hU.comp (contDiff_prodMk_right t).contDiffOn fun y _ => mem_slab.2 ht

private lemma covD_slice_one {S t : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ} {U : HPlane → ℂ}
    (hU : ContDiffOn ℝ 1 U (slab S)) (ht : t ∈ Ioo 0 S) (k : Fin 2) (x : Plane) :
    covD A (ex k) U (t, x) = fderiv ℝ (fun y => U (t, y)) x (e k) -
      Complex.I * (A (t, x) (ex k) : ℂ) * U (t, x) := by
  have h : DifferentiableAt ℝ U (t, x) :=
    (hU.contDiffAt ((isOpen_slab S).mem_nhds (mem_slab.2 ht))).differentiableAt one_ne_zero
  have h2 := (h.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)).fderiv
  simp only [covD]
  rw [show (fun y => U (t, y)) = U ∘ Prod.mk t from rfl, h2]
  rfl

private lemma parNorm_order_zero (A : HPlane → HPlane →L[ℝ] ℝ) (U : HPlane → ℂ) (s : ℝ) :
    parNorm A 0 0 2 U s = eLpNorm (fun x : Plane => U (s, x)) 2 volume := by
  simp [parNorm]

private lemma parNorm_order_one (A : HPlane → HPlane →L[ℝ] ℝ) (U : HPlane → ℂ) (s : ℝ) :
    parNorm A 0 1 2 U s = ENNReal.ofReal (s ^ (1 / 2 : ℝ)) *
      ∑ k, eLpNorm (fun x : Plane => covD A (ex k) U (s, x)) 2 volume := by
  rw [parNorm, ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2)).symm]
  simp [iterCovD]

/-- The pointwise (in `(r, s)`) bound for the pairing. -/
private lemma pairing_le {S r s C M : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ} {U V : HPlane → ℂ}
    (hA : ContDiffOn ℝ ∞ A (slab S)) (hU : ContDiffOn ℝ 1 U (slab S))
    (hV : ContDiffOn ℝ 1 V (slab S)) (hr : 0 < r) (hrs : r < s) (hsS : s < S) (hC : 0 < C)
    (hM : 0 < M) (j : Fin 2)
    (hAd : ∀ x, ‖A (s, x) (ex j) - A (r, x) (ex j)‖ ≤ C * M * Real.log (s / r)) :
    ‖∫ x : Plane, conj (U (s, x)) * ((r ^ (1 / 2 : ℝ) : ℝ) * covD A (ex j) V (r, x))‖ₑ ≤
      schurK r s * parNorm A 0 1 2 U s * parNorm A 0 0 2 V r +
        ENNReal.ofReal (4 * C * M) * (ENNReal.ofReal (r ^ (1 / 4 : ℝ)) *
          parNorm A 0 0 2 V r) * (ENNReal.ofReal (s ^ (1 / 4 : ℝ)) * parNorm A 0 0 2 U s) := by
  have hs : 0 < s := hr.trans hrs
  have hsm : s ∈ Ioo 0 S := ⟨hs, hsS⟩
  have hrm : r ∈ Ioo 0 S := ⟨hr, hrs.trans hsS⟩
  set u : Plane → ℂ := fun x => U (s, x) with hudef
  set v : Plane → ℂ := fun x => V (r, x) with hvdef
  have hu : ContDiff ℝ 1 u := contDiff_slice_one hU hsm
  have hv : ContDiff ℝ 1 v := contDiff_slice_one hV hrm
  have hum : AEStronglyMeasurable u volume := hu.continuous.aestronglyMeasurable
  have hvm : AEStronglyMeasurable v volume := hv.continuous.aestronglyMeasurable
  rw [parNorm_order_zero, parNorm_order_zero]
  change _ ≤ schurK r s * parNorm A 0 1 2 U s * eLpNorm v 2 volume +
    ENNReal.ofReal (4 * C * M) * (ENNReal.ofReal (r ^ (1 / 4 : ℝ)) * eLpNorm v 2 volume) *
      (ENNReal.ofReal (s ^ (1 / 4 : ℝ)) * eLpNorm u 2 volume)
  by_cases hu0 : eLpNorm u 2 volume = 0
  · have : u = 0 := Measure.eq_of_ae_eq ((eLpNorm_eq_zero_iff two_ne_zero).1 hu0)
      hu.continuous continuous_const
    have h0 : ∀ x, U (s, x) = 0 := fun x => congrFun this x
    simp [h0]
  by_cases hv0 : eLpNorm v 2 volume = 0
  · have : v = fun _ => 0 := Measure.eq_of_ae_eq ((eLpNorm_eq_zero_iff two_ne_zero).1 hv0)
      hv.continuous continuous_const
    have h0 : ∀ x, covD A (ex j) V (r, x) = 0 := fun x => by
      have hx : V (r, x) = 0 := congrFun this x
      rw [covD_slice_one hV hrm, ← hvdef, this, hx]
      simp
    simp [h0]
  have hlog : 0 < Real.log (s / r) := Real.log_pos ((one_lt_div hr).2 hrs)
  have hk4 : ENNReal.ofReal (4 * C * M) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hr4 : ENNReal.ofReal (r ^ (1 / 4 : ℝ)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hs4 : ENNReal.ofReal (s ^ (1 / 4 : ℝ)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hK0 : schurK r s ≠ 0 := by
    rw [schurK, ite_eq_left hrs, Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  by_cases huT : eLpNorm u 2 volume = ⊤
  · rw [huT, ENNReal.mul_top hs4, ENNReal.mul_top (mul_ne_zero hk4 (mul_ne_zero hr4 hv0)),
      add_top]
    exact le_top
  by_cases hvT : eLpNorm v 2 volume = ⊤
  · rw [hvT, ENNReal.mul_top hr4, ENNReal.mul_top hk4, ENNReal.top_mul (mul_ne_zero hs4 hu0),
      add_top]
    exact le_top
  by_cases hDT : parNorm A 0 1 2 U s = ⊤
  · rw [hDT, ENNReal.mul_top hK0, ENNReal.top_mul hv0, top_add]
    exact le_top
  have hu2 : MemLp u 2 volume :=
    memLp_of_eLpNorm_lt_top' two_ne_zero (lt_top_iff_ne_top.2 huT)
  have hv2 : MemLp v 2 volume :=
    memLp_of_eLpNorm_lt_top' two_ne_zero (lt_top_iff_ne_top.2 hvT)
  have hcov : (fun x => covD A (ex j) U (s, x)) =
      fun x => fderiv ℝ u x (e j) - Complex.I * (A (s, x) (ex j) : ℂ) * u x :=
    funext fun x => covD_slice_one hU hsm j x
  have hAc : ∀ t ∈ Ioo 0 S, Continuous fun x : Plane => A (t, x) (ex j) := fun t ht =>
    continuous_slice_of_continuousOn_slab
      (f := fun z => A z (ex j)) (hA.continuousOn.clm_apply continuousOn_const) ht
  have hDm : AEStronglyMeasurable
      (fun x => fderiv ℝ u x (e j) - Complex.I * (A (s, x) (ex j) : ℂ) * u x) volume := by
    have h1 : Continuous fun x => fderiv ℝ u x (e j) :=
      (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (h1.sub ((continuous_const.mul (Complex.continuous_ofReal.comp (hAc s hsm))).mul
      hu.continuous)).aestronglyMeasurable
  have hDle : ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * eLpNorm
      (fun x => fderiv ℝ u x (e j) - Complex.I * (A (s, x) (ex j) : ℂ) * u x) 2 volume ≤
        parNorm A 0 1 2 U s := by
    rw [parNorm_order_one, ← hcov]
    exact mul_le_mul_right (Finset.single_le_sum
      (f := fun k => eLpNorm (fun x => covD A (ex k) U (s, x)) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ j)) _
  have hsh : ENNReal.ofReal (s ^ (1 / 2 : ℝ)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hD2 : MemLp (fun x => fderiv ℝ u x (e j) - Complex.I * (A (s, x) (ex j) : ℂ) * u x)
      2 volume := by
    refine memLp_of_eLpNorm_lt_top' two_ne_zero (lt_top_iff_ne_top.2 fun h => hDT ?_)
    rw [h, ENNReal.mul_top hsh, top_le_iff] at hDle
    exact hDle
  have hmain := eNorm_integral_split_le (k := j) (a := fun x => A (s, x) (ex j))
    (b := fun x => A (r, x) (ex j)) (K := C * M * Real.log (s / r)) hu hv (hAc s hsm) (hAc r hrm)
    hu2 hv2 hD2 hAd
  have hrh : ‖((r ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (r ^ (1 / 2 : ℝ)) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have heq : (∫ x : Plane, conj (U (s, x)) * ((r ^ (1 / 2 : ℝ) : ℝ) * covD A (ex j) V (r, x))) =
      ((r ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ∫ x, conj (u x) *
        (fderiv ℝ v x (e j) - Complex.I * (A (r, x) (ex j) : ℂ) * v x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change conj (U (s, x)) * (_ * covD A (ex j) V (r, x)) = _
    rw [covD_slice_one hV hrm]
    ring
  rw [heq, eNorm_mul, hrh]
  refine (mul_le_mul_right hmain _).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · have hk : schurK r s * ENNReal.ofReal (s ^ (1 / 2 : ℝ)) =
        ENNReal.ofReal (r ^ (1 / 2 : ℝ)) := by
      rw [schurK, ite_eq_left hrs, ← ENNReal.ofReal_mul (by positivity),
        ← Real.mul_rpow (by positivity) hs.le, div_mul_cancel₀ _ hs.ne']
    rw [← mul_assoc]
    refine mul_le_mul_left ?_ _
    rw [← hk, mul_assoc]
    exact mul_le_mul_right hDle _
  · have hreal : r ^ (1 / 2 : ℝ) * (C * M * Real.log (s / r)) ≤
        4 * C * M * r ^ (1 / 4 : ℝ) * s ^ (1 / 4 : ℝ) := by
      have h1 := Real.log_le_rpow_div (x := s / r) (by positivity) (ε := 1 / 4) (by norm_num)
      have h2 : r ^ (1 / 2 : ℝ) * (s / r) ^ (1 / 4 : ℝ) =
          r ^ (1 / 4 : ℝ) * s ^ (1 / 4 : ℝ) := by
        rw [Real.div_rpow hs.le hr.le, show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num,
          Real.rpow_add hr]
        have : r ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
        field_simp
      calc r ^ (1 / 2 : ℝ) * (C * M * Real.log (s / r))
          ≤ r ^ (1 / 2 : ℝ) * (C * M * ((s / r) ^ (1 / 4 : ℝ) / (1 / 4))) := by gcongr
        _ = 4 * C * M * (r ^ (1 / 2 : ℝ) * (s / r) ^ (1 / 4 : ℝ)) := by ring
        _ = _ := by rw [h2]; ring
    have h := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ r ^ (1 / 2 : ℝ)),
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * C * M * r ^ (1 / 4 : ℝ)),
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * C * M)] at h
    refine le_trans (le_of_eq (mul_assoc _ _ _).symm) ?_
    exact (mul_le_mul_left h _).trans_eq (by ring)

/-! ### Almost orthogonality -/

/-- **Almost orthogonality** (paper, Section 3.2), on a subinterval `(s₁, s₂)` of `(0, S)` and with
absolute values inside the integrals in heat-time:
`∫∫_{r<s} |⟨U(s), r^{1/2} 𝐃_j V(r)⟩| ds/s dr/r ≲ (‖U‖ + ‖s^{1/2} 𝐃 U‖) ‖V‖`,
the norms on the right being in `L²_{ds/s} L²_x`. -/
theorem almost_orthogonality : ∃ C : ℝ≥0, ∀ (S s₁ s₂ : ℝ) (A : HPlane → HPlane →L[ℝ] ℝ)
    (F₀ : Plane → ℝ) (U V : HPlane → ℂ) (j : Fin 2), 0 < S → IsYMHeatFlow S A → IsCaloric S A →
    HasMagneticData S A F₀ → eLpNorm F₀ 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) →
    ContDiffOn ℝ 1 U (slab S) → ContDiffOn ℝ 1 V (slab S) → 0 ≤ s₁ → s₂ ≤ S →
    ∫⁻ r in Ioo s₁ s₂, ENNReal.ofReal r⁻¹ * ∫⁻ s in Ioo r s₂, ENNReal.ofReal s⁻¹ *
        ‖∫ x : Plane, conj (U (s, x)) * ((r ^ (1 / 2 : ℝ) : ℝ) * covD A (ex j) V (r, x))‖ₑ ≤
      C * (scaleNorm (Ioo s₁ s₂) 2 (parNorm A 0 0 2 U) +
          scaleNorm (Ioo s₁ s₂) 2 (parNorm A 0 1 2 U)) *
        scaleNorm (Ioo s₁ s₂) 2 (parNorm A 0 0 2 V) := by
  obtain ⟨CA, hCA⟩ := caloric_conn_diff
  refine ⟨2 + 8 * (CA + 1), fun S s₁ s₂ A F₀ U V j hS hA hc hF hF0 hU hV h1 h2 => ?_⟩
  set I := Ioo s₁ s₂ with hIdef
  have hIm : MeasurableSet I := measurableSet_Ioo
  have hI0 : I ⊆ Ioi 0 := fun t ht => h1.trans_lt ht.1
  have hIS : I ⊆ Ioo 0 S := Ioo_subset_Ioo h1 h2
  set μ := heatMeasure I with hμ
  have : SFinite μ := by rw [hμ, heatMeasure]; infer_instance
  set M : ℝ := S ^ (-(1 / 2) : ℝ) with hMdef
  have hM : 0 < M := Real.rpow_pos_of_pos hS _
  set C : ℝ := (CA : ℝ) + 1 with hCdef
  have hC : 0 < C := by positivity
  -- measurability of the three norms in heat-time
  have hmeas : ∀ (W : HPlane → ℂ), ContinuousOn W (slab S) →
      AEMeasurable (fun s => eLpNorm (fun x : Plane => W (s, x)) 2 volume) (volume.restrict I) :=
    fun W hW => (aemeasurable_sliceNorm hW 2).mono_set hIS
  have hcov : ∀ k, ContinuousOn (covD A (ex k) U) (slab S) := fun k => by
    have h1 : ContinuousOn (fun z => fderiv ℝ U z (ex k)) (slab S) :=
      (hU.continuousOn_fderiv_of_isOpen (isOpen_slab S) le_rfl).clm_apply continuousOn_const
    exact h1.sub ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (hA.smooth.continuousOn.clm_apply continuousOn_const))).mul hU.continuousOn)
  have hu0 : AEMeasurable (parNorm A 0 0 2 U) (volume.restrict I) :=
    (hmeas U hU.continuousOn).congr
      (Eventually.of_forall fun s => (parNorm_order_zero A U s).symm)
  have hv0 : AEMeasurable (parNorm A 0 0 2 V) (volume.restrict I) :=
    (hmeas V hV.continuousOn).congr
      (Eventually.of_forall fun s => (parNorm_order_zero A V s).symm)
  have hu1 : AEMeasurable (parNorm A 0 1 2 U) (volume.restrict I) := by
    refine AEMeasurable.congr (f := fun s => ENNReal.ofReal (s ^ (1 / 2 : ℝ)) *
      ∑ k, eLpNorm (fun x : Plane => covD A (ex k) U (s, x)) 2 volume) ?_
      (Eventually.of_forall fun s => (parNorm_order_one A U s).symm)
    exact (by fun_prop : Measurable fun s : ℝ => ENNReal.ofReal (s ^ (1 / 2 : ℝ))).aemeasurable.mul
      (Finset.aemeasurable_fun_sum _ fun k _ => hmeas _ (hcov k))
  set a0 := hu0.mk _ with ha0
  set a1 := hu1.mk _ with ha1
  set b := hv0.mk _ with hb
  have ha0m : Measurable a0 := hu0.measurable_mk
  have ha1m : Measurable a1 := hu1.measurable_mk
  have hbm : Measurable b := hv0.measurable_mk
  -- the pointwise bound
  set near : ℝ → ℝ → ℝ≥0∞ := fun r s => schurK r s * a1 s * b r with hnear
  set far : ℝ → ℝ → ℝ≥0∞ := fun r s => ENNReal.ofReal (4 * C * M) *
    (ENNReal.ofReal (r ^ (1 / 4 : ℝ)) * b r) * (ENNReal.ofReal (s ^ (1 / 4 : ℝ)) * a0 s) with hfar
  have hfarm : ∀ r, Measurable (far r) := fun r => by
    rw [hfar]; fun_prop
  have hstep : ∫⁻ r in I, ENNReal.ofReal r⁻¹ * ∫⁻ s in Ioo r s₂, ENNReal.ofReal s⁻¹ *
        ‖∫ x : Plane, conj (U (s, x)) * ((r ^ (1 / 2 : ℝ) : ℝ) * covD A (ex j) V (r, x))‖ₑ ≤
      ∫⁻ r, ∫⁻ s, (near r s + far r s) ∂μ ∂μ := by
    rw [hμ, lintegral_heatMeasure_eq]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hIm, hv0.ae_eq_mk] with r hr hbr
    refine mul_le_mul_right ?_ _
    rw [lintegral_heatMeasure_eq]
    have hsub : Ioo r s₂ ⊆ I := Ioo_subset_Ioo_left hr.1.le
    refine le_trans (lintegral_mono_ae ?_) (lintegral_mono_set hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset hsub hu0.ae_eq_mk,
      ae_restrict_of_ae_restrict_of_subset hsub hu1.ae_eq_mk] with s hs has0 has1
    refine mul_le_mul_right ?_ _
    have hr0 : 0 < r := hI0 hr
    have hsS : s < S := hs.2.trans_le h2
    have hAd : ∀ x, ‖A (s, x) (ex j) - A (r, x) (ex j)‖ ≤ C * M * Real.log (s / r) := by
      intro x
      refine (hCA S A F₀ M hA hc hF hF0 hM.le r s hr0 hs.1.le hsS x j).trans ?_
      have : 0 ≤ Real.log (s / r) := Real.log_nonneg ((one_le_div hr0).2 hs.1.le)
      gcongr
      rw [hCdef]; linarith
    have h := pairing_le hA.smooth hU hV hr0 hs.1 hsS hC hM j hAd
    rw [has0, has1, hbr, ← ha0, ← ha1, ← hb] at h
    exact h
  -- Schur's test for the two kernels
  set N0 := (∫⁻ s, a0 s ^ 2 ∂μ) ^ (1 / 2 : ℝ) with hN0
  set N1 := (∫⁻ s, a1 s ^ 2 ∂μ) ^ (1 / 2 : ℝ) with hN1
  set NV := (∫⁻ s, b s ^ 2 ∂μ) ^ (1 / 2 : ℝ) with hNV
  have hsn : ∀ (f g : ℝ → ℝ≥0∞) (_ : AEMeasurable f (volume.restrict I)) (_ : Measurable g),
      f =ᵐ[volume.restrict I] g → scaleNorm I 2 f = (∫⁻ s, g s ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
    intro f g _ hg hfg
    have hfg' : f =ᵐ[μ] g := (heatMeasure_absolutelyContinuous I).ae_eq hfg
    rw [scaleNorm, ← hμ, eLpNorm_congr_ae hfg', eLpNorm_eq_lintegral_rpow_eNorm_toReal
      two_ne_zero ENNReal.ofNat_ne_top hg.aestronglyMeasurable]
    simp
  have hfar_le : ∫⁻ r, ∫⁻ s, far r s ∂μ ∂μ ≤ ENNReal.ofReal (8 * C) * N0 * NV := by
    set P := ∫⁻ s, ENNReal.ofReal (s ^ (1 / 4 : ℝ)) * a0 s ∂μ with hP
    set Q := ∫⁻ r, ENNReal.ofReal (r ^ (1 / 4 : ℝ)) * b r ∂μ with hQ
    set c := ENNReal.ofReal (4 * C * M) with hcdef
    have hinner : ∀ r, ∫⁻ s, far r s ∂μ =
        (ENNReal.ofReal (r ^ (1 / 4 : ℝ)) * b r) * (c * P) := by
      intro r
      rw [hfar]
      simp only []
      rw [lintegral_const_mul _ (by fun_prop), ← hP]
      ring
    simp_rw [hinner]
    rw [lintegral_mul_const _ (by fun_prop), ← hQ]
    have hP' : P ≤ ENNReal.ofReal (2 * S ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) * N0 :=
      lintegral_quarter_le hS h1 h2 ha0m
    have hQ' : Q ≤ ENNReal.ofReal (2 * S ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) * NV :=
      lintegral_quarter_le hS h1 h2 hbm
    refine (mul_le_mul' hQ' (mul_le_mul_right hP' c)).trans_eq ?_
    have hh : ENNReal.ofReal (2 * S ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (2 * S ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) =
          ENNReal.ofReal (2 * S ^ (1 / 2 : ℝ)) := by
      rw [← ENNReal.rpow_add_of_nonneg (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)]
      norm_num
    have hk : ENNReal.ofReal (2 * S ^ (1 / 2 : ℝ)) * c = ENNReal.ofReal (8 * C) := by
      rw [hcdef, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have : S ^ (1 / 2 : ℝ) * M = 1 := by
        rw [hMdef, ← Real.rpow_add hS]; norm_num
      linear_combination 8 * C * this
    set X := ENNReal.ofReal (2 * S ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) with hX
    calc X * NV * (c * (X * N0)) = X * X * c * N0 * NV := by ring
      _ = _ := by rw [hh, hk]
  have hnear_le : ∫⁻ r, ∫⁻ s, near r s ∂μ ∂μ ≤ 2 * N1 * NV := schur_near hI0 hIm ha1m hbm
  have hnm : ∀ r, Measurable (near r) := fun r => by
    have : Measurable (schurK r) := measurable_schurK.comp measurable_prodMk_left
    exact (this.mul ha1m).mul_const _
  have hfm : Measurable fun r => ∫⁻ s, far r s ∂μ := by
    refine Measurable.lintegral_prod_right' (ν := μ) (f := fun p : ℝ × ℝ => far p.1 p.2) ?_
    rw [hfar]; fun_prop
  refine hstep.trans ?_
  have hsplit : ∫⁻ r, ∫⁻ s, (near r s + far r s) ∂μ ∂μ =
      ∫⁻ r, ∫⁻ s, near r s ∂μ ∂μ + ∫⁻ r, ∫⁻ s, far r s ∂μ ∂μ := by
    simp_rw [fun r => lintegral_add_left (μ := μ) (hnm r) (far r)]
    exact lintegral_add_right _ hfm
  rw [hsplit, hsn _ a0 hu0 ha0m hu0.ae_eq_mk, hsn _ a1 hu1 ha1m hu1.ae_eq_mk,
    hsn _ b hv0 hbm hv0.ae_eq_mk, ← hN0, ← hN1, ← hNV]
  refine (add_le_add hnear_le hfar_le).trans ?_
  have hcast : ((2 + 8 * (CA + 1) : ℝ≥0) : ℝ≥0∞) = 2 + ENNReal.ofReal (8 * C) := by
    rw [show 8 * C = ((8 * (CA + 1) : ℝ≥0) : ℝ) by rw [hCdef]; push_cast; ring,
      ENNReal.ofReal_coe_nnreal]
    push_cast
    ring
  rw [hcast]
  calc 2 * N1 * NV + ENNReal.ofReal (8 * C) * N0 * NV
      ≤ (2 * N1 * NV + ENNReal.ofReal (8 * C) * N0 * NV) +
          (2 * N0 * NV + ENNReal.ofReal (8 * C) * N1 * NV) := le_self_add
    _ = (2 + ENNReal.ofReal (8 * C)) * (N0 + N1) * NV := by ring

end Magnetic
