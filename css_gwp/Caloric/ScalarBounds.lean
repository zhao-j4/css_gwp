module

public import css_gwp.Caloric.ScalarBounds.Charge
import css_gwp.Caloric.Energy
import css_gwp.Caloric.GradientSmoothing
import css_gwp.Magnetic.MagneticInterpolation
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.Parabolic.Norms
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Uniform bounds for the scalar field

The Brezis–Gallouët-type bound between two heat-times, and `L^∞` bounds for `φ(s)` on `𝔈(S)`.

## Main statements

* `brezis_gallouet`, `scalar_Linfty`, `scalar_weighted_Linfty`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- Brezis–Gallouët-type bound between two heat-times:
`‖φ(s₁)‖_∞ ≤ ‖φ(s₂)‖_∞ + C log^{1/2}(s₂/s₁) ‖𝐃φ̄‖₂`. -/
theorem brezis_gallouet : ∃ C : ℝ≥0, ∀ (S : ℝ) (X : FEConfig) (A : HPlane → HPlane →L[ℝ] ℝ)
    (φ : HPlane → ℂ) (s₁ s₂ : ℝ), 0 < S → IsCaloricFlow S X A φ →
    eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) → 0 < s₁ → s₁ ≤ s₂ → s₂ < S →
    eLpNorm (fun x : Plane => φ (s₁, x)) ⊤ volume ≤
      eLpNorm (fun x : Plane => φ (s₂, x)) ⊤ volume +
        C * ENNReal.ofReal (Real.log (s₂ / s₁) ^ (1 / 2 : ℝ)) *
          ∑ j, eLpNorm (X.Dφ j) 2 volume := by
  obtain ⟨C, hC⟩ := covD_smoothing 0
  refine ⟨C, fun S X A φ s₁ s₂ hS h hF h1 h12 h2 => ?_⟩
  set D0 := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD0
  set g : ℝ → ℝ≥0∞ := parNorm A (-((⊤ : ℝ≥0∞)⁻¹).toReal) 2 ⊤ φ with hg
  have hgD : scaleNorm (Ioo 0 S) 2 g ≤ C * D0 := by
    have := hC S X A φ ⊤ hS h hF le_top
    exact le_add_self.trans this
  have hIcc : Icc s₁ s₂ ⊆ Ioo 0 S := fun r hr => ⟨h1.trans_le hr.1, hr.2.trans_lt h2⟩
  have hDD : ∀ j : Fin 2, ContDiffOn ℝ ∞ (covD A (ex j) (covD A (ex j) φ)) (slab S) := fun j =>
    contDiffOn_covD (isOpen_slab S) h.ym.smooth
      (contDiffOn_covD (isOpen_slab S) h.ym.smooth h.smooth (ex j)) (ex j)
  have hgm : AEMeasurable g (volume.restrict (Ioo 0 S)) :=
    aemeasurable_parNorm h.ym.smooth h.smooth _ _ _
  -- the Laplacian is bounded by `g(r) / r`
  have hpt : ∀ (x : Plane), ∀ r ∈ Ioo s₁ s₂,
      ‖covLap A ex φ (r, x)‖ₑ ≤ ENNReal.ofReal r⁻¹ * g r := by
    intro x r hr
    have hr' : r ∈ Ioo 0 S := hIcc (Ioo_subset_Icc_self hr)
    have hr0 : 0 < r := hr'.1
    have hj : ∀ j : Fin 2, ‖covD A (ex j) (covD A (ex j) φ) (r, x)‖ₑ ≤
        eLpNorm (fun y : Plane => iterCovD A ex (List.ofFn fun _ : Fin 2 => j) φ (r, y)) ⊤
          volume := by
      intro j
      have e : (fun y : Plane => iterCovD A ex (List.ofFn fun _ : Fin 2 => j) φ (r, y)) =
          fun y => covD A (ex j) (covD A (ex j) φ) (r, y) := by
        funext y; simp [iterCovD, List.ofFn_succ]
      rw [e]
      exact eNorm_le_eLpNorm_top_of_continuous
        (continuous_slice_of_continuousOn_slab (hDD j).continuousOn hr') x
    have hsum : ‖covLap A ex φ (r, x)‖ₑ ≤
        ∑ J : Fin 2 → Fin 2,
          eLpNorm (fun y : Plane => iterCovD A ex (List.ofFn J) φ (r, y)) ⊤ volume := by
      refine (eNorm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hj j).trans ?_)
      have hinj : Function.Injective (fun (j : Fin 2) (_ : Fin 2) => j) := fun a b hab =>
        congrFun hab 0
      rw [← Finset.sum_image (s := Finset.univ) (f := fun J : Fin 2 → Fin 2 =>
        eLpNorm (fun y : Plane => iterCovD A ex (List.ofFn J) φ (r, y)) ⊤ volume) hinj.injOn]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    refine hsum.trans_eq ?_
    rw [hg]
    unfold parNorm
    have e : r ^ (-((⊤ : ℝ≥0∞)⁻¹).toReal + ((2 : ℕ) : ℝ) / 2) = r := by simp
    rw [e, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hr0.ne',
      ENNReal.ofReal_one, one_mul]
  -- Cauchy–Schwarz in `dr / r`
  have hCS : ∫⁻ r in Ioo s₁ s₂, ENNReal.ofReal r⁻¹ * g r ≤
      C * ENNReal.ofReal (Real.log (s₂ / s₁) ^ (1 / 2 : ℝ)) * D0 := by
    have hsub : Ioo s₁ s₂ ⊆ Ioo 0 S := Ioo_subset_Icc_self.trans hIcc
    have hgm' : AEMeasurable g (volume.restrict (Ioo s₁ s₂)) := hgm.mono_set hsub
    have e1 : ∫⁻ r in Ioo s₁ s₂, ENNReal.ofReal r⁻¹ * g r =
        scaleNorm (Ioo s₁ s₂) 1 (fun r => 1 * g r) := by
      simp only [one_mul]
      rw [scaleNorm_one_eq hgm']
      exact lintegral_congr fun r => mul_comm _ _
    have hone : scaleNorm (Ioo s₁ s₂) 2 (fun _ => 1) =
        ENNReal.ofReal (Real.log (s₂ / s₁) ^ (1 / 2 : ℝ)) := by
      have hint : IntegrableOn (fun r : ℝ => r⁻¹) (Ioo s₁ s₂) :=
        ((ContinuousOn.inv₀ (s := Icc s₁ s₂) continuousOn_id
          fun r hr => (h1.trans_le hr.1).ne').integrableOn_Icc).mono_set
          Ioo_subset_Icc_self
      have hlog : ∫⁻ r in Ioo s₁ s₂, ENNReal.ofReal r⁻¹ = ENNReal.ofReal (Real.log (s₂ / s₁)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr =>
            inv_nonneg.2 (h1.trans hr.1).le),
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h12,
          integral_inv_of_pos h1 (h1.trans_le h12)]
      have h0 : 0 ≤ Real.log (s₂ / s₁) := Real.log_nonneg ((one_le_div h1).2 h12)
      rw [scaleNorm_two_eq aemeasurable_const]
      simp only [one_pow, one_mul]
      rw [hlog, ENNReal.ofReal_rpow_of_nonneg h0 (by norm_num)]
    rw [e1]
    refine (scaleNorm_one_mul_le aemeasurable_const hgm').trans ?_
    rw [hone]
    refine (mul_le_mul' le_rfl ((scaleNorm_mono_set hsub _ _).trans hgD)).trans_eq ?_
    ring
  -- integrate the equation in `s` at a fixed point
  have hx : ∀ x : Plane, ‖φ (s₁, x)‖ₑ ≤ eLpNorm (fun y : Plane => φ (s₂, y)) ⊤ volume +
      C * ENNReal.ofReal (Real.log (s₂ / s₁) ^ (1 / 2 : ℝ)) * D0 := by
    intro x
    have hderiv : ∀ r ∈ Icc s₁ s₂, HasDerivAt (fun t => φ (t, x)) (covLap A ex φ (r, x)) r := by
      intro r hr
      have hz : ((r, x) : HPlane) ∈ slab S := mem_slab.2 (hIcc hr)
      have hd : DifferentiableAt ℝ φ (r, x) :=
        (h.smooth.contDiffAt ((isOpen_slab S).mem_nhds hz)).differentiableAt (by simp)
      have he : fderiv ℝ φ (r, x) es = covLap A ex φ (r, x) := by
        have h3 := h.eq _ hz
        have h4 := h.caloric _ hz
        unfold parOp covD at h3
        rw [h4] at h3
        simpa [sub_eq_zero] using h3
      rw [← he]
      have hl : HasDerivAt (fun t : ℝ => ((t, x) : HPlane)) es r :=
        (hasDerivAt_id r).prodMk (hasDerivAt_const r x)
      exact hd.hasFDerivAt.comp_hasDerivAt r hl
    have hcont : ContinuousOn (fun r => covLap A ex φ (r, x)) (Icc s₁ s₂) := by
      refine continuousOn_finsetSum _ fun j _ => ?_
      exact (hDD j).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun r hr => mem_slab.2 (hIcc hr)
    have hftc : ∫ r in s₁..s₂, covLap A ex φ (r, x) = φ (s₂, x) - φ (s₁, x) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => φ (t, x))
        (fun r hr => hderiv r (by rwa [uIcc_of_le h12] at hr)) ?_
      exact (by rwa [uIcc_of_le h12] : ContinuousOn (fun r => covLap A ex φ (r, x))
        (uIcc s₁ s₂)).intervalIntegrable
    have e : φ (s₁, x) = φ (s₂, x) - ∫ r in Ioo s₁ s₂, covLap A ex φ (r, x) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h12, hftc]
      ring
    rw [e, sub_eq_add_neg]
    refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact eNorm_le_eLpNorm_top_of_continuous (g := fun y : Plane => φ (s₂, y))
        (continuous_slice_of_continuousOn_slab h.smooth.continuousOn
          (hIcc (right_mem_Icc.2 h12))) x
    · rw [eNorm_neg]
      exact (eNorm_integral_le_lintegral_eNorm _).trans
        ((setLIntegral_mono' measurableSet_Ioo fun r hr => hpt x r hr).trans hCS)
  have hm : AEStronglyMeasurable (fun x : Plane => φ (s₁, x)) volume :=
    (continuous_slice_of_continuousOn_slab h.smooth.continuousOn
      (hIcc (left_mem_Icc.2 h12))).aestronglyMeasurable
  rw [eLpNorm_exponent_top hm]
  exact essSup_le_of_ae_le _ (Eventually.of_forall hx)

/-- `‖φ(s)‖_{L^∞} ≲ S^{-1/2} (1 + log^{1/2}(S/s))`; the constant depends on `lam`. -/
theorem scalar_Linfty {lam : ℝ} (hlam : 0 < lam) : ∃ C : ℝ≥0, ∀ (ε S : ℝ) (X : FEConfig)
    (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ) (s : ℝ), ε ≤ 1 / 2 → 0 < S → MemE ε lam S X →
    IsCaloricFlow S X A φ → s ∈ Ioo 0 S →
    eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume ≤
      C * ENNReal.ofReal (S ^ (-(1 / 2) : ℝ) * (1 + Real.log (S / s) ^ (1 / 2 : ℝ))) := by
  obtain ⟨Cs, hCs⟩ := magnetic_sobolev_Linfty
  obtain ⟨Cq, hCq⟩ := charge_bound
  obtain ⟨C2, hC2⟩ := covD_two_le
  obtain ⟨Cb, hCb⟩ := brezis_gallouet
  set l : ℝ≥0 := (lam ^ (-(1 / 2) : ℝ)).toNNReal with hl
  set K : ℝ≥0 := (Cq * (2 * l + 2)) * (C2 * 4) with hK
  set M : ℝ≥0 := Cs * (1 + K ^ (1 / 3 : ℝ)) with hM
  refine ⟨M + 2 * Cb, fun ε S X A φ s hε hS hE h hs => ?_⟩
  obtain ⟨hS1, hF, hD, -, hw⟩ := MemE.bounds hε hlam hS hE
  set D0 := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD0
  set a : ℝ := S ^ (-(1 / 2) : ℝ) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hS _
  have ha1 : 1 ≤ a := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hS hS1.le (by norm_num)
  set α : ℝ≥0∞ := ENNReal.ofReal a with hα
  have hα1 : 1 ≤ α := by rwa [hα, ENNReal.one_le_ofReal]
  have hD0le : D0 ≤ 2 * α := by
    rw [hD0, Fin.sum_univ_two, two_mul]
    exact add_le_add (hD 0) (hD 1)
  set s₂ := max s (S / 2) with hs₂
  have hs₂S : s₂ < S := max_lt hs.2 (by linarith)
  have hs₂0 : 0 < s₂ := hs.1.trans_le (le_max_left _ _)
  have hs₂m : s₂ ∈ Ioo 0 S := ⟨hs₂0, hs₂S⟩
  -- the bound at the time `s₂`
  have htop : eLpNorm (fun x : Plane => φ (s₂, x)) ⊤ volume ≤ M * α := by
    set Φ : Plane → ℂ := fun x => φ (s₂, x) with hΦ
    set U : List (Fin 2) → Plane → ℂ := fun J x => iterCovD A ex J φ (s₂, x) with hU
    have hsA : ContDiff ℝ ∞ (sliceA A s₂) := contDiff_sliceA h.ym.smooth hs₂m
    have hVe : U = fun J => iterCovD (sliceA A s₂) e J Φ := by
      funext J x
      exact iterCovD_slice h.ym.smooth h.smooth hs₂m J x
    have hjet : IsCovJet (sliceA A s₂) 2 Φ U := by
      rw [hVe]
      exact isCovJet_of_contDiff hsA (contDiff_slice h.smooth hs₂m) 2
    have hAloc : MemLpLoc (sliceA A s₂) 2 := fun K hK => by
      have : IsFiniteMeasure (volume.restrict K) :=
        isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hsA.continuous.continuousOn
      exact MemLp.of_bound hsA.continuous.aestronglyMeasurable M
        (ae_restrict_of_forall_mem hK.measurableSet hM)
    have hj1 : jetNorm U 1 2 < ⊤ := by
      obtain ⟨C, hC⟩ := covD_slice_le 2 le_rfl
      refine ENNReal.sum_lt_top.2 fun J _ => ?_
      have e : U (List.ofFn J) = fun x => covD A (ex (J 0)) φ (s₂, x) := by
        funext x; simp [hU, iterCovD, List.ofFn_succ]
      rw [e]
      refine (hC S X A φ hS h hF s₂ hs₂m (J 0)).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_))
      exact hD0le.trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top)
    have hr2 : s₂ ^ (-(1 / 2) : ℝ) ≤ 2 * a := by
      have h1 : S / 2 ≤ s₂ := le_max_right _ _
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)).trans ?_
      rw [Real.div_rpow hS.le two_pos.le, ← ha, Real.rpow_neg two_pos.le, div_inv_eq_mul,
        mul_comm]
      gcongr
      exact Real.rpow_le_self_of_one_le one_le_two (by norm_num)
    have hj2 : jetNorm U 2 2 ≤ (C2 * 4 : ℝ≥0) * α ^ 2 := by
      refine (hC2 S X A φ hS h hF s₂ hs₂m).trans ?_
      have h1 : ENNReal.ofReal (s₂ ^ (-(1 / 2) : ℝ)) ≤ 2 * α := by
        refine (ENNReal.ofReal_le_ofReal hr2).trans_eq ?_
        rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]
      refine (mul_le_mul' h1 (mul_le_mul' le_rfl hD0le)).trans_eq ?_
      push_cast
      ring
    have hwm : AEStronglyMeasurable (fun x : Plane => 1 - ‖Φ x‖ ^ 2) volume := by
      have := (contDiff_slice h.smooth hs₂m).continuous
      exact (continuous_const.sub (this.norm.pow 2)).aestronglyMeasurable
    have hwle : eLpNorm (fun x : Plane => 1 - ‖Φ x‖ ^ 2) 2 volume ≤
        (Cq * (2 * l + 2) : ℝ≥0) * α := by
      refine le_trans (le_supNorm (g := fun s => eLpNorm (fun x : Plane => 1 - ‖φ (s, x)‖ ^ 2) 2
        volume) hs₂m) ((hCq ε lam S X A φ hε hlam hS hE h).trans ?_)
      have h1 : eLpNorm (fun x => 1 - ‖X.φ x‖ ^ 2) 2 volume ≤ (2 * l : ℝ≥0) * α := by
        refine hw.trans_eq ?_
        rw [hα, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul two_pos.le,
          ENNReal.ofReal_ofNat, ENNReal.coe_mul, ENNReal.coe_ofNat, hl]
        rfl
      refine (mul_le_mul' le_rfl (add_le_add h1 hD0le)).trans_eq ?_
      push_cast
      ring
    have hfin : ∀ (c : ℝ≥0) (n : ℕ), (c : ℝ≥0∞) * α ^ n < ⊤ := fun c n =>
      ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    have hwmem : MemLp (fun x : Plane => 1 - ‖Φ x‖ ^ 2) 2 volume :=
      (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
        (hwle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top))
    refine (hCs (sliceA A s₂) Φ U hAloc hjet hj1 (hj2.trans_lt (hfin _ 2)) hwmem).trans ?_
    have hprod : eLpNorm (fun x : Plane => 1 - ‖Φ x‖ ^ 2) 2 volume ^ (1 / 3 : ℝ) *
        jetNorm U 2 2 ^ (1 / 3 : ℝ) ≤ (K ^ (1 / 3 : ℝ) : ℝ≥0) * α := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 3)]
      refine (ENNReal.rpow_le_rpow (mul_le_mul' hwle hj2) (by norm_num)).trans_eq ?_
      have e : ((Cq * (2 * l + 2) : ℝ≥0) : ℝ≥0∞) * α * ((C2 * 4 : ℝ≥0) * α ^ 2) =
          (K : ℝ≥0∞) * α ^ 3 := by
        rw [hK]; push_cast; ring
      rw [e, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 3),
        ENNReal.coe_rpow_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 1 / 3),
        ← ENNReal.rpow_natCast_mul]
      norm_num
    refine (mul_le_mul' le_rfl (add_le_add hα1 hprod)).trans_eq ?_
    rw [hM]
    push_cast
    ring
  -- from `s₂` down to `s`
  have hbg := hCb S X A φ s s₂ hS h hF hs.1 (le_max_left _ _) hs₂S
  set L : ℝ := Real.log (S / s) ^ (1 / 2 : ℝ) with hL
  have hL0 : 0 ≤ L := Real.rpow_nonneg (Real.log_nonneg ((one_le_div hs.1).2 hs.2.le)) _
  have hlog : Real.log (s₂ / s) ^ (1 / 2 : ℝ) ≤ L := by
    refine Real.rpow_le_rpow (Real.log_nonneg ((one_le_div hs.1).2 (le_max_left _ _))) ?_
      (by norm_num)
    exact Real.log_le_log (div_pos hs₂0 hs.1) (div_le_div_of_nonneg_right hs₂S.le hs.1.le)
  refine hbg.trans ?_
  rw [← hD0, ENNReal.ofReal_mul ha0.le, ← hα, ENNReal.ofReal_add zero_le_one hL0,
    ENNReal.ofReal_one]
  calc eLpNorm (fun x : Plane => φ (s₂, x)) ⊤ volume +
        Cb * ENNReal.ofReal (Real.log (s₂ / s) ^ (1 / 2 : ℝ)) * D0
      ≤ M * α + Cb * ENNReal.ofReal L * (2 * α) := by
        gcongr
    _ = M * (α * 1) + (2 * Cb) * (α * ENNReal.ofReal L) := by ring
    _ ≤ (M + 2 * Cb : ℝ≥0) * (α * (1 + ENNReal.ofReal L)) := by
        push_cast
        rw [add_mul]
        exact add_le_add (mul_le_mul' le_rfl (mul_le_mul' le_rfl le_self_add))
          (mul_le_mul' le_rfl (mul_le_mul' le_rfl le_add_self))

/-- `t^γ (1 + log^{1/2}(1/t))` is bounded on `(0, 1]`. -/
private lemma rpow_mul_one_add_log_le {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) (ht1 : t ≤ 1) :
    t ^ γ * (1 + Real.log t⁻¹ ^ (1 / 2 : ℝ)) ≤ 2 + γ⁻¹ := by
  set L := Real.log t⁻¹ with hL
  have hL0 : 0 ≤ L := Real.log_nonneg ((one_le_inv₀ ht).2 ht1)
  have h1 : L ^ (1 / 2 : ℝ) ≤ 1 + L := by
    rcases le_total L 1 with h | h
    · exact (Real.rpow_le_one hL0 h (by norm_num)).trans (le_add_of_nonneg_right hL0)
    · exact (Real.rpow_le_self_of_one_le h (by norm_num)).trans (le_add_of_nonneg_left zero_le_one)
  have h2 : t ^ γ * L ≤ γ⁻¹ := by
    have h3 := Real.log_le_rpow_div (inv_nonneg.2 ht.le) hγ
    rw [← hL, Real.inv_rpow ht.le] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg ht.le γ)
    have h5 : t ^ γ * ((t ^ γ)⁻¹ / γ) = γ⁻¹ := by
      rw [div_eq_mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos ht _).ne', one_mul]
    rwa [h5] at h4
  have h6 : t ^ γ ≤ 1 := Real.rpow_le_one ht.le ht1 hγ.le
  have h7 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht.le γ)
  nlinarith only [h2, h6, h7]

/-- `‖s^γ φ‖_{L^∞} ≲ S^{γ - 1/2}` for `γ > 0`. -/
theorem scalar_weighted_Linfty {lam γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ) : ∃ C : ℝ≥0, ∀ (ε S : ℝ)
    (X : FEConfig) (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ), ε ≤ 1 / 2 → 0 < S →
    MemE ε lam S X → IsCaloricFlow S X A φ →
    supNorm (Ioo 0 S) (fun s => ENNReal.ofReal (s ^ γ) *
      eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume) ≤
      C * ENNReal.ofReal (S ^ (γ - 1 / 2)) := by
  obtain ⟨C, hC⟩ := scalar_Linfty hlam
  set B : ℝ≥0 := (2 + γ⁻¹).toNNReal with hB
  refine ⟨C * B, fun ε S X A φ hε hS hE h => iSup₂_le fun s hs => ?_⟩
  refine (mul_le_mul' le_rfl (hC ε S X A φ s hε hS hE h hs)).trans ?_
  have hreal : s ^ γ * (S ^ (-(1 / 2) : ℝ) * (1 + Real.log (S / s) ^ (1 / 2 : ℝ))) ≤
      (2 + γ⁻¹) * S ^ (γ - 1 / 2) := by
    set t := s / S with ht
    have ht0 : 0 < t := div_pos hs.1 hS
    have ht1 : t ≤ 1 := (div_le_one hS).2 hs.2.le
    have hst : s = S * t := by rw [ht, mul_div_cancel₀ _ hS.ne']
    have hinv : S / s = t⁻¹ := by rw [ht, inv_div]
    have key := rpow_mul_one_add_log_le hγ ht0 ht1
    rw [hinv, hst, Real.mul_rpow hS.le ht0.le, sub_eq_add_neg, Real.rpow_add hS]
    have h0 : 0 ≤ S ^ γ * S ^ (-(1 / 2) : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left key h0
    linear_combination this
  have h0 : 0 ≤ s ^ γ := Real.rpow_nonneg hs.1.le _
  calc ENNReal.ofReal (s ^ γ) *
        (C * ENNReal.ofReal (S ^ (-(1 / 2) : ℝ) * (1 + Real.log (S / s) ^ (1 / 2 : ℝ))))
      = C * ENNReal.ofReal (s ^ γ *
          (S ^ (-(1 / 2) : ℝ) * (1 + Real.log (S / s) ^ (1 / 2 : ℝ)))) := by
        rw [ENNReal.ofReal_mul h0]; ring
    _ ≤ C * ENNReal.ofReal ((2 + γ⁻¹) * S ^ (γ - 1 / 2)) := by
        gcongr
    _ = (C * B : ℝ≥0) * ENNReal.ofReal (S ^ (γ - 1 / 2)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.coe_mul, mul_assoc]
        rfl

end Magnetic
