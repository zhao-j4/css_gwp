module

public import css_gwp.Magnetic.Covariant.Iterated
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Time Lipschitz continuity in `L²_x`

If `w` is `C¹` on the slab `(0, T) × ℝ²` and `‖∂_t w(t)‖_{L²_x} ≤ M` for all `t`, then
`‖w(s) - w(t)‖_{L²_x} ≤ |s - t| M`. Neither `w(s)` nor `w(t)` needs to be square integrable.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

public section

namespace Magnetic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {w : HPlane → F}

/-- The Cauchy–Schwarz inequality `(∫ g)² ≤ |I| ∫ g²`. -/
private theorem sq_lintegral_le {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) :
    (∫⁻ x, g x ∂μ) ^ 2 ≤ μ univ * ∫⁻ x, g x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun _ => 1) (g := g) aemeasurable_const hg
  simp only [Pi.mul_apply, one_mul, ENNReal.rpow_two, one_pow, lintegral_one] at h
  refine (pow_le_pow_left' h 2).trans_eq ?_
  have h2 : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ 2 = a := fun a => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [mul_pow, h2, h2]

/-- If `w` is `C¹` on `(0, T) × ℝ²` and `‖∂_t w(t)‖_{L²} ≤ M` on `(0, T)`, then
`‖w(s) - w(t)‖_{L²} ≤ |s - t| M` for `s, t ∈ (0, T)`. -/
theorem eLpNorm_sub_le_of_deriv_le [CompleteSpace F] (hw : ContDiffOn ℝ 1 w (slab T))
    {M : ℝ≥0∞}
    (hb : ∀ τ ∈ Ioo 0 T, eLpNorm (fun x : Plane => fderiv ℝ w (τ, x) es) 2 volume ≤ M) {s t : ℝ}
    (hs : s ∈ Ioo 0 T) (ht : t ∈ Ioo 0 T) :
    eLpNorm (fun x : Plane => w (s, x) - w (t, x)) 2 volume ≤ ENNReal.ofReal |s - t| * M := by
  have hopen : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  set d : HPlane → F := fun z => fderiv ℝ w z es with hd
  have hdc : ContinuousOn d (slab T) :=
    (hw.continuousOn_fderiv_of_isOpen hopen le_rfl).clm_apply continuousOn_const
  have hsub : uIcc t s ⊆ Ioo 0 T := ordConnected_Ioo.uIcc_subset ht hs
  have hsub' : uIoc t s ⊆ Ioo 0 T := uIoc_subset_uIcc.trans hsub
  set μ : Measure ℝ := volume.restrict (uIoc t s) with hμ
  have hμu : μ univ = ENNReal.ofReal |s - t| := by
    rw [hμ, Measure.restrict_apply_univ, Real.volume_uIoc]
  have hcx : ∀ τ ∈ Ioo 0 T, Continuous fun x : Plane => d (τ, x) := fun τ hτ =>
    hdc.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨hτ, mem_univ x⟩
  have hct : ∀ x : Plane, ContinuousOn (fun τ : ℝ => d (τ, x)) (Ioo 0 T) := fun x =>
    hdc.comp (continuousOn_id.prodMk continuousOn_const) fun τ hτ => ⟨hτ, mem_univ x⟩
  have hwx : ∀ τ ∈ Ioo 0 T, Continuous fun x : Plane => w (τ, x) := fun τ hτ =>
    hw.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      fun x => ⟨hτ, mem_univ x⟩
  have hpt : ∀ x : Plane, ‖w (s, x) - w (t, x)‖ₑ ≤ ∫⁻ τ, ‖d (τ, x)‖ₑ ∂μ := by
    intro x
    have hftc : ∫ τ in t..s, d (τ, x) = w (s, x) - w (t, x) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun τ => w (τ, x))
        (fun τ hτ => ?_) (((hct x).mono hsub).intervalIntegrable)
      have hz : slab T ∈ 𝓝 ((τ, x) : HPlane) := hopen.mem_nhds ⟨hsub hτ, mem_univ x⟩
      have h1 : HasFDerivAt w (fderiv ℝ w (τ, x)) (τ, x) :=
        ((hw.contDiffAt hz).differentiableAt one_ne_zero).hasFDerivAt
      have h2 : HasDerivAt (fun τ : ℝ => ((τ, x) : HPlane)) es τ :=
        (hasDerivAt_id τ).prodMk (hasDerivAt_const τ x)
      exact h1.comp_hasDerivAt τ h2
    rw [← hftc, ← ofReal_norm, intervalIntegral.norm_intervalIntegral_eq, ofReal_norm]
    exact eNorm_integral_le_lintegral_eNorm _
  have hjoint : AEMeasurable (fun p : Plane × ℝ => ‖d (p.2, p.1)‖ₑ ^ 2)
      ((volume : Measure Plane).prod μ) := by
    have h1 : ContinuousOn (fun p : Plane × ℝ => d (p.2, p.1)) (univ ×ˢ uIoc t s) :=
      hdc.comp (continuous_snd.prodMk continuous_fst).continuousOn
        fun p hp => ⟨hsub' hp.2, mem_univ _⟩
    have h2 := h1.aestronglyMeasurable (μ := (volume : Measure Plane).prod volume)
      (MeasurableSet.univ.prod measurableSet_uIoc)
    rw [← Measure.prod_restrict, Measure.restrict_univ] at h2
    exact h2.eNorm.pow_const 2
  have hmain : ∫⁻ x : Plane, ‖w (s, x) - w (t, x)‖ₑ ^ 2 ≤
      (ENNReal.ofReal |s - t| * M) ^ 2 := by
    have h1 : ∀ x : Plane, ‖w (s, x) - w (t, x)‖ₑ ^ 2 ≤
        μ univ * ∫⁻ τ, ‖d (τ, x)‖ₑ ^ 2 ∂μ := by
      intro x
      refine (pow_le_pow_left' (hpt x) 2).trans (sq_lintegral_le ?_)
      exact (((hct x).mono hsub').aestronglyMeasurable measurableSet_uIoc).eNorm
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_const_mul' _ _ (by rw [hμu]; exact ENNReal.ofReal_ne_top),
      lintegral_lintegral_swap hjoint, mul_pow, sq (ENNReal.ofReal |s - t|), mul_assoc, ← hμu]
    refine mul_le_mul_right ?_ _
    have h2 : ∫⁻ τ, (∫⁻ x : Plane, ‖d (τ, x)‖ₑ ^ 2) ∂μ ≤ ∫⁻ _, M ^ 2 ∂μ := by
      refine setLIntegral_mono' measurableSet_uIoc fun τ hτ => ?_
      have h3 := hb τ (hsub' hτ)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (hcx τ (hsub' hτ)).aestronglyMeasurable] at h3
      have h4 := pow_le_pow_left' h3 2
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at h4
      norm_num at h4
      exact h4
    rw [lintegral_const, mul_comm] at h2
    exact h2
  have hΔ : AEStronglyMeasurable (fun x : Plane => w (s, x) - w (t, x)) volume :=
    ((hwx s hs).sub (hwx t ht)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hΔ]
  refine (ENNReal.rpow_le_rpow (z := 1 / (2 : ℝ≥0∞).toReal) (by simpa using hmain)
    (by positivity)).trans_eq ?_
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The same for all `s, t ∈ [0, T]`, if `w` is continuous on `[0, T] × ℝ²`. -/
theorem eLpNorm_sub_le_of_deriv_le_Icc [CompleteSpace F] (hT : 0 < T)
    (hc : ContinuousOn w (Icc 0 T ×ˢ univ)) (hw : ContDiffOn ℝ 1 w (slab T)) {M : ℝ≥0∞}
    (hM : M ≠ ⊤)
    (hb : ∀ τ ∈ Ioo 0 T, eLpNorm (fun x : Plane => fderiv ℝ w (τ, x) es) 2 volume ≤ M) {s t : ℝ}
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    eLpNorm (fun x : Plane => w (s, x) - w (t, x)) 2 volume ≤ ENNReal.ofReal |s - t| * M := by
  have hseq : ∀ r ∈ Icc 0 T, ∃ u : ℕ → ℝ, (∀ n, u n ∈ Ioo 0 T) ∧ Tendsto u atTop (𝓝 r) := by
    intro r hr
    rw [← closure_Ioo hT.ne] at hr
    exact mem_closure_iff_seq_limit.1 hr
  obtain ⟨a, ha, hat⟩ := hseq s hs
  obtain ⟨b, hb', hbt⟩ := hseq t ht
  have hcx : ∀ r ∈ Icc 0 T, Continuous fun x : Plane => w (r, x) := fun r hr =>
    hc.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨hr, mem_univ x⟩
  have hlim : ∀ (u : ℕ → ℝ) (r : ℝ), (∀ n, u n ∈ Ioo 0 T) → r ∈ Icc 0 T →
      Tendsto u atTop (𝓝 r) → ∀ x : Plane, Tendsto (fun n => w (u n, x)) atTop (𝓝 (w (r, x))) := by
    intro u r hu hr hur x
    have h1 : ContinuousOn (fun τ : ℝ => w (τ, x)) (Icc 0 T) :=
      hc.comp (continuousOn_id.prodMk continuousOn_const) fun τ hτ => ⟨hτ, mem_univ x⟩
    exact (h1 r hr).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hur, Eventually.of_forall fun n => Ioo_subset_Icc_self (hu n)⟩)
  have h1 := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2) (μ := volume)
    (f := fun n (x : Plane) => w (a n, x) - w (b n, x))
    (fun n => ((hcx _ (Ioo_subset_Icc_self (ha n))).sub
      (hcx _ (Ioo_subset_Icc_self (hb' n)))).aestronglyMeasurable)
    (fun x : Plane => w (s, x) - w (t, x)) ((hcx s hs).sub (hcx t ht)).aestronglyMeasurable
    (Eventually.of_forall fun x => (hlim a s ha hs hat x).sub (hlim b t hb' ht hbt x))
  have h2 : Tendsto (fun n => ENNReal.ofReal |a n - b n| * M) atTop
      (𝓝 (ENNReal.ofReal |s - t| * M)) :=
    ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (hat.sub hbt).abs) (Or.inr hM)
  rw [← h2.liminf_eq]
  exact h1.trans (liminf_le_liminf (Eventually.of_forall fun n =>
    eLpNorm_sub_le_of_deriv_le hw hb (ha n) (hb' n)))

end Magnetic
