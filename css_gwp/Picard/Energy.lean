module

public import css_gwp.Picard.Path.Basic
public import css_gwp.Picard.Energy.Basic
import css_gwp.Picard.Path.Slices
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Energy estimates for the Schrödinger and heat equations (Appendix C)

`schrodinger_energy` is the `L²` estimate for the magnetic Schrödinger equation, and `heat_energy`
collects the three estimates for `(∂_t - Δ) w = g` in `C^∞([0, T]; H^∞)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-! ### The norms of the time slices -/

private theorem spConn_ex (a : Pot) (z : HPlane) (j : Fin 2) : spConn a z (ex j) = a j z := by
  simp only [spConn, ex, e, Fin.sum_univ_two, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', PiLp.proj_apply,
    smul_eq_mul, PiLp.single_apply]
  fin_cases j <;> simp

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The `L²` norm of the slices of a path is continuous on `[0, T]`. -/
theorem HinfPath.continuousOn_l2N {T : ℝ} (hT : 0 < T) {f : HPlane → F} (hf : HinfPath T f) :
    ContinuousOn (fun t => l2N fun x => f (t, x)) (Icc 0 T) := by
  obtain ⟨M, hM⟩ := hf.lipschitz hT 0
  have hmem : ∀ t ∈ Icc 0 T, MemLp (fun x => f (t, x)) 2 volume := fun t ht =>
    (hf.slice hT t ht).2 []
  have key : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      (l2N fun x => f (t, x)) ≤ (l2N fun x => f (s, x)) + M * |t - s| := by
    intro s hs t ht
    have h0 : eLpNorm (fun x => f (t, x) - f (s, x)) 2 volume ≤ M * ENNReal.ofReal |t - s| := by
      refine le_trans (le_of_eq ?_) (hM s hs t ht)
      simp [hNorm, gradNorm]
    have h1 : eLpNorm (fun x => f (t, x)) 2 volume ≤
        eLpNorm (fun x => f (s, x)) 2 volume + M * ENNReal.ofReal |t - s| := by
      have h := eLpNorm_add_le (p := 2) (μ := volume) (f := fun x => f (s, x))
        (g := (fun x => f (t, x)) - fun x => f (s, x)) one_le_two
      rw [add_sub_cancel] at h
      exact h.trans (add_le_add le_rfl h0)
    rw [← ofReal_l2N (hmem t ht), ← ofReal_l2N (hmem s hs), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul M.coe_nonneg, ← ENNReal.ofReal_add (l2N_nonneg _)
        (mul_nonneg M.coe_nonneg (abs_nonneg _))] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (l2N_nonneg _)
      (mul_nonneg M.coe_nonneg (abs_nonneg _)))).1 h1
  refine (LipschitzOnWith.of_le_add_mul M fun t ht s hs => ?_).continuousOn
  rw [Real.dist_eq]
  exact key s hs t ht

theorem lintegral_ofReal_Ioo {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 t)) (h0 : ∀ r ∈ Icc 0 t, 0 ≤ f r) :
    ∫⁻ r in Ioo 0 t, ENNReal.ofReal (f r) = ENNReal.ofReal (∫ r in (0 : ℝ)..t, f r) := by
  rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => h0 r (Ioo_subset_Icc_self hr))]

/-! ### The Schrödinger equation -/

/-- **Energy estimate for the magnetic Schrödinger equation** (Appendix C): if
`(i∂_t + ∂^ℓ a_ℓ + 𝐃^j 𝐃_j + V) f = R`, then `‖f(t)‖ ≤ ‖f(s)‖ + ∫_s^t ‖R‖` in `L²`. -/
theorem schrodinger_energy {T : ℝ} (hT : 0 < T) {a : Pot} (ha : ∀ k, CbPath T (a k))
    {V : HPlane → ℝ} {f R : HPlane → ℂ} (hf : HinfPath T f) (hV : CbPath T V)
    (h : ∀ z ∈ slab T, schrOp a V f z = R z) :
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc s T, eLpNorm (fun x : Plane => f (t, x)) 2 volume ≤
      eLpNorm (fun x : Plane => f (s, x)) 2 volume +
        ∫⁻ r in Ioo s t, eLpNorm (fun x : Plane => R (r, x)) 2 volume := by
  intro s hs t ht
  have hop : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hsub : slab T ⊆ Icc 0 T ×ˢ (univ : Set Plane) := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hfs : ContDiffOn ℝ ∞ f (slab T) := hf.1.mono hsub
  have has : ∀ k, ContDiffOn ℝ ∞ (a k) (slab T) := fun k => (ha k).1.mono hsub
  choose Ma hMa using fun j => (ha j).2 []
  choose Ma' hMa' using fun j => (ha j).2 [some j]
  obtain ⟨MV, hMV⟩ := hV.2 []
  have hmem : ∀ r ∈ Icc 0 T, MemLp (fun x => f (r, x)) 2 volume := fun r hr =>
    (hf.slice hT r hr).2 []
  set N : ℝ → ℝ := fun r => l2N fun x => f (r, x) with hN
  set D : ℝ → ℝ := fun r => 2 * ∫ x : Plane, (conj (f (r, x)) * fderiv ℝ f (r, x) es).re
  set H : ℝ → ℝ≥0∞ := fun r => eLpNorm (fun x : Plane => R (r, x)) 2 volume with hH
  have hD : ∀ r ∈ Ioo 0 T, HasDerivAt (fun r => N r ^ 2) (D r) r := by
    intro r hr
    refine (hf.hasDerivAt_sq hT r hr).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hr] with q hq
    exact (integral_norm_sq_eq_l2N (hmem q (Ioo_subset_Icc_self hq))).symm
  have hslice : ∀ r ∈ Ioo 0 T, MemLp (fun x : Plane => R (r, x)) 2 volume ∧
      ∫ x : Plane, (conj (f (r, x)) * fderiv ℝ f (r, x) es).re ≤
        N r * l2N fun x => R (r, x) := by
    intro r hr
    have hz : ∀ x : Plane, ((r, x) : HPlane) ∈ slab T := fun x => ⟨hr, mem_univ x⟩
    have hdf : ∀ {G : HPlane → ℂ}, ContDiffOn ℝ ∞ G (slab T) → ∀ x : Plane,
        DifferentiableAt ℝ G (r, x) := fun hG x =>
      (hG.contDiffAt (hop.mem_nhds (hz x))).differentiableAt (by simp)
    have hrI := Ioo_subset_Icc_self hr
    have hF := hf.slice hT r hrI
    have hA : ∀ j, ContDiff ℝ ∞ fun x => a j (r, x) := fun j => contDiff_slice (has j) hr
    have hA' : ∀ j x, fderiv ℝ (fun y => a j (r, y)) x (e j) = fderiv ℝ (a j) (r, x) (ex j) :=
      fun j x => fderiv_slice
        (((has j).contDiffAt (hop.mem_nhds (hz x))).differentiableAt (by simp)) (e j)
    have hW : MemLp (fun x => fderiv ℝ f (r, x) es) 2 volume := by
      refine (((hf.tderiv hT).slice hT r hrI).2 []).ae_eq (Eventually.of_forall fun x => ?_)
      exact tderiv_eq hf.1 _ (hz x)
    refine schrodinger_slice_le (A := fun j x => a j (r, x)) (V := fun x => V (r, x))
      (F := fun x => f (r, x)) (W := fun x => fderiv ℝ f (r, x) es) (R := fun x => R (r, x))
      hA hF.1 (contDiff_slice (hV.1.mono hsub) hr).continuous
      (MA := max (Ma 0) (Ma 1)) (MA' := max (Ma' 0) (Ma' 1)) (MV := MV) ?_ ?_ ?_ (hF.2 [])
      (fun j => hF.2 [j]) (fun j => hF.2 [j, j]) hW ?_
    · intro j x
      have := hMa j _ (hz x)
      rw [iterD_nil, Real.norm_eq_abs] at this
      refine this.trans ?_
      fin_cases j
      · exact le_max_left _ _
      · exact le_max_right _ _
    · intro j x
      have := hMa' j _ (hz x)
      rw [iterD_cons, iterD_nil, Real.norm_eq_abs] at this
      rw [hA']
      refine this.trans ?_
      fin_cases j
      · exact le_max_left _ _
      · exact le_max_right _ _
    · intro x
      have := hMV _ (hz x)
      rwa [iterD_nil, Real.norm_eq_abs] at this
    · intro x
      rw [← h _ (hz x)]
      have hcov : ∀ j, covD (spConn a) (ex j) (covD (spConn a) (ex j) f) (r, x) =
          fderiv ℝ (fun y => fderiv ℝ (fun y => f (r, y)) y (e j) -
            Complex.I * (a j (r, y) : ℂ) * f (r, y)) x (e j) -
            Complex.I * (a j (r, x) : ℂ) * (fderiv ℝ (fun y => f (r, y)) x (e j) -
              Complex.I * (a j (r, x) : ℂ) * f (r, x)) := by
        intro j
        have h1 : ∀ y : Plane, covD (spConn a) (ex j) f (r, y) =
            fderiv ℝ (fun y => f (r, y)) y (e j) - Complex.I * (a j (r, y) : ℂ) * f (r, y) := by
          intro y
          rw [fderiv_slice (hdf hfs y), covD, spConn_ex]
          rfl
        have h2 : ContDiffOn ℝ ∞ (covD (spConn a) (ex j) f) (slab T) := by
          have hsp : ContDiffOn ℝ ∞ (spConn a) (slab T) := by
            unfold spConn
            exact ContDiffOn.sum fun k _ => (has k).smul contDiffOn_const
          exact contDiffOn_iterCovD hop hsp hfs ex [j]
        rw [covD, spConn_ex, h1, ← funext h1, fderiv_slice (hdf h2 x)]
        rfl
      have hdiv : sdiv a (r, x) = ∑ j, fderiv ℝ (fun y => a j (r, y)) x (e j) := rfl
      rw [schrOp, covLap, hdiv]
      simp only [hcov]
  have hHt : ∀ r ∈ Ioo 0 T, H r ≠ ⊤ := fun r hr => (hslice r hr).1.eLpNorm_ne_top
  have hHm : AEMeasurable H (volume.restrict (Ioo 0 T)) := by
    have hsp : ContDiffOn ℝ ∞ (spConn a) (slab T) := by
      unfold spConn
      exact ContDiffOn.sum fun k _ => (has k).smul contDiffOn_const
    have hRc : ContinuousOn R (slab T) := by
      have h1 : ContinuousOn (fun z => fderiv ℝ f z es) (slab T) :=
        (hfs.continuousOn_fderiv_of_isOpen hop (by simp)).clm_apply continuousOn_const
      have h2 : ContinuousOn (covLap (spConn a) ex f) (slab T) := by
        unfold covLap
        exact continuousOn_finsetSum _ fun j _ =>
          (contDiffOn_iterCovD hop hsp hfs ex [j, j]).continuousOn
      have h3 : ContinuousOn (sdiv a) (slab T) := by
        have : ContinuousOn (fun z => ∑ j, fderiv ℝ (a j) z (ex j)) (slab T) :=
          continuousOn_finsetSum _ fun j _ =>
            ((has j).continuousOn_fderiv_of_isOpen hop (by simp)).clm_apply continuousOn_const
        exact this.congr fun z hz => Finset.sum_congr rfl fun j _ =>
          sderiv_eq (ha j).1 j z hz
      have h4 : ContinuousOn (schrOp a V f) (slab T) := by
        unfold schrOp
        exact ((continuousOn_const.mul h1).add h2).add ((Complex.continuous_ofReal.comp_continuousOn
          (h3.add (hV.1.mono hsub).continuousOn)).mul hfs.continuousOn)
      exact h4.congr fun z hz => (h z hz).symm
    have hprod : (volume.restrict (Ioo 0 T)).prod (volume : Measure Plane) =
        (volume : Measure HPlane).restrict (slab T) := by
      rw [show (volume : Measure HPlane) = volume.prod volume from rfl, slab,
        ← Measure.prod_restrict, Measure.restrict_univ]
    have hm : AEMeasurable (fun z : HPlane => ‖R z‖ₑ ^ (2 : ℝ))
        ((volume.restrict (Ioo 0 T)).prod (volume : Measure Plane)) := by
      rw [hprod]
      exact (hRc.aemeasurable hop.measurableSet).eNorm.pow_const _
    refine (hm.lintegral_prod_right'.pow_const (1 / (2 : ℝ))).congr ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => ?_
    simp only [hH]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hslice r hr).1.aestronglyMeasurable, ENNReal.toReal_ofNat]
  have hmain := energy_sqrt_le (HinfPath.continuousOn_l2N hT hf)
    (fun r _ => l2N_nonneg _) hD hHm hHt
    (fun r hr => by
      have := (hslice r hr).2
      change 2 * _ ≤ 2 * N r * l2N fun x => R (r, x)
      linarith) hs ht
  have htI : t ∈ Icc 0 T := ⟨hs.1.trans ht.1, ht.2⟩
  rwa [ofReal_l2N (hmem t htI), ofReal_l2N (hmem s hs)] at hmain

/-! ### The heat equation -/

/-- The derivative of `‖v(t)‖²_{L²}` for a real path. -/
theorem hasDerivAt_l2N_sq {T : ℝ} (hT : 0 < T) {v : HPlane → ℝ} (hv : HinfPath T v) :
    ∀ r ∈ Ioo 0 T, HasDerivAt (fun s => (l2N fun x => v (s, x)) ^ 2)
      (2 * ∫ x : Plane, v (r, x) * fderiv ℝ v (r, x) es) r := by
  intro r hr
  have hc := hv.clm Complex.ofRealCLM
  have h := hc.hasDerivAt_sq hT r hr
  have heq : ∀ x : Plane,
      (conj (Complex.ofRealCLM (v (r, x))) *
        fderiv ℝ (fun z => Complex.ofRealCLM (v z)) (r, x) es).re =
      v (r, x) * fderiv ℝ v (r, x) es := by
    intro x
    have hd : DifferentiableAt ℝ v (r, x) :=
      (hv.1.contDiffAt (prod_mem_nhds (Icc_mem_nhds hr.1 hr.2) univ_mem)).differentiableAt
        (by simp)
    have h' : HasFDerivAt (fun z => Complex.ofRealCLM (v z))
        (Complex.ofRealCLM.comp (fderiv ℝ v (r, x))) (r, x) :=
      Complex.ofRealCLM.hasFDerivAt.comp _ hd.hasFDerivAt
    rw [h'.fderiv]
    simp
  simp only [heq] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hr] with q hq
  have hm : MemLp (fun x => v (q, x)) 2 volume := (hv.slice hT q (Ioo_subset_Icc_self hq)).2 []
  change (l2N fun x => v (q, x)) ^ 2 = _
  rw [← integral_norm_sq_eq_l2N hm]
  simp [Complex.norm_real]

/-- **Energy estimates for the heat equation** `(∂_t - Δ) w = g` (Appendix C). -/
theorem heat_energy {T : ℝ} (hT : 0 < T) {w g : HPlane → ℝ} (hw : HinfPath T w) (hg : HinfPath T g)
    (h : ∀ z ∈ slab T, fderiv ℝ w z es - lap ex w z = g z) : ∀ t ∈ Icc 0 T,
    eLpNorm (fun x : Plane => w (t, x)) 2 volume ≤ eLpNorm (fun x : Plane => w (0, x)) 2 volume +
        ∫⁻ r in Ioo 0 t, eLpNorm (fun x : Plane => g (r, x)) 2 volume ∧
    ∫⁻ r in Ioo 0 t, (∑ j, eLpNorm (fun x : Plane => fderiv ℝ w (r, x) (ex j)) 2 volume) ^ 2 ≤
      4 * (eLpNorm (fun x : Plane => w (0, x)) 2 volume +
        ∫⁻ r in Ioo 0 t, eLpNorm (fun x : Plane => g (r, x)) 2 volume) ^ 2 ∧
    ∀ j, eLpNorm (fun x : Plane => fderiv ℝ (fun y => w (t, y)) x (e j)) 2 volume ^ 2 +
        ∫⁻ r in Ioo 0 t, ∑ l, eLpNorm (fun x : Plane =>
          fderiv ℝ (fun y => fderiv ℝ w y (ex j)) (r, x) (ex l)) 2 volume ^ 2 ≤
      eLpNorm (fun x : Plane => fderiv ℝ (fun y => w (0, y)) x (e j)) 2 volume ^ 2 +
        ∫⁻ r in Ioo 0 t, eLpNorm (fun x : Plane => g (r, x)) 2 volume ^ 2 := by
  intro t ht
  have hop : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hsub : slab T ⊆ Icc 0 T ×ˢ (univ : Set Plane) := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hws : ContDiffOn ℝ ∞ w (slab T) := hw.1.mono hsub
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have htT : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have htT' : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
  have hwj : ∀ j, HinfPath T (sderiv j w) := fun j => hw.sderiv hT j
  have hwlj : ∀ l j, HinfPath T (sderiv l (sderiv j w)) := fun l j => (hwj j).sderiv hT l
  have hmem : ∀ {v : HPlane → ℝ}, HinfPath T v → ∀ r ∈ Icc 0 T,
      MemLp (fun x => v (r, x)) 2 volume := fun hv r hr => (hv.slice hT r hr).2 []
  set N : ℝ → ℝ := fun r => l2N fun x => w (r, x) with hN
  set Ng : ℝ → ℝ := fun r => l2N fun x => g (r, x) with hNg
  set Nj : Fin 2 → ℝ → ℝ := fun j r => l2N fun x => sderiv j w (r, x) with hNj
  set Nlj : Fin 2 → Fin 2 → ℝ → ℝ := fun l j r => l2N fun x => sderiv l (sderiv j w) (r, x)
    with hNlj
  have cN : ContinuousOn N (Icc 0 T) := HinfPath.continuousOn_l2N hT hw
  have cg : ContinuousOn Ng (Icc 0 T) := HinfPath.continuousOn_l2N hT hg
  have cj : ∀ j, ContinuousOn (Nj j) (Icc 0 T) := fun j => HinfPath.continuousOn_l2N hT (hwj j)
  have clj : ∀ l j, ContinuousOn (Nlj l j) (Icc 0 T) := fun l j =>
    HinfPath.continuousOn_l2N hT (hwlj l j)
  have Ng0 : ∀ r, 0 ≤ Ng r := fun r => l2N_nonneg _
  have N0 : ∀ r, 0 ≤ N r := fun r => l2N_nonneg _
  have eg : ∀ r ∈ Icc 0 T, eLpNorm (fun x : Plane => g (r, x)) 2 volume =
      ENNReal.ofReal (Ng r) := fun r hr => (ofReal_l2N (hmem hg r hr)).symm
  -- the equation on a slice
  have hslice : ∀ r ∈ Ioo 0 T,
      (∀ x : Plane, fderiv ℝ w (r, x) es =
        (∑ l, fderiv ℝ (fun y => fderiv ℝ (fun y => w (r, y)) y (e l)) x (e l)) + g (r, x)) := by
    intro r hr x
    have hz : ((r, x) : HPlane) ∈ slab T := ⟨hr, mem_univ x⟩
    have hlap : lap ex w (r, x) =
        ∑ l, fderiv ℝ (fun y => fderiv ℝ (fun y => w (r, y)) y (e l)) x (e l) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      have h1 : ∀ y : Plane, fderiv ℝ w (r, y) (ex l) = fderiv ℝ (fun y => w (r, y)) y (e l) :=
        fun y => (fderiv_slice ((hws.contDiffAt (hop.mem_nhds
          (show ((r, y) : HPlane) ∈ slab T from ⟨hr, mem_univ y⟩))).differentiableAt
            (by simp)) (e l)).symm
      have hd : DifferentiableAt ℝ (fun y => fderiv ℝ w y (ex l)) (r, x) :=
        (((hws.contDiffAt (hop.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).clm_apply
          contDiffAt_const).differentiableAt (by simp)
      rw [← funext h1, fderiv_slice hd]
      rfl
    have := h _ hz
    rw [hlap] at this
    linarith
  have hD : ∀ r ∈ Ioo 0 T, 2 * ∫ x : Plane, w (r, x) * fderiv ℝ w (r, x) es =
      -2 * (∑ l, Nj l r ^ 2) + 2 * ∫ x : Plane, w (r, x) * g (r, x) := by
    intro r hr
    have hrI := Ioo_subset_Icc_self hr
    have hW := hw.slice hT r hrI
    have i2 : Integrable fun x => w (r, x) * g (r, x) := (hmem hw r hrI).integrable_mul
      (hmem hg r hrI)
    have i1 : Integrable fun x => w (r, x) *
        ∑ l, fderiv ℝ (fun y => fderiv ℝ (fun y => w (r, y)) y (e l)) x (e l) :=
      (hmem hw r hrI).integrable_mul (memLp_finsetSum _ fun l _ => hW.2 [l, l])
    simp only [hslice r hr, mul_add]
    rw [integral_add i1 i2, integral_mul_lap hW.1 (hW.2 []) (fun l => hW.2 [l])
      (fun l => hW.2 [l, l])]
    change 2 * (-(∑ l, Nj l r ^ 2) + _) = _
    ring
  have hwg : ∀ r ∈ Icc 0 T, ∫ x : Plane, w (r, x) * g (r, x) ≤ N r * Ng r := by
    intro r hr
    refine le_trans ?_ (integral_norm_mul_le_l2N (hmem hw r hr) (hmem hg r hr))
    refine integral_mono ((hmem hw r hr).integrable_mul (hmem hg r hr))
      ((hmem hw r hr).norm.integrable_mul (hmem hg r hr).norm) fun x => ?_
    change w (r, x) * g (r, x) ≤ ‖w (r, x)‖ * ‖g (r, x)‖
    rw [← norm_mul]
    exact le_abs_self _
  -- the first estimate
  have est1 : ∀ r ∈ Icc 0 T, ENNReal.ofReal (N r) ≤ ENNReal.ofReal (N 0) +
      ∫⁻ q in Ioo 0 r, eLpNorm (fun x : Plane => g (q, x)) 2 volume := by
    intro r hr
    refine energy_sqrt_le cN (fun q _ => N0 q) (hasDerivAt_l2N_sq hT hw) ?_ ?_ ?_ h0T hr
    · refine ((cg.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo).ennreal_ofReal.congr ?_
      exact ae_restrict_of_forall_mem measurableSet_Ioo fun q hq =>
        (eg q (Ioo_subset_Icc_self hq)).symm
    · exact fun q hq => (hmem hg q (Ioo_subset_Icc_self hq)).eLpNorm_ne_top
    · intro q hq
      have h1 := hwg q (Ioo_subset_Icc_self hq)
      have h2 : 0 ≤ ∑ l, Nj l q ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
      rw [hD q hq]
      change _ ≤ 2 * N q * Ng q
      linarith
  have hgint : ∀ r ∈ Icc 0 T, ∫⁻ q in Ioo 0 r, eLpNorm (fun x : Plane => g (q, x)) 2 volume =
      ENNReal.ofReal (∫ q in (0 : ℝ)..r, Ng q) := by
    intro r hr
    rw [← lintegral_ofReal_Ioo hr.1 (cg.mono (Icc_subset_Icc_right hr.2)) fun q _ => Ng0 q]
    exact setLIntegral_congr_fun measurableSet_Ioo fun q hq =>
      eg q ⟨hq.1.le, hq.2.le.trans hr.2⟩
  have hew : ∀ r ∈ Icc 0 T, eLpNorm (fun x : Plane => w (r, x)) 2 volume =
      ENNReal.ofReal (N r) := fun r hr => (ofReal_l2N (hmem hw r hr)).symm
  refine ⟨?_, ?_, fun j => ?_⟩
  · rw [hew t ht, hew 0 h0T]
    exact est1 t ht
  · set G := ∫ q in (0 : ℝ)..t, Ng q with hG
    have G0 : 0 ≤ G := intervalIntegral.integral_nonneg ht.1 fun q _ => Ng0 q
    set M := N 0 + G with hM
    have M0 : 0 ≤ M := add_nonneg (N0 0) G0
    have hNM : ∀ r ∈ Icc 0 t, N r ≤ M := by
      intro r hr
      have hr' := htT hr
      have h1 := est1 r hr'
      have hGr : 0 ≤ ∫ q in (0 : ℝ)..r, Ng q :=
        intervalIntegral.integral_nonneg hr.1 fun q _ => Ng0 q
      rw [hgint r hr', ← ENNReal.ofReal_add (N0 0) hGr,
        ENNReal.ofReal_le_ofReal_iff (add_nonneg (N0 0) hGr)] at h1
      refine h1.trans (add_le_add le_rfl ?_)
      exact intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
        (Eventually.of_forall Ng0) ((cg.mono htT).intervalIntegrable_of_Icc ht.1)
    have cP : ContinuousOn (fun r => 2 * ∑ l, Nj l r ^ 2) (Icc 0 t) :=
      continuousOn_const.mul (continuousOn_finsetSum _ fun l _ => ((cj l).mono htT).pow 2)
    have hen := energy_dissipation_le ht.1 (y := fun r => N r ^ 2)
      (P := fun r => 2 * ∑ l, Nj l r ^ 2) (Q := fun r => 2 * M * Ng r)
      (D := fun r => 2 * ∫ x : Plane, w (r, x) * fderiv ℝ w (r, x) es)
      ((cN.mono htT).pow 2) cP (continuousOn_const.mul (cg.mono htT))
      (fun r hr => hasDerivAt_l2N_sq hT hw r (htT' hr)) (fun r hr => by
        have hrI := Ioo_subset_Icc_self (htT' hr)
        have h1 := hwg r hrI
        have h2 := mul_le_mul_of_nonneg_right (hNM r (Ioo_subset_Icc_self hr)) (Ng0 r)
        rw [hD r (htT' hr)]
        linarith)
    rw [intervalIntegral.integral_const_mul (2 * M), ← hG] at hen
    have cS : ContinuousOn (fun r => (∑ l, Nj l r) ^ 2) (Icc 0 t) :=
      (continuousOn_finsetSum _ fun l _ => (cj l).mono htT).pow 2
    have hS : ∫ r in (0 : ℝ)..t, (∑ l, Nj l r) ^ 2 ≤
        ∫ r in (0 : ℝ)..t, 2 * ∑ l, Nj l r ^ 2 := by
      refine intervalIntegral.integral_mono_on ht.1 (cS.intervalIntegrable_of_Icc ht.1)
        (cP.intervalIntegrable_of_Icc ht.1) fun r _ => ?_
      simp only [Fin.sum_univ_two]
      nlinarith only [sq_nonneg (Nj 0 r - Nj 1 r)]
    have hfinal : ∫ r in (0 : ℝ)..t, (∑ l, Nj l r) ^ 2 ≤ 4 * M ^ 2 := by
      have h1 := sq_nonneg (N t)
      have h2 : N 0 ^ 2 + 2 * M * G ≤ 4 * M ^ 2 := by
        rw [hM]
        nlinarith only [mul_nonneg (N0 0) G0, sq_nonneg G, sq_nonneg (N 0)]
      linarith
    have hint : ∫⁻ r in Ioo 0 t,
        (∑ j, eLpNorm (fun x : Plane => fderiv ℝ w (r, x) (ex j)) 2 volume) ^ 2 =
        ∫⁻ r in Ioo 0 t, ENNReal.ofReal ((∑ l, Nj l r) ^ 2) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      have hrT := htT' hr
      have h1 : ∀ j, eLpNorm (fun x : Plane => fderiv ℝ w (r, x) (ex j)) 2 volume =
          ENNReal.ofReal (Nj j r) := by
        intro j
        have : (fun x : Plane => fderiv ℝ w (r, x) (ex j)) = fun x => sderiv j w (r, x) :=
          funext fun x => (sderiv_eq hw.1 j _ ⟨hrT, mem_univ x⟩).symm
        rw [this]
        exact (ofReal_l2N (hmem (hwj j) r (Ioo_subset_Icc_self hrT))).symm
      simp only [h1]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ => show 0 ≤ Nj l r from l2N_nonneg _),
        ← ENNReal.ofReal_pow (Finset.sum_nonneg fun l _ => l2N_nonneg _)]
    rw [hint, lintegral_ofReal_Ioo ht.1 cS (fun r _ => sq_nonneg _), hew 0 h0T, hgint t ht,
      ← hG, ← ENNReal.ofReal_add (N0 0) G0, ← hM, ← ENNReal.ofReal_pow M0,
      show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hfinal
  · set P : ℝ → ℝ := fun r => ∑ l, Nlj l j r ^ 2 with hP
    have cP : ContinuousOn P (Icc 0 t) :=
      continuousOn_finsetSum _ fun l _ => ((clj l j).mono htT).pow 2
    have cQ : ContinuousOn (fun r => Ng r ^ 2) (Icc 0 t) := (cg.mono htT).pow 2
    have hen := energy_dissipation_le ht.1 (y := fun r => Nj j r ^ 2) (P := P)
      (Q := fun r => Ng r ^ 2)
      (D := fun r => 2 * ∫ x : Plane, sderiv j w (r, x) * fderiv ℝ (sderiv j w) (r, x) es)
      (((cj j).mono htT).pow 2) cP cQ
      (fun r hr => hasDerivAt_l2N_sq hT (hwj j) r (htT' hr)) (fun r hr => by
        have hrT := htT' hr
        have hrI := Ioo_subset_Icc_self hrT
        set W : Plane → ℝ := fun y => w (r, y) with hWdef
        set Γ : Plane → ℝ := fun y => g (r, y) with hΓdef
        set V : Plane → ℝ := fun y => fderiv ℝ W y (e j) with hVdef
        have hW := hw.slice hT r hrI
        have hΓ := hg.slice hT r hrI
        have hV := (hwj j).slice hT r hrI
        have hVs : Hinf V := hV
        have hWc : ContDiff ℝ ∞ W := hW.1
        have hdl : ∀ (l : Fin 2) (G : Plane → ℝ), ContDiff ℝ ∞ G →
            ContDiff ℝ ∞ fun y => fderiv ℝ G y (e l) := fun l G hG =>
          (hG.fderiv_right (by simp)).clm_apply contDiff_const
        -- the derivative of the equation
        have hdt : ∀ x : Plane, fderiv ℝ (sderiv j w) (r, x) es =
            (∑ l, fderiv ℝ (fun y => fderiv ℝ V y (e l)) x (e l)) + fderiv ℝ Γ x (e j) := by
          intro x
          have hz : ((r, x) : HPlane) ∈ slab T := ⟨hrT, mem_univ x⟩
          have hwz : ContDiffAt ℝ ∞ w (r, x) := hws.contDiffAt (hop.mem_nhds hz)
          have h1 : sderiv j w =ᶠ[𝓝 (r, x)] fun y => fderiv ℝ w y (ex j) := by
            filter_upwards [hop.mem_nhds hz] with y hy
            exact sderiv_eq hw.1 j y hy
          have hd : DifferentiableAt ℝ (fun y => fderiv ℝ w y es) (r, x) :=
            ((hwz.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt
              (by simp)
          rw [h1.fderiv_eq, fderiv_apply_comm (hwz.of_le (by norm_cast)) es (ex j)]
          change fderiv ℝ (fun y => fderiv ℝ w y es) (r, x) (0, e j) = _
          rw [← fderiv_slice hd]
          have h2 : (fun y : Plane => fderiv ℝ w (r, y) es) = fun y =>
              (∑ l, fderiv ℝ (fun y => fderiv ℝ W y (e l)) y (e l)) + Γ y :=
            funext fun y => hslice r hrT y
          have h3 : ∀ l, Differentiable ℝ fun y =>
              fderiv ℝ (fun y => fderiv ℝ W y (e l)) y (e l) := fun l =>
            (hdl l _ (hdl l _ hWc)).differentiable (by simp)
          rw [h2, fderiv_fun_add (DifferentiableAt.fun_sum fun l _ => h3 l x)
            ((show ContDiff ℝ ∞ Γ from hΓ.1).differentiable (by simp) x),
            fderiv_fun_sum fun l _ => h3 l x]
          simp only [add_apply, _root_.sum_apply]
          congr 1
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [fderiv_apply_comm ((hdl l _ hWc).contDiffAt.of_le (by norm_cast)) (e j) (e l)]
          have h4 : (fun y => fderiv ℝ (fun y => fderiv ℝ W y (e l)) y (e j)) =
              fun y => fderiv ℝ V y (e l) :=
            funext fun y => fderiv_apply_comm (hWc.contDiffAt.of_le (by norm_cast)) (e j) (e l)
          rw [h4]
        have i1 : Integrable fun x => V x *
            ∑ l, fderiv ℝ (fun y => fderiv ℝ V y (e l)) x (e l) :=
          (hVs.2 []).integrable_mul (memLp_finsetSum _ fun l _ => hVs.2 [l, l])
        have i2 : Integrable fun x => V x * fderiv ℝ Γ x (e j) :=
          (hVs.2 []).integrable_mul (hΓ.2 [j])
        have hsd : ∀ x : Plane, sderiv j w (r, x) = V x := fun x => rfl
        simp only [hsd, hdt, mul_add]
        rw [integral_add i1 i2, integral_mul_lap hVs.1 (hVs.2 []) (fun l => hVs.2 [l])
          (fun l => hVs.2 [l, l]),
          integral_mul_fderiv_e (u := V) (v := Γ) j (hVs.1.differentiable (by simp))
            (hΓ.1.differentiable (by simp)) (hVs.2 []) (hΓ.2 []) (hVs.2 [j]) (hΓ.2 [j])]
        have hcs : -∫ x, fderiv ℝ V x (e j) * Γ x ≤ Nlj j j r * Ng r := by
          refine (neg_le_abs _).trans ?_
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans ?_
          simp only [norm_mul]
          exact integral_norm_mul_le_l2N (hVs.2 [j]) (hΓ.2 [])
        have hjj : Nlj j j r ^ 2 ≤ P r :=
          Finset.single_le_sum (f := fun l => Nlj l j r ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ j)
        change 2 * (-P r + -∫ x, fderiv ℝ V x (e j) * Γ x) + P r ≤ Ng r ^ 2
        nlinarith only [hcs, hjj, sq_nonneg (Nlj j j r - Ng r)])
    have hPint : ∫⁻ r in Ioo 0 t, ∑ l, eLpNorm (fun x : Plane =>
        fderiv ℝ (fun y => fderiv ℝ w y (ex j)) (r, x) (ex l)) 2 volume ^ 2 =
        ∫⁻ r in Ioo 0 t, ENNReal.ofReal (P r) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      have hrT := htT' hr
      have h1 : ∀ l, eLpNorm (fun x : Plane =>
          fderiv ℝ (fun y => fderiv ℝ w y (ex j)) (r, x) (ex l)) 2 volume =
          ENNReal.ofReal (Nlj l j r) := by
        intro l
        have : (fun x : Plane => fderiv ℝ (fun y => fderiv ℝ w y (ex j)) (r, x) (ex l)) =
            fun x => sderiv l (sderiv j w) (r, x) := by
          funext x
          have hz : ((r, x) : HPlane) ∈ slab T := ⟨hrT, mem_univ x⟩
          have h1 : (fun y => fderiv ℝ w y (ex j)) =ᶠ[𝓝 (r, x)] sderiv j w := by
            filter_upwards [hop.mem_nhds hz] with y hy
            exact (sderiv_eq hw.1 j y hy).symm
          rw [h1.fderiv_eq, sderiv_eq (hwj j).1 l _ hz]
        rw [this]
        exact (ofReal_l2N (hmem (hwlj l j) r (Ioo_subset_Icc_self hrT))).symm
      simp only [h1, hP]
      rw [ENNReal.ofReal_sum_of_nonneg fun l _ => sq_nonneg _]
      exact Finset.sum_congr rfl fun l _ => (ENNReal.ofReal_pow (l2N_nonneg _) 2).symm
    have hQint : ∫⁻ r in Ioo 0 t, eLpNorm (fun x : Plane => g (r, x)) 2 volume ^ 2 =
        ∫⁻ r in Ioo 0 t, ENNReal.ofReal (Ng r ^ 2) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      simp only [eg r (Ioo_subset_Icc_self (htT' hr))]
      exact (ENNReal.ofReal_pow (Ng0 r) 2).symm
    have hej : ∀ r ∈ Icc 0 T,
        eLpNorm (fun x : Plane => fderiv ℝ (fun y => w (r, y)) x (e j)) 2 volume ^ 2 =
          ENNReal.ofReal (Nj j r ^ 2) := by
      intro r hr
      rw [ENNReal.ofReal_pow (l2N_nonneg _)]
      exact congrArg (· ^ 2) (ofReal_l2N (hmem (hwj j) r hr)).symm
    have P0 : ∀ r, 0 ≤ P r := fun r => Finset.sum_nonneg fun l _ => sq_nonneg _
    have iP : 0 ≤ ∫ r in (0 : ℝ)..t, P r := intervalIntegral.integral_nonneg ht.1 fun r _ => P0 r
    have iQ : 0 ≤ ∫ r in (0 : ℝ)..t, Ng r ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 fun r _ => sq_nonneg _
    rw [hPint, hQint, hej t ht, hej 0 h0T, lintegral_ofReal_Ioo ht.1 cP (fun r _ => P0 r),
      lintegral_ofReal_Ioo ht.1 cQ (fun r _ => sq_nonneg _),
      ← ENNReal.ofReal_add (sq_nonneg _) iP, ← ENNReal.ofReal_add (sq_nonneg _) iQ]
    exact ENNReal.ofReal_le_ofReal hen

end Magnetic
