module

public import css_gwp.Gauge.GaugeTransform.Regular
import css_gwp.Gauge.GaugeTransform.Config
import css_gwp.Gauge.GaugeTransform.Time
import css_gwp.Paradifferential.Box.Slices
import css_gwp.Paradifferential.Gauge
import css_gwp.Tension.Main.Transfer
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.GaugeCovariance
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Regular gauge transformations of solutions of (dP-CSS)

A regular gauge transformation `(A, φ) ↦ (A + dχ, e^{iχ} φ)` maps smooth solutions of (dP-CSS) on
`[0, T] × ℝ² × [0, S]` to smooth solutions (`IsSmoothDP.gauge`). A sufficient condition
for `χ` to be regular is `IsRegularGauge.of_hinf`, in `css_gwp.Gauge.GaugeTransform.Regular`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-! ### The equations only depend on the germ of the connection -/

section Germ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A B : E → E →L[ℝ] ℝ} {z : E}

private lemma curv_germ (h : A =ᶠ[𝓝 z] B) (v w : E) : curv A v w =ᶠ[𝓝 z] curv B v w := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  have h1 : ∀ u : E, (fun x => A x u) =ᶠ[𝓝 y] fun x => B x u := fun u =>
    hy.fun_comp fun L => L u
  simp only [curv]
  rw [(h1 w).fderiv_eq, (h1 v).fderiv_eq]

private lemma covD_germ (h : A =ᶠ[𝓝 z] B) (v : E) (Φ : E → ℂ) :
    covD A v Φ =ᶠ[𝓝 z] covD B v Φ := by
  filter_upwards [h] with y hy
  simp only [covD, hy]

private lemma covLap_germ (h : A =ᶠ[𝓝 z] B) {ι : Type*} [Fintype ι] (d : ι → E) (Φ : E → ℂ) :
    covLap A d Φ z = covLap B d Φ z := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := covD_germ h (d j) Φ
  change fderiv ℝ (covD A (d j) Φ) z (d j) - Complex.I * (A z (d j) : ℂ) * covD A (d j) Φ z =
    fderiv ℝ (covD B (d j) Φ) z (d j) - Complex.I * (B z (d j) : ℂ) * covD B (d j) Φ z
  rw [h1.fderiv_eq, h1.self_of_nhds, h.self_of_nhds]

end Germ

private lemma solvesDP_germ {A B : DConn} {φ : DSpace → ℂ} {z : DSpace} (h : A =ᶠ[𝓝 z] B)
    (hA : SolvesDP A φ z) : SolvesDP B φ z := by
  refine ⟨?_, fun μ => ?_⟩
  · rw [← (covD_germ h ds φ).self_of_nhds, ← covLap_germ h dx φ]
    exact hA.scalar
  · rw [← (curv_germ h ds (dtx μ)).self_of_nhds]
    refine (hA.gauge μ).trans (Finset.sum_congr rfl fun l _ => ?_)
    rw [(curv_germ h (dx l) (dtx μ)).fderiv_eq]

private lemma solvesCSS_germ {lam : ℝ} {A B : HConn} {φ : HPlane → ℂ} {z : HPlane}
    (h : A =ᶠ[𝓝 z] B) (hA : SolvesCSS lam A φ z) : SolvesCSS lam B φ z := by
  refine ⟨?_, fun j => ?_⟩
  · rw [← (covD_germ h es φ).self_of_nhds, ← covLap_germ h ex φ]
    exact hA.schrodinger
  · rw [← (curv_germ h es (ex j)).self_of_nhds, hA.ampere j]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ => ?_)
    refine congrArg _ (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun l _ => ?_))
    · unfold current
      rw [(covD_germ h (ex k) φ).self_of_nhds]
    · rw [(curv_germ h (ex l) (ex k)).fderiv_eq]

/-! ### The slices of a gauge transform -/

variable {T S : ℝ} {A : DConn} {φ : DSpace → ℂ} {χ : DSpace → ℝ}

private lemma sliceA_gaugeBox (hχ : ContDiffOn ℝ ∞ χ (dboxClosed T S)) {s t : ℝ}
    (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) :
    sliceA ((A.gaugeBox T S χ).atS s) t =
      gaugeA (fun x : Plane => χ (s, (t, x))) (sliceA (A.atS s) t) := by
  funext x
  rw [gaugeA, (hasFDerivAt_slice_box hχ hs ht x).fderiv]
  ext v
  simp [sliceA, DConn.atS, DConn.gaugeBox]

private lemma contDiff_sliceA_box (hA : ContDiffOn ℝ ∞ A (dboxClosed T S)) {s t : ℝ}
    (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (sliceA (A.atS s) t) :=
  ((contDiff_slice_box hA hs ht).clm_comp contDiff_const).clm_comp contDiff_const

/-- The covariant energy is gauge invariant. -/
private lemma covEnergy_gauge {a : Plane → Plane →L[ℝ] ℝ} {θ : Plane → ℝ} {u : Plane → ℂ}
    (ha : ContDiff ℝ ∞ a) (hθ : ContDiff ℝ ∞ θ) (hu : ContDiff ℝ ∞ u) (N : ℕ) :
    covEnergy N (gaugeA θ a) (gaugeΦ θ u) = covEnergy N a u := by
  have hn : ∀ x, ‖gaugeΦ θ u x‖ = ‖u x‖ := fun x => by
    rw [gaugeΦ, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  have hc : curv (gaugeA θ a) (e 0) (e 1) = curv a (e 0) (e 1) := by
    funext x
    exact (curv_gaugeA (ha.differentiable (by simp) x)
      (hθ.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) _ _).symm
  have hG : gaussTension (gaugeΦ θ u) (curv (gaugeA θ a) (e 0) (e 1)) =
      gaussTension u (curv a (e 0) (e 1)) := by
    funext x
    simp only [gaussTension, hc, hn]
  have hJ : ∀ n, jetNorm (fun J => iterCovD (gaugeA θ a) e J (gaugeΦ θ u)) n 2 =
      jetNorm (fun J => iterCovD a e J u) n 2 := by
    intro n
    refine Finset.sum_congr rfl fun J _ => ?_
    have hm : Continuous (iterCovD a e (List.ofFn J) u) :=
      (contDiffOn_univ.1 (contDiffOn_iterCovD isOpen_univ ha.contDiffOn hu.contDiffOn e
        _)).continuous
    change eLpNorm (iterCovD (gaugeA θ a) e (List.ofFn J) (gaugeΦ θ u)) 2 volume =
      eLpNorm (iterCovD a e (List.ofFn J) u) 2 volume
    rw [iterCovD_gaugeΦ ha hθ hu]
    exact eLpNorm_cphase_mul hθ.continuous hm.aestronglyMeasurable 2
  unfold covEnergy
  rw [hG]
  simp only [hn, hJ]

/-! ### The theorem -/

/-- **The equation (CSS) at `s = 0`** for the gauge transform. -/
private lemma css_gauge {lam : ℝ} (hS : 0 < S) {X : ℝ → ℝ → FEConfig}
    (h : IsSmoothDP lam T S A φ X) (hχ : ContDiffOn ℝ ∞ χ (dboxClosed T S)) :
    ∀ z ∈ slab T, SolvesCSS lam ((A.gaugeBox T S χ).atS 0) (fun w => gaugeΦ χ φ (0, w)) z := by
  have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have hm : MapsTo (fun w : HPlane => ((0, w) : DSpace)) (slab T) (dboxClosed T S) :=
    fun w hw => ⟨h0, Ioo_subset_Icc_self hw.1, mem_univ _⟩
  have hopen : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hcd : ContDiff ℝ ∞ fun w : HPlane => ((0, w) : DSpace) :=
    contDiff_const.prodMk contDiff_id
  have hA0 : ContDiffOn ℝ ∞ (A.atS 0) (slab T) :=
    (h.smooth_A.comp hcd.contDiffOn hm).clm_comp contDiffOn_const
  have hφ0 : ContDiffOn ℝ ∞ (fun w => φ (0, w)) (slab T) := h.smooth_φ.comp hcd.contDiffOn hm
  have hχ0 : ContDiffOn ℝ ∞ (fun w => χ (0, w)) (slab T) := hχ.comp hcd.contDiffOn hm
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    fun n => WithTop.coe_le_coe.2 le_top
  intro z hz
  have key := SolvesCSS.gauge_covariant (lam := lam) hopen (hA0.of_le (hle 1))
    (hφ0.of_le (hle 2)) (hχ0.of_le (hle 2)) h.css z hz
  refine solvesCSS_germ ?_ key
  filter_upwards [hopen.mem_nhds hz] with w hw
  have h1 : HasFDerivWithinAt χ (fderivWithin ℝ χ (dboxClosed T S) (0, w)) (dboxClosed T S)
      (0, w) := (hχ.differentiableOn (by simp) _ (hm hw)).hasFDerivWithinAt
  have h2 : HasFDerivAt (fun y => χ (0, y))
      ((fderivWithin ℝ χ (dboxClosed T S) (0, w)).comp (ContinuousLinearMap.inr ℝ ℝ HPlane)) w :=
    (h1.comp w (hasFDerivAt_prodMk_right (0 : ℝ) w).hasFDerivWithinAt hm).hasFDerivAt
      (hopen.mem_nhds hw)
  rw [h2.fderiv]
  rfl

/-- A regular gauge transformation maps smooth solutions of (dP-CSS) to smooth solutions. -/
theorem IsSmoothDP.gauge {lam T S : ℝ} (hT : 0 < T) (hS : 0 < S) {A : DConn}
    {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X) {χ : DSpace → ℝ}
    (hχ : IsRegularGauge T S χ) :
    ∃ X', IsSmoothDP lam T S (A.gaugeBox T S χ) (gaugeΦ χ φ) X' := by
  classical
  have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have hθ : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 S, IsSmoothGauge fun x : Plane => χ (s, (t, x)) :=
    fun t ht s hs => hχ.isSmoothGauge_slice hT hS hs ht
  set X' : ℝ → ℝ → FEConfig := fun t s =>
    if hc : t ∈ Icc 0 T ∧ s ∈ Icc 0 S then gaugeConfig (X t s) _ (hθ t hc.1 s hc.2)
    else X t s with hX'
  have hX : ∀ t (ht : t ∈ Icc 0 T), ∀ s (hs : s ∈ Icc 0 S),
      X' t s = gaugeConfig (X t s) _ (hθ t ht s hs) := fun t ht s hs => by
    simp only [hX', dite_eq_left (And.intro ht hs)]
  have hbox : UniqueDiffOn ℝ (dboxClosed T S) := uniqueDiffOn_dboxClosed hT hS
  have hA' : ContDiffOn ℝ ∞ (A.gaugeBox T S χ) (dboxClosed T S) :=
    h.smooth_A.add (hχ.smooth.fderivWithin hbox (by simp))
  have hφ' : ContDiffOn ℝ ∞ (gaugeΦ χ φ) (dboxClosed T S) :=
    ((contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hχ.smooth)).cexp).mul
      h.smooth_φ
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    fun n => WithTop.coe_le_coe.2 le_top
  refine ⟨X', hA', hφ', fun z hz => ?_, css_gauge hS h hχ.smooth, fun t ht s hs k => ?_,
    fun t ht s hs => ?_, fun t ht s hs => ?_, fun N => ?_, fun t ht => ?_, fun t ht => ?_,
    ?_, ?_, fun j k => ?_⟩
  -- the heat equation
  · have hsub := dbox_subset_closed T S
    have key := SolvesDP.gauge_covariant (isOpen_dbox T S) ((h.smooth_A.mono hsub).of_le (hle 1))
      ((h.smooth_φ.mono hsub).of_le (hle 2)) ((hχ.smooth.mono hsub).of_le (hle 2)) h.heat z hz
    refine solvesDP_germ ?_ key
    filter_upwards [(isOpen_dbox T S).mem_nhds hz] with w hw
    rw [DConn.gaugeBox, fderivWithin_of_mem_nhds (dboxClosed_mem_nhds hw)]
  -- the slices
  · rw [hX t ht s hs]
    funext x
    change (X t s).a k x + fderiv ℝ (fun y : Plane => χ (s, (t, y))) x (e k) = _
    rw [h.slice_a t ht s hs k, fderiv_slice_box hχ.smooth hs ht]
    rfl
  · rw [hX t ht s hs]
    funext x
    change cphase (fun x : Plane => χ (s, (t, x))) x * (X t s).φ x = _
    rw [h.slice_φ t ht s hs]
    rfl
  · rw [hX t ht s hs]
    exact (h.smooth_slice t ht s hs).gaugeConfig _
  -- the energy
  · obtain ⟨M, hM, hE⟩ := h.energy N
    refine ⟨M, hM, fun t ht s hs => le_of_eq_of_le ?_ (hE t ht s hs)⟩
    rw [sliceA_gaugeBox hχ.smooth hs ht]
    exact covEnergy_gauge (contDiff_sliceA_box h.smooth_A hs ht) (hθ t ht s hs).smooth
      (contDiff_slice_box h.smooth_φ hs ht) N
  · rw [hX t ht 0 h0]
    exact (isGaugeTransform_gaugeConfig _ _).memE_transform (h.mem t ht)
  -- continuity in time
  · obtain ⟨M, hM⟩ := hχ.exists_time_bounds hT hS
    obtain ⟨K, hK⟩ := exists_distE_gaugeConfig_le (X t 0)
    set C : ℝ≥0∞ := K * M + M + M with hC
    have hCt : C ≠ ⊤ := by simp [hC, ENNReal.mul_eq_top]
    have hbound : ∀ r ∈ Icc 0 T, distE (X' r 0) (X' t 0) ≤
        distE (X r 0) (X t 0) + C * ENNReal.ofReal |r - t| := by
      intro r hr
      have hr' := (hθ r hr 0 h0).smooth
      have ht' := (hθ t ht 0 h0).smooth
      have hsub : ∀ (j : Plane) (x : Plane),
          fderiv ℝ (fun y : Plane => χ (0, (r, y)) - χ (0, (t, y))) x j =
            fderiv ℝ (fun y : Plane => χ (0, (r, y))) x j -
              fderiv ℝ (fun y : Plane => χ (0, (t, y))) x j := fun j x => by
        rw [fderiv_fun_sub (hr'.differentiable (by simp) x) (ht'.differentiable (by simp) x),
          sub_apply]
      have hd1 : ∀ (f : Plane → ℝ), ContDiff ℝ ∞ f → ∀ k : Fin 2,
          ContDiff ℝ ∞ fun y => fderiv ℝ f y (e k) := fun f hf k =>
        (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      have hη : IsSmoothGauge fun y : Plane => χ (0, (r, y)) - χ (0, (t, y)) := by
        refine ⟨hr'.sub ht', fun k => ?_, fun j k => ?_⟩
        · rw [funext (hsub (e k))]
          exact ((hθ r hr 0 h0).memLp_d k).sub ((hθ t ht 0 h0).memLp_d k)
        · have he : (fun x => fderiv ℝ (fun y => fderiv ℝ
              (fun w : Plane => χ (0, (r, w)) - χ (0, (t, w))) y (e k)) x (e j)) =
              (fun x => fderiv ℝ (fun y => fderiv ℝ (fun w : Plane => χ (0, (r, w))) y (e k)) x
                (e j)) - fun x => fderiv ℝ
                  (fun y => fderiv ℝ (fun w : Plane => χ (0, (t, w))) y (e k)) x (e j) := by
            funext x
            rw [funext (hsub (e k)), fderiv_fun_sub ((hd1 _ hr' k).differentiable (by simp) x)
              ((hd1 _ ht' k).differentiable (by simp) x)]
            rfl
          rw [he]
          exact ((hθ r hr 0 h0).memLp_dd j k).sub ((hθ t ht 0 h0).memLp_dd j k)
      set Z := gaugeConfig (X r 0) _ hη with hZ
      have g1 : IsGaugeTransform (hθ t ht 0 h0).toGauge Z (X' r 0) := by
        rw [hX r hr 0 h0]
        refine ⟨fun k => Eventually.of_forall fun x => ?_, Eventually.of_forall fun x => ?_⟩
        · change (X r 0).a k x + fderiv ℝ (fun y : Plane => χ (0, (r, y))) x (e k) =
            (X r 0).a k x + fderiv ℝ (fun y : Plane => χ (0, (r, y)) - χ (0, (t, y))) x (e k) +
              fderiv ℝ (fun y : Plane => χ (0, (t, y))) x (e k)
          rw [hsub]
          ring
        · change Complex.exp (Complex.I * (χ (0, (r, x)) : ℂ)) * (X r 0).φ x =
            Complex.exp (Complex.I * (χ (0, (t, x)) : ℂ)) *
              (Complex.exp (Complex.I * ((χ (0, (r, x)) - χ (0, (t, x)) : ℝ) : ℂ)) * (X r 0).φ x)
          rw [← mul_assoc, ← Complex.exp_add]
          congr 2
          push_cast
          ring
      have g2 : IsGaugeTransform (hθ t ht 0 h0).toGauge (X t 0) (X' t 0) := by
        rw [hX t ht 0 h0]
        exact isGaugeTransform_gaugeConfig _ _
      obtain ⟨hsup, h4, h2⟩ := hM r hr t ht
      refine (g1.distE_le g2).trans ?_
      refine (hK (X r 0) _ hη (M * |r - t|) (by positivity) hsup).trans
        (add_le_add le_rfl ?_)
      refine (add_le_add (add_le_add le_rfl h4) h2).trans_eq ?_
      rw [ENNReal.ofReal_mul M.coe_nonneg, ENNReal.ofReal_coe_nnreal, hC]
      ring
    have hlim : Tendsto (fun r => distE (X r 0) (X t 0) + C * ENNReal.ofReal |r - t|)
        (𝓝[Icc 0 T] t) (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ => ENNReal.ofReal |r - t|) (𝓝[Icc 0 T] t) (𝓝 0) := by
        have h2 : Continuous fun r : ℝ => ENNReal.ofReal |r - t| :=
          ENNReal.continuous_ofReal.comp (continuous_id.sub continuous_const).abs
        have h3 := h2.tendsto t
        rw [sub_self, abs_zero, ENNReal.ofReal_zero] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      have h4 := (h.continuous t ht).add (ENNReal.Tendsto.const_mul (a := C) h1 (Or.inr hCt))
      rwa [mul_zero, add_zero] at h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hbound r hr
  -- the potential
  · have h1 : HinfBox T S fun z => A z dt :=
      ⟨h.smooth_A.clm_apply contDiffOn_const, h.potential_t⟩
    refine (h1.add (hχ.hinfBox_dt hT hS)).2.congr_eqOn_dbox fun z hz => ?_
    change _ = A z dt + dBox T S (some none) χ z
    rfl
  · have h1 : HinfBox T S fun z => A z ds :=
      ⟨h.smooth_A.clm_apply contDiffOn_const, h.potential_s⟩
    refine (h1.add (hχ.hinfBox_ds hT hS)).2.congr_eqOn_dbox fun z hz => ?_
    change _ = A z ds + dBox T S none χ z
    rfl
  · have hAk : ContDiffOn ℝ ∞ (fun w => A w (dx k)) (dboxClosed T S) :=
      h.smooth_A.clm_apply contDiffOn_const
    have h1 : HinfBox T S (dBox T S (some (some j)) fun w => A w (dx k)) :=
      hinfBox_of_eqOn_dbox (contDiffOn_dBox hT hS hAk _) (h.potential_x j k)
        fun z hz => dBox_eq _ hz
    refine (h1.add (hχ.hinfBox_dxx hT hS j k)).2.congr_eqOn_dbox fun z hz => ?_
    have hv := contDiffOn_dBox hT hS hχ.smooth (some (some k))
    have he : (fun w => A.gaugeBox T S χ w (dx k)) =
        fun w => A w (dx k) + dBox T S (some (some k)) χ w := rfl
    have d1 : DifferentiableAt ℝ (fun w => A w (dx k)) z :=
      (hAk.contDiffAt (dboxClosed_mem_nhds hz)).differentiableAt (by simp)
    have d2 : DifferentiableAt ℝ (dBox T S (some (some k)) χ) z :=
      (hv.contDiffAt (dboxClosed_mem_nhds hz)).differentiableAt (by simp)
    rw [he, fderiv_fun_add d1 d2, add_apply]
    dsimp only
    rw [dBox_eq (some (some j)) hz, dBox_eq (some (some j)) hz]
    rfl

end Magnetic
