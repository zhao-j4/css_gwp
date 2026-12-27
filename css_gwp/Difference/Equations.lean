module

public import css_gwp.Difference.Defs
public import css_gwp.Difference.Equations.ParaOp
import css_gwp.Energy.Fields
import css_gwp.Strichartz.Commutator
import css_gwp.Strichartz.LowHigh.Fields
import css_gwp.Strichartz.Energy
import css_gwp.Picard.Energy.Basic
import css_gwp.Continuation.AbstractEnergy
import css_gwp.Conservation.Conservation.Bounds
import css_gwp.Picard.Path.Basic
import css_gwp.Picard.Path.Bounded
import css_gwp.Picard.Path.Slices
import css_gwp.Picard.Growth.Basic
import css_gwp.Tension.Schrodinger.Leibniz
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import css_gwp.Tension.Slice.Restrict

/-!
# Section 10: the equations for the differences `δ𝐃_J φ(s)`

* `IsSmoothDP.hinfPath_covDiff`: `δ𝐃_J φ(s) ∈ C^∞([0, T]; H^∞)`.
* `IsSmoothDP.covDiff_energy`: the energy inequality for `δ𝐃_J φ(s)`, integrated in time.
* `IsSmoothDP.aemeasurable_covDiff`: joint measurability in `(t, s)`.
* `covDiff_schrodinger`: Lemma 10.3, (10.5).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

open Magnetic.AffineBounds

variable {lam T S s : ℝ} {A A' : DConn} {φ φ' : DSpace → ℂ} {X X' : ℝ → ℝ → FEConfig}

/-- `δ𝐃_J φ(s) ∈ C^∞([0, T]; H^∞)` for `s ∈ [0, S]` and `J ≠ []`. -/
theorem IsSmoothDP.hinfPath_covDiff (h : IsSmoothDP lam T S A φ X)
    (h' : IsSmoothDP lam T S A' φ' X') (hT : 0 < T) (hS : 0 < S) (hs : s ∈ Icc 0 S)
    {J : List (Fin 2)} (hJ : J ≠ []) : HinfPath T (covDiff A A' φ φ' s J) :=
  (h.hinfPath_covPath hT hS hs hJ).sub (h'.hinfPath_covPath hT hS hs hJ)

/-! ### The energy inequality -/

/-- The derivative of `‖w(t)‖²_{L²}` for an `H^∞` path `w`. -/
private theorem hasDerivAt_sq (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (hs : s ∈ Icc 0 S) {w : HPlane → ℂ} (hw : HinfPath T w) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ∃ d : ℝ, HasDerivAt (fun r => ∫ x : Plane, ‖w (r, x)‖ ^ 2) d t ∧
      |d| ≤ 2 * l2N (fun x => w (t, x)) * l2N (fun x => paraPath T A s w [] (t, x)) := by
  set f := paraOp (A.atS s) w with hf
  have hgP := h.hinfPath_paraPath hT hS hs hw []
  have hfg : EqOn f (paraPath T A s w []) (slab T) := h.paraOp_eqOn_paraPath hT hS hs hw []
  have hΩ : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hws : ContDiffOn ℝ ∞ w (slab T) := hw.1.mono (slab_subset_closed T)
  have hfs : ∀ r ∈ Ioo 0 T, (fun x : Plane => f (r, x)) =
      fun x => paraPath T A s w [] (r, x) := fun r hr =>
    funext fun x => hfg ⟨hr, mem_univ x⟩
  have hsl : ∀ (v : HPlane → ℂ), HinfPath T v → ∀ r ∈ Ioo 0 T,
      MemLp (fun x : Plane => v (r, x)) 2 volume := fun v hv r hr =>
    (hv.slice hT r (Ioo_subset_Icc_self hr)).2 []
  have hcont : ∀ (v : HPlane → ℂ), HinfPath T v → ∀ r ∈ Ioo 0 T,
      Tendsto (fun q => eLpNorm (fun x : Plane => v (q, x) - v (r, x)) 2 volume) (𝓝 r)
        (𝓝 0) := by
    intro v hv r hr
    have := hv.tendsto_eLpNorm_two_sub hT (Ioo_subset_Icc_self hr)
    rwa [nhdsWithin_eq_nhds.2 (Icc_mem_nhds hr.1 hr.2)] at this
  have key := abstract_energy (T := T) (A := A.atS s) (V := 0) (u := w) (f := f)
    ((h.contDiffOn_atS hs).of_le (WithTop.coe_le_coe.2 le_top))
    (hws.of_le (WithTop.coe_le_coe.2 le_top))
    (fun z _ => by simp [hf, paraOp]) (hsl w hw)
    (fun r hr => by rw [hfs r hr]; exact hsl _ hgP r hr) ?_ (hcont w hw) ?_ t ht
  · refine ⟨_, key.1, ?_⟩
    have e1 : (fun x : Plane => f (t, x)) = fun x => paraPath T A s w [] (t, x) := hfs t ht
    have h2 := key.1.deriv ▸ key.2
    rw [← e1]
    exact h2
  · intro r hr
    have hD : ∀ j : Fin 2, ∃ M : ℝ≥0, ∀ q ∈ Icc 0 T,
        eLpNorm (fun x : Plane => covP (paraPot A s) w [j] (q, x)) 2 volume ≤ M :=
      fun j => (h.hinfPath_covPara hT hS hs hw [j]).eLpNorm_slice_le hT
    choose M hM using hD
    refine ⟨((∑ j, M j : ℝ≥0) : ℝ≥0∞), ENNReal.coe_ne_top, ?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds hr] with q hq j
    have e1 : (fun x : Plane => covD (A.atS s) (ex j) w (q, x)) =
        fun x => covP (paraPot A s) w [j] (q, x) := by
      funext x
      exact h.iterCovD_atS_eqOn hT hS hs hw [j] ⟨hq, mem_univ x⟩
    rw [e1]
    exact (hM j q (Ioo_subset_Icc_self hq)).trans (ENNReal.coe_le_coe.2
      (Finset.single_le_sum (f := M) (fun _ _ => zero_le) (Finset.mem_univ j)))
  · intro r hr
    refine (hcont _ hgP r hr).congr' ?_
    filter_upwards [isOpen_Ioo.mem_nhds hr] with q hq
    exact congrArg (eLpNorm · 2 volume) (funext fun x => by
      rw [hfg ⟨hq, mem_univ x⟩, hfg ⟨hr, mem_univ x⟩])

/-- A function whose derivative is bounded by a continuous function `g` in the interior changes
by at most the integral of `g`. -/
private theorem abs_sub_le_integral {F g : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q)
    (hF : ContinuousOn F (Icc p q)) (hg : ContinuousOn g (Icc p q))
    (hd : ∀ x ∈ Ioo p q, ∃ d, HasDerivAt F d x ∧ |d| ≤ g x) :
    |F q - F p| ≤ ∫ x in p..q, g x := by
  have hgi : IntegrableOn g (Icc p q) := hg.integrableOn_Icc
  have hder : ∀ x ∈ Ioo p q, HasDerivAt F (deriv F x) x ∧ |deriv F x| ≤ g x := by
    intro x hx
    obtain ⟨d, h1, h2⟩ := hd x hx
    rw [h1.deriv]
    exact ⟨h1, h2⟩
  have h1 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hpq hF
    (fun x hx => (hder x hx).1.hasDerivWithinAt) hgi
    (fun x hx => (le_abs_self _).trans (hder x hx).2)
  have h2 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hpq hF.neg
    (fun x hx => (hder x hx).1.neg.hasDerivWithinAt) hgi
    (fun x hx => (neg_le_abs _).trans (hder x hx).2)
  simp only [Pi.neg_apply] at h2
  exact abs_sub_le_iff.2 ⟨h1, by linarith⟩

/-- **Section 10**, the energy identity for `δ𝐃_J φ(s)`, integrated in time, as an inequality. -/
theorem IsSmoothDP.covDiff_energy (h : IsSmoothDP lam T S A φ X)
    (h' : IsSmoothDP lam T S A' φ' X') (hT : 0 < T) (hS : 0 < S) (hs : s ∈ Icc 0 S)
    {J : List (Fin 2)} (hJ : J ≠ []) {t₁ t₂ : ℝ} (h₁ : t₁ ∈ Icc 0 T) (h₂ : t₂ ∈ Icc 0 T) :
    eLpNorm (sl (covDiff A A' φ φ' s J) t₂) 2 volume ^ 2 ≤
      eLpNorm (sl (covDiff A A' φ φ' s J) t₁) 2 volume ^ 2 +
        2 * ∫⁻ t in Ioo (min t₁ t₂) (max t₁ t₂),
          eLpNorm (sl (paraOp (A.atS s) (covDiff A A' φ φ' s J)) t) 2 volume *
            eLpNorm (sl (covDiff A A' φ φ' s J) t) 2 volume := by
  have hw := h.hinfPath_covDiff h' hT hS hs hJ
  set w := covDiff A A' φ φ' s J with hwdef
  have hgP := h.hinfPath_paraPath hT hS hs hw []
  have hfg : EqOn (paraOp (A.atS s) w) (paraPath T A s w []) (slab T) :=
    h.paraOp_eqOn_paraPath hT hS hs hw []
  set a : ℝ → ℝ := fun r => l2N (fun x => w (r, x)) with ha
  set b : ℝ → ℝ := fun r => l2N (fun x => paraPath T A s w [] (r, x)) with hb
  set F : ℝ → ℝ := fun r => ∫ x : Plane, ‖w (r, x)‖ ^ 2 with hF
  have hac : ContinuousOn a (Icc 0 T) := HinfPath.continuousOn_l2N hT hw
  have hbc : ContinuousOn b (Icc 0 T) := HinfPath.continuousOn_l2N hT hgP
  have hwm : ∀ r ∈ Icc 0 T, MemLp (fun x : Plane => w (r, x)) 2 volume := fun r hr =>
    (hw.slice hT r hr).2 []
  have hFa : ∀ r ∈ Icc 0 T, F r = a r ^ 2 := fun r hr => integral_norm_sq_eq_l2N (hwm r hr)
  have hsub : Icc (min t₁ t₂) (max t₁ t₂) ⊆ Icc 0 T :=
    Icc_subset_Icc (le_min h₁.1 h₂.1) (max_le h₁.2 h₂.2)
  have hsubo : Ioo (min t₁ t₂) (max t₁ t₂) ⊆ Ioo 0 T :=
    Ioo_subset_Ioo (le_min h₁.1 h₂.1) (max_le h₁.2 h₂.2)
  set g : ℝ → ℝ := fun r => 2 * a r * b r with hg
  have hgc : ContinuousOn g (Icc 0 T) := (continuousOn_const.mul hac).mul hbc
  have hpq : min t₁ t₂ ≤ max t₁ t₂ := min_le_max
  have key := abs_sub_le_integral (F := F) (g := g) hpq
    (((hac.pow 2).congr hFa).mono hsub) (hgc.mono hsub)
    (fun r hr => hasDerivAt_sq h hT hS hs hw (hsubo hr))
  have hFle : F t₂ ≤ F t₁ + ∫ r in (min t₁ t₂)..(max t₁ t₂), g r := by
    rcases le_total t₁ t₂ with h12 | h12
    · rw [min_eq_left h12, max_eq_right h12] at key ⊢
      linarith [le_abs_self (F t₂ - F t₁)]
    · rw [min_eq_right h12, max_eq_left h12] at key ⊢
      linarith [neg_le_abs (F t₁ - F t₂)]
  have ha0 : ∀ r, 0 ≤ a r := fun r => l2N_nonneg _
  have hb0 : ∀ r, 0 ≤ b r := fun r => l2N_nonneg _
  have hsq : ∀ r ∈ Icc 0 T, eLpNorm (sl w r) 2 volume ^ 2 = ENNReal.ofReal (F r) := by
    intro r hr
    have e1 : eLpNorm (sl w r) 2 volume = ENNReal.ofReal (a r) := (ofReal_l2N (hwm r hr)).symm
    rw [e1, hFa r hr, ENNReal.ofReal_pow (ha0 r)]
  have hint : (∫⁻ t in Ioo (min t₁ t₂) (max t₁ t₂),
      eLpNorm (sl (paraOp (A.atS s) w) t) 2 volume * eLpNorm (sl w t) 2 volume) =
      ∫⁻ t in Ioo (min t₁ t₂) (max t₁ t₂), ENNReal.ofReal (b t * a t) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hr' := Ioo_subset_Icc_self (hsubo hr)
    have e1 : eLpNorm (sl w r) 2 volume = ENNReal.ofReal (a r) := (ofReal_l2N (hwm r hr')).symm
    have e2 : sl (paraOp (A.atS s) w) r = fun x => paraPath T A s w [] (r, x) :=
      funext fun x => hfg ⟨hsubo hr, mem_univ x⟩
    have e3 : eLpNorm (sl (paraOp (A.atS s) w) r) 2 volume = ENNReal.ofReal (b r) := by
      rw [e2]
      exact (ofReal_l2N ((hgP.slice hT r hr').2 [])).symm
    change _ * _ = _
    rw [e1, e3, ENNReal.ofReal_mul (hb0 r)]
  have hbai : IntegrableOn (fun t => b t * a t) (Ioo (min t₁ t₂) (max t₁ t₂)) :=
    ((hbc.mul hac).mono hsub).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hgint : (∫ r in (min t₁ t₂)..(max t₁ t₂), g r) =
      2 * ∫ t in Ioo (min t₁ t₂) (max t₁ t₂), b t * a t := by
    rw [intervalIntegral.integral_of_le hpq, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun r _ => by
      simp only [hg]
      ring
  have hI0 : 0 ≤ ∫ t in Ioo (min t₁ t₂) (max t₁ t₂), b t * a t :=
    setIntegral_nonneg measurableSet_Ioo fun r _ => mul_nonneg (hb0 r) (ha0 r)
  have hF0 : 0 ≤ F t₁ := integral_nonneg fun x => sq_nonneg _
  rw [hsq t₂ h₂, hsq t₁ h₁, hint,
    ← ofReal_integral_eq_lintegral_ofReal hbai
      (ae_of_all _ fun r => mul_nonneg (hb0 r) (ha0 r)),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add hF0 (mul_nonneg zero_le_two hI0), ← hgint]
  exact ENNReal.ofReal_le_ofReal hFle

/-! ### Measurability -/

/-- The iterated covariant derivatives of a slice. -/
private theorem iterCovD_atS_slice (h : IsSmoothDP lam T S A φ X) (hs : s ∈ Ioo 0 S)
    (J : List (Fin 2)) :
    EqOn (iterCovD (A.atS s) ex J fun w => φ (s, w))
      (fun y => iterCovD A dx J φ (s, y)) (slab T) := by
  have hA : ContDiffOn ℝ ∞ A (dbox T S) := h.smooth_A.mono (dbox_subset_closed T S)
  have hφ : ContDiffOn ℝ ∞ φ (dbox T S) := h.smooth_φ.mono (dbox_subset_closed T S)
  have hΩ : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  induction J with
  | nil => exact fun _ _ => rfl
  | cons j J ih =>
    intro y hy
    change covD (A.atS s) (ex j) (iterCovD (A.atS s) ex J fun w => φ (s, w)) y =
      covD A (dx j) (iterCovD A dx J φ) (s, y)
    rw [covD_congr hΩ ih (ex j) hy]
    exact covD_atS (contDiffOn_iterCovD (isOpen_dbox T S) hA hφ dx J) hs hy (ex j)

/-- `𝐃_J φ(s)` is the slice of `𝐃_J φ` on the open box. -/
private theorem covPath_eqOn_slice (h : IsSmoothDP lam T S A φ X) (hs : s ∈ Ioo 0 S)
    (J : List (Fin 2)) :
    EqOn (covPath A φ s J) (fun y => iterCovD A dx J φ (s, y)) (slab T) :=
  (h.covPath_eqOn (Ioo_subset_Icc_self hs) J).trans (iterCovD_atS_slice h hs J)

/-- The `L²_x` norm of a function which is continuous on the open box is measurable in
`(t, s)`. -/
private theorem aemeasurable_eLpNorm_box {G : DSpace → ℂ} (hG : ContinuousOn G (dbox T S))
    {f : ℝ × ℝ → Plane → ℂ}
    (hf : ∀ p ∈ Ioo 0 T ×ˢ Ioo 0 S, ∀ x, f p x = G (p.2, (p.1, x))) :
    AEMeasurable (fun p => eLpNorm (f p) 2 volume)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 S))) := by
  have hbox : MeasurableSet (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) S) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hμ : ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 S)) : Measure (ℝ × ℝ)) =
      volume.restrict (Ioo 0 T ×ˢ Ioo 0 S) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [hμ]
  have hjoint : AEMeasurable (fun q : (ℝ × ℝ) × Plane => ‖f q.1 q.2‖ₑ ^ (2 : ℝ))
      ((volume.restrict (Ioo 0 T ×ˢ Ioo 0 S)).prod (volume : Measure Plane)) := by
    have hν : (volume.restrict (Ioo 0 T ×ˢ Ioo 0 S)).prod (volume : Measure Plane) =
        ((volume : Measure (ℝ × ℝ)).prod (volume : Measure Plane)).restrict
          ((Ioo 0 T ×ˢ Ioo 0 S) ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hν]
    have hc : ContinuousOn (fun q : (ℝ × ℝ) × Plane => G (q.1.2, (q.1.1, q.2)))
        ((Ioo 0 T ×ˢ Ioo 0 S) ×ˢ univ) := by
      refine hG.comp (by fun_prop) fun q hq => ?_
      exact ⟨hq.1.2, hq.1.1, mem_univ _⟩
    have hm := hc.aemeasurable (μ := (volume : Measure (ℝ × ℝ)).prod (volume : Measure Plane))
      (hbox.prod MeasurableSet.univ)
    refine (hm.eNorm.pow_const (2 : ℝ)).congr ?_
    filter_upwards [ae_restrict_mem (hbox.prod MeasurableSet.univ)] with q hq
    rw [hf q.1 hq.1 q.2]
  have h1 := (hjoint.lintegral_prod_right').pow_const (1 / (2 : ℝ))
  refine h1.congr ?_
  filter_upwards [ae_restrict_mem hbox] with p hp
  have hfm : AEStronglyMeasurable (f p) volume := by
    have hc : Continuous fun x : Plane => G (p.2, (p.1, x)) :=
      hG.comp_continuous (by fun_prop) fun x => ⟨hp.2, hp.1, mem_univ x⟩
    rw [funext (hf p hp)]
    exact hc.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hfm,
    ENNReal.toReal_ofNat]

/-- **Section 10**, joint measurability in `(t, s)` of `‖δ𝐃_J φ(t, s)‖` and of
`‖P δ𝐃_J φ(t, s)‖`. The hypotheses on `T`, `S` and `J` are not used. -/
theorem IsSmoothDP.aemeasurable_covDiff (h : IsSmoothDP lam T S A φ X)
    (h' : IsSmoothDP lam T S A' φ' X') (hT : 0 < T) (hS : 0 < S) {J : List (Fin 2)}
    (hJ : J ≠ []) :
    AEMeasurable (fun p : ℝ × ℝ =>
        eLpNorm (sl (covDiff A A' φ φ' p.2 J) p.1) 2 volume)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 S))) ∧
    AEMeasurable (fun p : ℝ × ℝ =>
        eLpNorm (sl (paraOp (A.atS p.2) (covDiff A A' φ φ' p.2 J)) p.1) 2 volume)
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 S))) := by
  have _ : 0 < T ∧ 0 < S ∧ J ≠ [] := ⟨hT, hS, hJ⟩
  have hO := isOpen_dbox T S
  have hΩ : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hA : ContDiffOn ℝ ∞ A (dbox T S) := h.smooth_A.mono (dbox_subset_closed T S)
  have hA' : ContDiffOn ℝ ∞ A' (dbox T S) := h'.smooth_A.mono (dbox_subset_closed T S)
  have hφ : ContDiffOn ℝ ∞ φ (dbox T S) := h.smooth_φ.mono (dbox_subset_closed T S)
  have hφ' : ContDiffOn ℝ ∞ φ' (dbox T S) := h'.smooth_φ.mono (dbox_subset_closed T S)
  set W : DSpace → ℂ := fun z => iterCovD A dx J φ z - iterCovD A' dx J φ' z with hW
  have hWs : ContDiffOn ℝ ∞ W (dbox T S) :=
    (contDiffOn_iterCovD hO hA hφ dx J).sub (contDiffOn_iterCovD hO hA' hφ' dx J)
  have heq : ∀ s ∈ Ioo 0 S, EqOn (covDiff A A' φ φ' s J) (fun y => W (s, y)) (slab T) := by
    intro s hs y hy
    simp only [covDiff, hW, covPath_eqOn_slice h hs J hy, covPath_eqOn_slice h' hs J hy]
  refine ⟨aemeasurable_eLpNorm_box hWs.continuousOn fun p hp x => ?_, ?_⟩
  · exact heq p.2 hp.2 ⟨hp.1, mem_univ x⟩
  · set G : DSpace → ℂ := fun z => Complex.I * covD A dt W z + covLap A dx W z with hG
    have hGs : ContDiffOn ℝ ∞ G (dbox T S) :=
      (contDiffOn_const.mul (contDiffOn_covD hO hA hWs dt)).add (contDiffOn_covLap hO hA hWs dx)
    refine aemeasurable_eLpNorm_box hGs.continuousOn fun p hp x => ?_
    have hz : ((p.1, x) : HPlane) ∈ slab T := ⟨hp.1, mem_univ x⟩
    have h1 : covD (A.atS p.2) es (covDiff A A' φ φ' p.2 J) (p.1, x) =
        covD A dt W (p.2, (p.1, x)) := by
      rw [covD_congr hΩ (heq p.2 hp.2) es hz]
      exact covD_atS hWs hp.2 hz es
    have h2 : ∀ j, covD (A.atS p.2) (ex j)
          (covD (A.atS p.2) (ex j) (covDiff A A' φ φ' p.2 J)) (p.1, x) =
        covD A (dx j) (covD A (dx j) W) (p.2, (p.1, x)) := by
      intro j
      have h3 : EqOn (covD (A.atS p.2) (ex j) (covDiff A A' φ φ' p.2 J))
          (fun y => covD A (dx j) W (p.2, y)) (slab T) := by
        intro y hy
        rw [covD_congr hΩ (heq p.2 hp.2) (ex j) hy]
        exact covD_atS hWs hp.2 hy (ex j)
      rw [covD_congr hΩ h3 (ex j) hz]
      exact covD_atS (contDiffOn_covD hO hA hWs (dx j)) hp.2 hz (ex j)
    change paraOp (A.atS p.2) (covDiff A A' φ φ' p.2 J) (p.1, x) = G (p.2, (p.1, x))
    simp only [paraOp, covLap, hG, h1, h2]

/-! ### The Schrödinger equation for the differences -/

/-- `P = i𝐃_t + 𝐃^j𝐃_j` is linear. -/
private theorem paraOp_fun_sub {B : HConn} {u v : HPlane → ℂ} (hB : ContDiffOn ℝ ∞ B (slab T))
    (hu : ContDiffOn ℝ ∞ u (slab T)) (hv : ContDiffOn ℝ ∞ v (slab T)) {z : HPlane}
    (hz : z ∈ slab T) :
    paraOp B (fun w => u w - v w) z = paraOp B u z - paraOp B v z := by
  have hΩ : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hn := hΩ.mem_nhds hz
  have hd : ∀ {f : HPlane → ℂ}, ContDiffOn ℝ ∞ f (slab T) → ∀ y ∈ slab T,
      DifferentiableAt ℝ f y := fun hf y hy =>
    (hf.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
  have h2 : ∀ j, covD B (ex j) (covD B (ex j) fun w => u w - v w) z =
      covD B (ex j) (covD B (ex j) u) z - covD B (ex j) (covD B (ex j) v) z := by
    intro j
    have e1 : EqOn (covD B (ex j) fun w => u w - v w)
        (fun w => covD B (ex j) u w - covD B (ex j) v w) (slab T) := fun y hy =>
      covD_sub (hd hu y hy) (hd hv y hy) (ex j)
    rw [covD_congr hΩ e1 (ex j) hz]
    exact covD_sub (hd (contDiffOn_covD hΩ hB hu (ex j)) z hz)
      (hd (contDiffOn_covD hΩ hB hv (ex j)) z hz) (ex j)
  unfold paraOp covLap
  rw [covD_sub (hd hu z hz) (hd hv z hz), Finset.sum_congr rfl fun j _ => h2 j,
    Finset.sum_sub_distrib]
  ring

/-- `P 𝐃_J φ(s)` is the source `wordSource`. -/
private theorem paraOp_covPath_eq (n : ℕ) (J : Fin (n + 1) → Fin 2)
    (c : List (Fin 2) → List (Fin 2) → Fin 2 → ℂ) (d : List (Fin 2) → List (Fin 2) → ℂ)
    (hcd : ∀ (T : ℝ) (A : HConn) (u : HPlane → ℂ), ContDiffOn ℝ ∞ A (slab T) →
      ContDiffOn ℝ ∞ u (slab T) → ∀ z ∈ slab T,
      paraOp A (iterCovD A ex (List.ofFn J) u) z - iterCovD A ex (List.ofFn J) (paraOp A u) z =
        ∑ m ∈ Finset.antidiagonal n, ∑ K : Fin m.1 → Fin 2, ∑ L : Fin m.2 → Fin 2, ∑ j,
            c (List.ofFn K) (List.ofFn L) j *
              iterD ex (List.ofFn K) (fun w => (curv A es (ex j) w : ℂ)) z *
                iterCovD A ex (List.ofFn L) u z +
          ∑ m ∈ Finset.antidiagonal (n + 1), ∑ K : Fin m.1 → Fin 2, ∑ L : Fin m.2 → Fin 2,
            d (List.ofFn K) (List.ofFn L) *
              iterD ex (List.ofFn K) (fun w => (curv A (ex 0) (ex 1) w : ℂ)) z *
                iterCovD A ex (List.ofFn L) u z)
    (h : IsSmoothDP lam T S A φ X) (hs : s ∈ Icc 0 S) {z : HPlane} (hz : z ∈ slab T) :
    paraOp (A.atS s) (covPath A φ s (List.ofFn J)) z =
      wordSource lam n c d (List.ofFn J) A φ s z := by
  have hΩ : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  set B := A.atS s with hBdef
  set Φ : HPlane → ℂ := fun w => φ (s, w) with hΦdef
  have hB : ContDiffOn ℝ ∞ B (slab T) := h.contDiffOn_atS hs
  have hΦ : ContDiffOn ℝ ∞ Φ (slab T) :=
    h.smooth_φ.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun y hy => ⟨hs, Ioo_subset_Icc_self hy.1, mem_univ _⟩
  -- `P 𝐃_J φ(s)` is `P` applied to the iterated derivative in time × space
  have h1 : paraOp B (covPath A φ s (List.ofFn J)) z =
      paraOp B (iterCovD B ex (List.ofFn J) Φ) z := by
    have he : EqOn (covPath A φ s (List.ofFn J)) (iterCovD B ex (List.ofFn J) Φ) (slab T) :=
      h.covPath_eqOn hs _
    unfold paraOp covLap
    rw [covD_congr hΩ he es hz]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    exact covD_congr hΩ (fun y hy => covD_congr hΩ he (ex j) hy) (ex j) hz
  -- `𝐃_J P φ(s)` in terms of the tension field
  set N : HPlane → ℂ := fun w => ((1 - ‖Φ w‖ ^ 2 : ℝ) : ℂ) * Φ w with hN
  have hNs : ContDiffOn ℝ ∞ N (slab T) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (contDiffOn_const.sub (hΦ.norm_sq ℝ))).mul hΦ
  have hSs : ContDiffOn ℝ ∞ (schrTension lam B es ex Φ) (slab T) := by
    have h2 : ContDiffOn ℝ ∞ (fun w => ((lam / 2 * (1 - ‖Φ w‖ ^ 2) : ℝ) : ℂ)) (slab T) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        (contDiffOn_const.mul (contDiffOn_const.sub (hΦ.norm_sq ℝ)))
    exact ((contDiffOn_const.mul (contDiffOn_covD hΩ hB hΦ es)).add
      (contDiffOn_covLap hΩ hB hΦ ex)).add (h2.mul hΦ)
  have h3 : iterCovD B ex (List.ofFn J) (paraOp B Φ) z =
      iterCovD B ex (List.ofFn J) (schrTension lam B es ex Φ) z -
        (lam / 2 : ℂ) * iterCovD B ex (List.ofFn J) N z := by
    have e1 : paraOp B Φ =
        fun w => schrTension lam B es ex Φ w + (-(lam / 2 : ℂ)) * N w := by
      funext w
      simp only [paraOp, schrTension, hN]
      push_cast
      ring
    have e2 := iterCovD_add_of_contDiffOn (d := ex) hΩ hB hSs
      (contDiffOn_const.mul hNs : ContDiffOn ℝ ∞ (fun w => (-(lam / 2 : ℂ)) * N w) (slab T))
      (List.ofFn J) hz
    have e3 : iterCovD B ex (List.ofFn J) (fun w => (-(lam / 2 : ℂ)) * N w) z =
        (-(lam / 2 : ℂ)) * iterCovD B ex (List.ofFn J) N z := by
      have := iterCovD_const_mul_sum (d := ex) hΩ hB (-(lam / 2 : ℂ)) (g := fun _ : Unit => N)
        (fun _ => hNs) (List.ofFn J)
      simpa using this hz
    rw [e1, sub_eq_add_neg, ← neg_mul, ← e3]
    exact e2
  have h4 := hcd T B Φ hB hΦ z hz
  rw [h3] at h4
  rw [h1]
  unfold wordSource
  have e5 : ∀ L : List (Fin 2), covPath A φ s L z = iterCovD B ex L Φ z := fun L =>
    h.covPath_eqOn hs L hz
  simp only [e5, ← hBdef, ← hΦdef]
  linear_combination h4

/-- **Lemma 10.3**, (10.5) (`eq:Dphi-diff-t`), the Schrödinger equation for `δ𝐃_J φ(s)`, for a word
`J` of length `n + 1`. The paper has the first term on the right with the opposite sign. No gauge
condition is needed. -/
theorem covDiff_schrodinger (n : ℕ) (J : Fin (n + 1) → Fin 2) :
    ∃ (c : List (Fin 2) → List (Fin 2) → Fin 2 → ℂ) (d : List (Fin 2) → List (Fin 2) → ℂ),
    ∀ (lam T S s : ℝ) (A A' : DConn) (φ φ' : DSpace → ℂ) (X X' : ℝ → ℝ → FEConfig),
    IsSmoothDP lam T S A φ X → IsSmoothDP lam T S A' φ' X' → s ∈ Icc 0 S → ∀ z ∈ slab T,
      paraOp (A.atS s) (covDiff A A' φ φ' s (List.ofFn J)) z =
        -(paraOp (A.atS s) (covPath A' φ' s (List.ofFn J)) z -
          paraOp (A'.atS s) (covPath A' φ' s (List.ofFn J)) z) +
        (wordSource lam n c d (List.ofFn J) A φ s z -
          wordSource lam n c d (List.ofFn J) A' φ' s z) := by
  obtain ⟨c, d, hcd⟩ := low_high_commutator n J
  refine ⟨c, d, fun lam T S s A A' φ φ' X X' h h' hs z hz => ?_⟩
  have hΩ : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hsm : ∀ {B : DConn} {ψ : DSpace → ℂ} {Y : ℝ → ℝ → FEConfig},
      IsSmoothDP lam T S B ψ Y → ContDiffOn ℝ ∞ (covPath B ψ s (List.ofFn J)) (slab T) := by
    intro B ψ Y hY
    have hψ : ContDiffOn ℝ ∞ (fun w => ψ (s, w)) (slab T) :=
      hY.smooth_φ.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun y hy => ⟨hs, Ioo_subset_Icc_self hy.1, mem_univ _⟩
    exact (contDiffOn_iterCovD hΩ (hY.contDiffOn_atS hs) hψ ex _).congr (hY.covPath_eqOn hs _)
  have h1 : paraOp (A.atS s) (covDiff A A' φ φ' s (List.ofFn J)) z =
      paraOp (A.atS s) (covPath A φ s (List.ofFn J)) z -
        paraOp (A.atS s) (covPath A' φ' s (List.ofFn J)) z :=
    paraOp_fun_sub (h.contDiffOn_atS hs) (hsm h) (hsm h') hz
  rw [h1, ← paraOp_covPath_eq n J c d hcd h hs hz, ← paraOp_covPath_eq n J c d hcd h' hs hz]
  ring

end Magnetic
