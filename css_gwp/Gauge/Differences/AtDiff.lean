module

public import css_gwp.Gauge.Differences.Basic
import css_gwp.Gauge.Differences.Duhamel
import css_gwp.Tension.TimeRegularity.Elec
import css_gwp.Paradifferential.Box.Slices
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import css_gwp.Gauge.GaugeTransform.Regular

/-!
# Proposition 7.6, (7.15): the difference of the time components `A_t`

In the caloric-temporal gauge `A_t(s) = ∫_s^S ∂^ℓF_{tℓ}(r) dr`; the estimate follows from (6.12)
by integration by parts and Schur's test.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

open GaugeDiff

variable {lam T S : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}

/-- The iterated spatial derivatives on the closed box. -/
private noncomputable def boxD_sp (T S : ℝ) : List (Fin 2) → (DSpace → ℝ) → DSpace → ℝ
  | [], f => f
  | j :: J, f => dBox T S (some (some j)) (boxD_sp T S J f)

private theorem smooth_boxD_sp (hT : 0 < T) (hS : 0 < S) {f : DSpace → ℝ}
    (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) (J : List (Fin 2)) :
    ContDiffOn ℝ ∞ (boxD_sp T S J f) (dboxClosed T S) := by
  induction J with
  | nil => exact hf
  | cons j J ih => exact contDiffOn_dBox hT hS ih _

private theorem iterD_slice_boxD_sp (hT : 0 < T) (hS : 0 < S) {f : DSpace → ℝ}
    (hf : ContDiffOn ℝ ∞ f (dboxClosed T S)) {s t : ℝ} (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T)
    (J : List (Fin 2)) :
    iterD e J (fun y => f (s, (t, y))) = fun y => boxD_sp T S J f (s, (t, y)) := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    funext x
    change fderiv ℝ (iterD e J fun y => f (s, (t, y))) x (e j) = _
    rw [ih, fderiv_slice_box (smooth_boxD_sp hT hS hf J) hs ht]
    rfl

/-- `∂_J` is additive under subtraction, for smooth functions on the plane. -/
private theorem iterD_sub_plane {f g : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (J : List (Fin 2)) :
    ContDiff ℝ ∞ (iterD e J f) ∧ ContDiff ℝ ∞ (iterD e J g) ∧
      iterD e J (fun x => f x - g x) = fun x => iterD e J f x - iterD e J g x := by
  induction J with
  | nil => exact ⟨hf, hg, rfl⟩
  | cons j J ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨(h1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
      (h2.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, funext fun x => ?_⟩
    change fderiv ℝ (iterD e J fun x => f x - g x) x (e j) =
      fderiv ℝ (iterD e J f) x (e j) - fderiv ℝ (iterD e J g) x (e j)
    rw [h3, fderiv_fun_sub (h1.differentiable (by simp) x) (h2.differentiable (by simp) x),
      sub_apply]

/-- `A_t(s) = ∫_s^S ∑_ℓ ∂_ℓ F_{tℓ}(r) dr`. -/
private theorem at_eq_integral (h : IsSmoothDP lam T S A φ X) (hS : 0 < S)
    (hA : IsCaloricTemporal T S A) {t : ℝ} (ht : t ∈ Ioo 0 T) {s : ℝ} (hs : s ∈ Icc 0 S)
    (x : Plane) :
    A (s, (t, x)) dt =
      ∫ r in s..S, ∑ l, dBox T S (some (some l)) (elecBox T S A l) (r, (t, x)) := by
  have hT : 0 < T := ht.1.trans ht.2
  have ht' := Ioo_subset_Icc_self ht
  set W : DSpace → ℝ := fun z => ∑ l, dBox T S (some (some l)) (elecBox T S A l) z with hW
  have hWc : ContinuousOn W (dboxClosed T S) := continuousOn_finsetSum _ fun l _ =>
    (contDiffOn_dBox hT hS (h.smooth_elecBox hT hS l) _).continuousOn
  have hmaps : MapsTo (fun r : ℝ => ((r, (t, x)) : DSpace)) (Icc s S) (dboxClosed T S) :=
    fun r hr => ⟨⟨hs.1.trans hr.1, hr.2⟩, ht', mem_univ x⟩
  have hc : ∀ f : DSpace → ℝ, ContinuousOn f (dboxClosed T S) →
      ContinuousOn (fun r => f (r, (t, x))) (Icc s S) := fun f hf =>
    hf.comp (continuous_id.prodMk continuous_const).continuousOn hmaps
  have hsmooth : ContDiffOn ℝ ∞ (connT A) (dboxClosed T S) := h.hinf_connT.1
  have hderiv : ∀ r ∈ Ioo s S, HasDerivAt (fun r => connT A (r, (t, x))) (-W (r, (t, x))) r := by
    intro r hr
    have hz : ((r, (t, x)) : DSpace) ∈ dbox T S := ⟨⟨hs.1.trans_lt hr.1, hr.2⟩, ht, mem_univ x⟩
    have hO := (isOpen_dbox T S).mem_nhds hz
    have hd : DifferentiableAt ℝ (connT A) (r, (t, x)) :=
      (hsmooth.contDiffAt (dboxClosed_mem_nhds hz)).differentiableAt (by simp)
    have h1 : HasDerivAt (fun r : ℝ => ((r, (t, x)) : DSpace)) ds r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r (t, x))
    have h2 := hd.hasFDerivAt.comp_hasDerivAt r h1
    have hg := (h.heat _ hz).gauge none
    have hds : (fun w : DSpace => A w ds) =ᶠ[𝓝 (r, (t, x))] fun _ => (0 : ℝ) := by
      filter_upwards [hO] with y hy using hA.caloric y (dbox_subset_closed T S hy)
    have h3 : curv A ds (dtx none) (r, (t, x)) = fderiv ℝ (connT A) (r, (t, x)) ds := by
      rw [curv_apply, hds.fderiv_eq, fderiv_fun_const]
      change _ - 0 = _
      rw [sub_zero]
      rfl
    have h4 : ∀ l : Fin 2, fderiv ℝ (curv A (dx l) (dtx none)) (r, (t, x)) (dx l) =
        -dBox T S (some (some l)) (elecBox T S A l) (r, (t, x)) := by
      intro l
      have he : curv A (dx l) (dtx none) =ᶠ[𝓝 (r, (t, x))] fun w => -elecBox T S A l w := by
        filter_upwards [hO] with y hy
        rw [curv_apply, elecBox, dBox_eq (some none) hy, dBox_eq (some (some l)) hy, neg_sub]
        rfl
      rw [he.fderiv_eq, fderiv_fun_neg, neg_apply, dBox_eq _ hz]
      rfl
    rw [h3] at hg
    simp only [h4, Finset.sum_neg_distrib] at hg
    rw [hg] at h2
    exact h2
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun r => connT A (r, (t, x))) (f' := fun r => -W (r, (t, x))) hs.2
    (hc _ hsmooth.continuousOn) hderiv ((hc W hWc).neg.intervalIntegrable_of_Icc hs.2)
  rw [intervalIntegral.integral_neg] at key
  have h0 : connT A (S, (t, x)) = 0 := hA.temporal t ht' x
  rw [h0, zero_sub, neg_inj] at key
  exact key.symm

/-- Integration by parts for `∫ ∂_ℓu ∂_mv`. -/
private theorem abs_integral_deriv_mul_le {u v : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (l m : Fin 2) (hu0 : MemLp u 2 volume)
    (hu1 : MemLp (iterD e [l] u) 2 volume) (hv1 : MemLp (iterD e [m] v) 2 volume)
    (hv2 : MemLp (iterD e [l, m] v) 2 volume) :
    ‖∫ x, iterD e [l] u x * iterD e [m] v x‖ₑ ≤
      eLpNorm u 2 volume * eLpNorm (iterD e [l, m] v) 2 volume := by
  have hvm : ContDiff ℝ ∞ (iterD e [m] v) :=
    (hv.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := u)
    (g := iterD e [m] v) (v := e l) (hu1.integrable_mul hv1) (hu0.integrable_mul hv2)
    (hu0.integrable_mul hv1) (fun x _ => hu.differentiable (by simp) x)
    (fun x _ => hvm.differentiable (by simp) x)
  change ‖∫ x, fderiv ℝ u x (e l) * iterD e [m] v x‖ₑ ≤ _
  rw [show ∫ x, fderiv ℝ u x (e l) * iterD e [m] v x =
      -∫ x, u x * fderiv ℝ (iterD e [m] v) x (e l) by rw [h, neg_neg], eNorm_neg]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have h' := eLpNorm_smul_le_mul_eLpNorm (μ := (volume : Measure Plane)) (p := 2) (q := 2)
    (r := 1) hu0.aestronglyMeasurable hv2.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm (by
    exact hu0.aestronglyMeasurable.smul hv2.aestronglyMeasurable)] at h'
  exact h'

/-- **Proposition 7.6, (7.15)** (`eq:At-diff`). -/
theorem at_diff {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (N M : ℕ) : ∃ K : ℝ≥0,
    ∀ (T : ℝ) (A A' : DConn) (φ φ' : DSpace → ℂ) (X X' : ℝ → ℝ → FEConfig) (t s s₀ : ℝ),
    IsSmoothDP lam T S A φ X → IsSmoothDP lam T S A' φ' X' →
    IsCaloricTemporal T S A → IsCaloricTemporal T S A' → t ∈ Ioo 0 T → s ∈ Icc 0 S →
    0 < s₀ → s₀ < S / 1000 →
    eLpNorm (fun x : Plane => A (s, (t, x)) dt - A' (s, (t, x)) dt) 2 volume ≤
      K * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) * (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) +
        distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t)
          (dslice φ' t)) := by
  obtain ⟨C0, h0⟩ := elec_diff hlam hS 0 N M
  obtain ⟨C2, h2⟩ := elec_diff hlam hS 2 N M
  refine ⟨C0 + C2, fun T A A' φ φ' X X' t s s₀ h h' hA hA' ht hs hs₀ hs₀S => ?_⟩
  have hT : 0 < T := ht.1.trans ht.2
  have ht' := Ioo_subset_Icc_self ht
  set D := distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t)
    (dslice φ' t) with hD
  set L := ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) with hL
  set E := ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + D with hE
  -- the estimate for positive heat-times
  have pos : ∀ s ∈ Ioc 0 S, eLpNorm (fun x : Plane => A (s, (t, x)) dt - A' (s, (t, x)) dt) 2
      volume ≤ (C0 + C2 : ℝ≥0) * L * E := by
    intro s hs
    have hsI : s ∈ Icc 0 S := ⟨hs.1.le, hs.2⟩
    set g : Fin 2 → DSpace → ℝ := fun l z => elecBox T S A l z - elecBox T S A' l z with hg
    have hgs : ∀ l, ContDiffOn ℝ ∞ (g l) (dboxClosed T S) := fun l =>
      (h.smooth_elecBox hT hS l).sub (h'.smooth_elecBox hT hS l)
    set c : ℝ → ℝ := fun r => max 0 (min r S) with hc
    have hcc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
    have hcI : ∀ r, c r ∈ Icc 0 S := fun r => ⟨le_max_left _ _, max_le hS.le (min_le_right _ _)⟩
    have hcr : ∀ r ∈ Icc 0 S, c r = r := fun r hr => by
      rw [hc]; simp only [min_eq_left hr.2, max_eq_right hr.1]
    set U : List (Fin 2) → Fin 2 → ℝ → Plane → ℝ :=
      fun J l r x => boxD_sp T S J (g l) (c r, (t, x)) with hU
    have hUc : ∀ J l, Continuous (Function.uncurry (U J l)) := fun J l =>
      (smooth_boxD_sp hT hS (hgs l) J).continuousOn.comp_continuous
        ((hcc.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd))
        fun p => ⟨hcI p.1, ht', mem_univ _⟩
    have hUs : ∀ J l r, Continuous (U J l r) := fun J l r =>
      (hUc J l).comp (continuous_const.prodMk continuous_id)
    have hUD : ∀ J l r, U J l r = iterD e J (U [] l r) := fun J l r =>
      (iterD_slice_boxD_sp hT hS (hgs l) (hcI r) ht' J).symm
    have hUsm : ∀ l r, ContDiff ℝ ∞ (U [] l r) := fun l r =>
      contDiff_slice_box (hgs l) (hcI r) ht'
    have hUel : ∀ l, ∀ r ∈ Icc 0 S, U [] l r = fun x => A.elec t r l x - A'.elec t r l x := by
      intro l r hr
      funext x
      change elecBox T S A l (c r, (t, x)) - elecBox T S A' l (c r, (t, x)) = _
      rw [hcr r hr, h.elec_eq hr ht, h'.elec_eq hr ht]
    set a : ℝ → ℕ → ℝ≥0∞ := fun r n => ∑ l, ∑ J : Fin n → Fin 2,
      eLpNorm (U (List.ofFn J) l r) 2 volume with ha
    have hUm : ∀ J l, Measurable fun r => eLpNorm (U J l r) 2 volume := by
      intro J l
      have e1 : (fun r => eLpNorm (U J l r) 2 volume) =
          fun r => (∫⁻ x, ‖U J l r x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
        funext r
        have h := eLpNorm_nnreal_eq_lintegral (f := U J l r) (μ := volume) (p := 2) two_ne_zero
          (hUs J l r).aestronglyMeasurable
        simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] using h
      rw [e1]
      exact (Measurable.lintegral_prod_right' (ν := (volume : Measure Plane))
        (f := fun p : ℝ × Plane => ‖U J l p.1 p.2‖ₑ ^ 2)
        ((hUc J l).eNorm.measurable.pow_const 2)).pow_const _
    have ham : ∀ n, Measurable fun r => a r n := fun n =>
      Finset.measurable_sum _ fun l _ => Finset.measurable_sum _ fun J _ => hUm _ l
    have hag : ∀ r ∈ Icc 0 S, ∀ n,
        a r n = ∑ l, gradNorm n 2 (fun x => A.elec t r l x - A'.elec t r l x) := by
      intro r hr n
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun J _ => ?_
      rw [hUD, hUel l r hr]
    -- uniform bounds on `[s, S]`
    have hfin : ∀ J : List (Fin 2), J.length ≤ 2 → ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ r ∈ Icc s S, ∀ l,
        eLpNorm (U J l r) 2 volume ≤ B := by
      intro J _
      obtain ⟨B1, hB1, b1⟩ := exists_gradNorm_elec_le hlam hS h J.length hs.1
      obtain ⟨B2, hB2, b2⟩ := exists_gradNorm_elec_le hlam hS h' J.length hs.1
      refine ⟨B1 + B2, ENNReal.add_ne_top.2 ⟨hB1, hB2⟩, fun r hr l => ?_⟩
      have hr' : r ∈ Icc 0 S := ⟨hs.1.le.trans hr.1, hr.2⟩
      have hsm := contDiff_elec h hT hS ht hr' l
      have hsm' := contDiff_elec h' hT hS ht hr' l
      have hmem : ∀ f : Plane → ℝ, eLpNorm (iterD e J f) 2 volume ≤ gradNorm J.length 2 f := by
        intro f
        have h3 := Finset.single_le_sum (f := fun K : Fin J.length → Fin 2 =>
          eLpNorm (iterD e (List.ofFn K) f) 2 volume) (fun _ _ => zero_le)
          (Finset.mem_univ J.get)
        rwa [List.ofFn_get] at h3
      have h4 : U J l r = fun x => boxD_sp T S J (elecBox T S A l) (r, (t, x)) -
          boxD_sp T S J (elecBox T S A' l) (r, (t, x)) := by
        have e1 : (fun x => A.elec t r l x) = fun x => elecBox T S A l (r, (t, x)) :=
          funext fun x => h.elec_eq hr' ht l x
        have e2 : (fun x => A'.elec t r l x) = fun x => elecBox T S A' l (r, (t, x)) :=
          funext fun x => h'.elec_eq hr' ht l x
        rw [hUD, hUel l r hr']
        funext x
        have s1 := congrFun (iterD_slice_boxD_sp hT hS (h.smooth_elecBox hT hS l) hr' ht' J) x
        have s2 := congrFun (iterD_slice_boxD_sp hT hS (h'.smooth_elecBox hT hS l) hr' ht' J) x
        rw [congrFun (iterD_sub_plane hsm hsm' J).2.2 x, ← s1, ← s2, ← e1, ← e2]
      have m1 : eLpNorm (fun x => boxD_sp T S J (elecBox T S A l) (r, (t, x))) 2 volume ≤ B1 := by
        rw [← iterD_slice_boxD_sp hT hS (h.smooth_elecBox hT hS l) hr' ht']
        have e1 : (fun x => elecBox T S A l (r, (t, x))) = fun x => A.elec t r l x :=
          funext fun x => (h.elec_eq hr' ht l x).symm
        rw [e1]
        exact (hmem _).trans (b1 t ht r hr l)
      have m2 : eLpNorm (fun x => boxD_sp T S J (elecBox T S A' l) (r, (t, x))) 2 volume ≤ B2 := by
        rw [← iterD_slice_boxD_sp hT hS (h'.smooth_elecBox hT hS l) hr' ht']
        have e1 : (fun x => elecBox T S A' l (r, (t, x))) = fun x => A'.elec t r l x :=
          funext fun x => (h'.elec_eq hr' ht l x).symm
        rw [e1]
        exact (hmem _).trans (b2 t ht r hr l)
      rw [h4]
      exact (eLpNorm_sub_le one_le_two).trans (add_le_add m1 m2)
    have hmemU : ∀ J : List (Fin 2), J.length ≤ 2 → ∀ r ∈ Icc s S, ∀ l,
        MemLp (U J l r) 2 volume := by
      intro J hJ r hr l
      obtain ⟨B, hB, b⟩ := hfin J hJ
      unfold MemLp
      rw [inhmgELpNorm_eq_eLpNorm one_le_two]
      exact (b r hr l).trans_lt hB.lt_top
    set w : ℝ → Plane → ℝ := fun r x => ∑ l, U [l] l r x with hw
    have hwc : Continuous (Function.uncurry w) := continuous_finsetSum _ fun l _ => hUc [l] l
    choose B hB b using fun l : Fin 2 => hfin [l] (by simp)
    have hwM : ∀ r ∈ Ioo s S, eLpNorm (w r) 2 volume ≤ ∑ l, B l := by
      intro r hr
      have e1 : w r = ∑ l, U [l] l r := by funext x; simp [hw]
      rw [e1]
      exact (eLpNorm_sum_le one_le_two).trans
        (Finset.sum_le_sum fun l _ => b l r (Ioo_subset_Icc_self hr) l)
    have hcorr : ∀ r ∈ Ioo s S, ∀ r' ∈ Ioo s S, r < r' →
        ‖∫ x, w r x * w r' x‖ₑ ≤ a r 0 * a r' 2 := by
      intro r hr r' hr' _
      have hr1 := Ioo_subset_Icc_self hr
      have hr2 := Ioo_subset_Icc_self hr'
      have hint : ∀ l m, Integrable fun x => U [l] l r x * U [m] m r' x := fun l m =>
        (hmemU [l] (by simp) r hr1 l).integrable_mul (hmemU [m] (by simp) r' hr2 m)
      have e1 : ∫ x, w r x * w r' x = ∑ l, ∑ m, ∫ x, U [l] l r x * U [m] m r' x := by
        simp only [hw, Finset.sum_mul_sum]
        rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ => hint l m]
        exact Finset.sum_congr rfl fun l _ => integral_finsetSum _ fun m _ => hint l m
      have hpair : ∀ l m, ‖∫ x, U [l] l r x * U [m] m r' x‖ₑ ≤
          eLpNorm (U [] l r) 2 volume * eLpNorm (U [l, m] m r') 2 volume := by
        intro l m
        rw [hUD [l] l r, hUD [m] m r', hUD [l, m] m r']
        exact abs_integral_deriv_mul_le (hUsm l r) (hUsm m r') l m
          (hmemU [] (by simp) r hr1 l) (hUD [l] l r ▸ hmemU [l] (by simp) r hr1 l)
          (hUD [m] m r' ▸ hmemU [m] (by simp) r' hr2 m)
          (hUD [l, m] m r' ▸ hmemU [l, m] (by simp) r' hr2 m)
      have ha0 : a r 0 = ∑ l, eLpNorm (U [] l r) 2 volume := by
        refine Finset.sum_congr rfl fun l _ => ?_
        simp
      have ha2 : ∀ l, ∑ m, eLpNorm (U [l, m] m r') 2 volume ≤ a r' 2 := by
        intro l
        refine Finset.sum_le_sum fun m _ => ?_
        have h3 := Finset.single_le_sum (f := fun J : Fin 2 → Fin 2 =>
          eLpNorm (U (List.ofFn J) m r') 2 volume) (a := ![l, m]) (fun _ _ => zero_le)
          (Finset.mem_univ ![l, m])
        have e2 : List.ofFn ![l, m] = [l, m] := by simp [List.ofFn_succ]
        rwa [e2] at h3
      rw [e1, ha0, Finset.sum_mul]
      refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      refine (eNorm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ => hpair l m).trans ?_)
      rw [← Finset.mul_sum]
      exact mul_le_mul_right (ha2 l) _
    have key := sq_eLpNorm_integral_le_scaleNorm hs.1 hs.2 hwc
      (ENNReal.sum_ne_top.2 fun l _ => hB l) hwM (ham 0) (ham 2) hcorr
    have e0 : (fun x : Plane => A (s, (t, x)) dt - A' (s, (t, x)) dt) =
        fun x => ∫ r in s..S, w r x := by
      funext x
      have hi : ∀ {B : DConn} {ψ : DSpace → ℂ} {Y : ℝ → ℝ → FEConfig},
          IsSmoothDP lam T S B ψ Y → IntervalIntegrable
            (fun r => ∑ l, dBox T S (some (some l)) (elecBox T S B l) (r, (t, x))) volume s S := by
        intro B ψ Y hB
        refine ContinuousOn.intervalIntegrable_of_Icc hs.2 ?_
        refine continuousOn_finsetSum _ fun l _ => ?_
        exact (contDiffOn_dBox hT hS (hB.smooth_elecBox hT hS l) _).continuousOn.comp
          (continuous_id.prodMk continuous_const).continuousOn
          fun r hr => ⟨⟨hs.1.le.trans hr.1, hr.2⟩, ht', mem_univ x⟩
      rw [at_eq_integral h hS hA ht hsI, at_eq_integral h' hS hA' ht hsI,
        ← intervalIntegral.integral_sub (hi h) (hi h')]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hs.2] at hr
      have hr' : r ∈ Icc 0 S := ⟨hs.1.le.trans hr.1, hr.2⟩
      simp only [hw, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hUD [l] l r]
      change _ = fderiv ℝ (U [] l r) x (e l)
      have e1 : U [] l r = fun y => elecBox T S A l (r, (t, y)) - elecBox T S A' l (r, (t, y)) := by
        funext y
        change g l (c r, (t, y)) = _
        rw [hcr r hr']
      have hd : ∀ {B : DConn} {ψ : DSpace → ℂ} {Y : ℝ → ℝ → FEConfig},
          IsSmoothDP lam T S B ψ Y →
          DifferentiableAt ℝ (fun y => elecBox T S B l (r, (t, y))) x := fun hB =>
        (contDiff_slice_box (hB.smooth_elecBox hT hS l) hr' ht').differentiable (by simp) x
      rw [e1, fderiv_fun_sub (hd h) (hd h'), sub_apply,
        fderiv_slice_box (h.smooth_elecBox hT hS l) hr' ht',
        fderiv_slice_box (h'.smooth_elecBox hT hS l) hr' ht']
    -- the two norms in `ds/s`
    have hn : ∀ (n : ℕ) (β : ℝ), β = (1 + (n : ℝ)) / 2 →
        scaleNorm (Ioo 0 S) 2 (fun r => ENNReal.ofReal (r ^ β) * a r n) =
        scaleNorm (Ioo 0 S) 2 (fun r => ENNReal.ofReal (r ^ ((1 + (n : ℝ)) / 2)) *
          ∑ l, gradNorm n 2 (fun x => A.elec t r l x - A'.elec t r l x)) := by
      intro n β hβ
      refine scaleNorm_Ioo_congr fun r hr => ?_
      simp only [hβ, hag r (Ioo_subset_Icc_self hr) n]
    have b0 := h0 T A A' φ φ' X X' t s₀ h h' hA.caloric hA'.caloric ht hs₀ hs₀S
    have b2 := h2 T A A' φ φ' X X' t s₀ h h' hA.caloric hA'.caloric ht hs₀ hs₀S
    rw [← hn 0 (1 / 2) (by norm_num)] at b0
    rw [← hn 2 (3 / 2) (by norm_num)] at b2
    rw [e0]
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (key.trans ?_)
    refine (mul_le_mul' (mul_le_mul_right b0 _) b2).trans ?_
    have hC : (4 : ℝ≥0) * C0 * C2 ≤ (C0 + C2) ^ 2 := by
      rw [← NNReal.coe_le_coe]
      push_cast
      nlinarith only [sq_nonneg ((C0 : ℝ) - C2)]
    have hC' : (4 : ℝ≥0∞) * C0 * C2 ≤ ((C0 + C2 : ℝ≥0) : ℝ≥0∞) ^ 2 := by exact_mod_cast hC
    calc 4 * (C0 * L * E) * (C2 * L * E) = (4 * C0 * C2) * (L * E) ^ 2 := by ring
      _ ≤ ((C0 + C2 : ℝ≥0) : ℝ≥0∞) ^ 2 * (L * E) ^ 2 := mul_le_mul_left hC' _
      _ = (((C0 + C2 : ℝ≥0) : ℝ≥0∞) * L * E) ^ 2 := by ring
  rcases hs.1.eq_or_lt with rfl | hspos
  swap
  · exact pos s ⟨hspos, hs.2⟩
  set u : ℕ → ℝ := fun n => S / (n + 2) with hu
  have humem : ∀ n, u n ∈ Ioc 0 S := fun n => by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact ⟨div_pos hS (by positivity), div_le_self hS.le (by linarith)⟩
  have hu0 : Tendsto u atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hsm : ∀ {B : DConn} {ψ : DSpace → ℂ} {Y : ℝ → ℝ → FEConfig},
      IsSmoothDP lam T S B ψ Y → ∀ r ∈ Icc 0 S, Continuous fun x : Plane => B (r, (t, x)) dt :=
    fun hB r hr => (contDiff_slice_box hB.hinf_connT.1 hr ht').continuous
  have hlim : ∀ {B : DConn} {ψ : DSpace → ℂ} {Y : ℝ → ℝ → FEConfig},
      IsSmoothDP lam T S B ψ Y → ∀ x : Plane,
      Tendsto (fun n => B (u n, (t, x)) dt) atTop (𝓝 (B (0, (t, x)) dt)) := by
    intro B ψ Y hB x
    have h1 : ContinuousOn (fun r : ℝ => connT B (r, (t, x))) (Icc 0 S) :=
      hB.hinf_connT.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun r hr => ⟨hr, ht', mem_univ x⟩
    refine (h1 0 ⟨le_rfl, hS.le⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hu0, ?_⟩)
    exact Eventually.of_forall fun n => Ioc_subset_Icc_self (humem n)
  have h00 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  refine le_trans (Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2)
    (f := fun n (x : Plane) => A (u n, (t, x)) dt - A' (u n, (t, x)) dt)
    (fun n => ((hsm h _ (Ioc_subset_Icc_self (humem n))).sub
      (hsm h' _ (Ioc_subset_Icc_self (humem n)))).aestronglyMeasurable)
    (fun x => A (0, (t, x)) dt - A' (0, (t, x)) dt)
    ((hsm h 0 h00).sub (hsm h' 0 h00)).aestronglyMeasurable
    (Eventually.of_forall fun x => (hlim h x).sub (hlim h' x))) ?_
  exact liminf_le_of_frequently_le' (Frequently.of_forall fun n => pos (u n) (humem n))

end Magnetic
