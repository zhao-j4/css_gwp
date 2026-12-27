module

public import css_gwp.Paradifferential.HeatBox.Energy
import css_gwp.Magnetic.Covariant.IterD

/-!
# The heat equation with zero data on paths (auxiliary file for `HeatBox`)

Existence of solutions of `∂_s w = Δw + f`, `w(0) = 0`, in `C^∞([0, S]; H^∞)`, commutation of
`∂_s` with the spatial derivatives, the estimate of all derivatives of the solution in terms of the
source, and Taylor estimates in `L²` for paths.
-/

open MeasureTheory Set Filter Topology Magnetic.LinEvo
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.HeatBox

variable {S : ℝ}

/-! ### Commutation of the derivatives -/

/-- `∂_s ∂_j = ∂_j ∂_s` on the open slab. -/
lemma fderiv_sderiv {u : HPlane → ℂ} (hu : ContDiffOn ℝ ∞ u (slab S)) (j : Fin 2) {z : HPlane}
    (hz : z ∈ slab S) :
    fderiv ℝ (sderiv j u) z es = sderiv j (fun y => fderiv ℝ u y es) z := by
  have hO := isOpen_slab_path S
  have hsm : ContDiffAt ℝ ∞ u z := hu.contDiffAt (hO.mem_nhds hz)
  have h1 : sderiv j u =ᶠ[𝓝 z] fun y => fderiv ℝ u y (ex j) := by
    filter_upwards [hO.mem_nhds hz] with y hy
    exact fderiv_slice ((hu.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)) (e j)
  have hd : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hsm.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero
  have h2 : ∀ v w : HPlane,
      fderiv ℝ (fun y => fderiv ℝ u y v) z w = fderiv ℝ (fderiv ℝ u) z w v := fun v w => by
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  have h3 : sderiv j (fun y => fderiv ℝ u y es) z = fderiv ℝ (fun y => fderiv ℝ u y es) z (ex j) :=
    fderiv_slice (f := fun y => fderiv ℝ u y es) (s := z.1) (x := z.2)
      (hd.clm_apply (differentiableAt_const es)) (e j)
  have hsymm : IsSymmSndFDerivAt ℝ u z :=
    hsm.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]
                              exact WithTop.coe_le_coe.2 le_top)
  rw [h1.fderiv_eq, h3, h2, h2]
  exact hsymm es (ex j)

/-- `∂_s ∂_J = ∂_J ∂_s` for paths, up to the end points. -/
lemma tderiv_iterSD (hS : 0 < S) {u : HPlane → ℂ} (hu : HinfPath S u) (J : List (Fin 2)) :
    EqOn (tderiv S (iterSD J u)) (iterSD J (tderiv S u)) (Icc 0 S ×ˢ univ) := by
  have hopen : EqOn (tderiv S (iterSD J u)) (iterSD J (tderiv S u)) (slab S) := by
    induction J with
    | nil => exact fun _ _ => rfl
    | cons j J ih =>
      intro z hz
      have hJ := hu.iterSD hS J
      change tderiv S (sderiv j (iterSD J u)) z = sderiv j (iterSD J (tderiv S u)) z
      rw [tderiv_eq (hJ.sderiv hS j).1 z hz,
        fderiv_sderiv (hJ.1.mono (slab_subset_closed _)) j hz]
      have h : (fun y => fderiv ℝ (iterSD J u) (z.1, y) es) =
          fun y => iterSD J (tderiv S u) (z.1, y) := by
        funext y
        have hy : (z.1, y) ∈ slab S := ⟨hz.1, mem_univ y⟩
        rw [← tderiv_eq hJ.1 _ hy, ih hy]
      unfold sderiv
      rw [h]
  have hcl : (Icc 0 S ×ˢ univ : Set HPlane) ⊆ closure (slab S) := by
    change _ ⊆ closure (Ioo 0 S ×ˢ (univ : Set Plane))
    rw [closure_prod_eq, closure_Ioo hS.ne, closure_univ]
  exact hopen.of_subset_closure ((hu.iterSD hS J).tderiv hS).1.continuousOn
    ((hu.tderiv hS).iterSD hS J).1.continuousOn (slab_subset_closed S) hcl

/-! ### The equation with zero data -/

/-- `w ∈ C^∞([0, S]; H^∞)` solves `∂_s w = Δw + f`, `w(0) = 0`. -/
structure IsSol (S : ℝ) (f w : HPlane → ℂ) : Prop where
  source : HinfPath S f
  path : HinfPath S w
  zero : ∀ x, w (0, x) = 0
  eq : ∀ z ∈ slab S, fderiv ℝ w z es = lap ex w z + f z

/-- The zero function is in `H^∞`. -/
lemma hinf_zero : Hinf (fun _ : Plane => (0 : ℂ)) := by
  have : ∀ J : List (Fin 2), iterD e J (fun _ : Plane => (0 : ℂ)) = fun _ => 0 := by
    intro J
    induction J with
    | nil => rfl
    | cons j J ih =>
      funext x
      change fderiv ℝ (iterD e J fun _ : Plane => (0 : ℂ)) x (e j) = 0
      rw [ih]
      simp
  exact ⟨contDiff_const, fun J => by rw [this]; exact MemLp.zero⟩

/-- The zero path. -/
lemma hinfPath_zero : HinfPath S fun _ : HPlane => (0 : ℂ) := hinfPath_space hinf_zero

/-- The equation has a solution for every source in `C^∞([0, S]; H^∞)`. -/
lemma exists_isSol (hS : 0 < S) {f : HPlane → ℂ} (hf : HinfPath S f) : ∃ w, IsSol S f w := by
  have h0 : CbPath S fun _ : HPlane => (0 : ℂ) := HinfPath.cb hS hinfPath_zero
  have h0r : ∀ k : Fin 2, CbPath S ((fun _ _ => 0 : Pot) k) := fun _ => by
    have h1 : HinfPath S fun _ : HPlane => (0 : ℂ) := hinfPath_zero
    exact HinfPath.cb hS (h1.clm Complex.reCLM)
  obtain ⟨u, hu, hi, heq⟩ := exists_linear_evolution hS (κ := 1) (by simp) (b := fun _ _ => 0)
    h0r (c := fun _ => 0) h0 hf hinf_zero
  exact ⟨u, hf, hu, hi, fun z hz => by rw [heq z hz]; simp⟩

/-- The Laplacian on the slab is the Laplacian of the slices. -/
lemma lap_slice {u : HPlane → ℂ} (hu : ContDiffOn ℝ ∞ u (slab S)) {r : ℝ} (hr : r ∈ Ioo 0 S)
    (x : Plane) : lap ex u (r, x) =
      pd 0 (pd 0 fun y => u (r, y)) x + pd 1 (pd 1 fun y => u (r, y)) x := by
  have a : ∀ j : Fin 2, iterD ex [j, j] u (r, x) = pd j (pd j fun y => u (r, y)) x :=
    fun j => by rw [iterD_slice hu hr]; rfl
  rw [← a 0, ← a 1]
  exact Fin.sum_univ_two _

/-- The equation in terms of the slices. -/
lemma IsSol.tderiv_eq_slice (hS : 0 < S) {f w : HPlane → ℂ} (h : IsSol S f w) {r : ℝ}
    (hr : r ∈ Ioo 0 S) : (fun x => tderiv S w (r, x)) = fun x =>
      (pd 0 (pd 0 fun y => w (r, y)) x + pd 1 (pd 1 fun y => w (r, y)) x) + f (r, x) := by
  funext x
  have hz : (r, x) ∈ slab S := ⟨hr, mem_univ x⟩
  have := hS
  rw [Magnetic.tderiv_eq h.path.1 _ hz, h.eq _ hz,
    lap_slice (h.path.1.mono (slab_subset_closed _)) hr]

/-- The derivatives `∂_J` commute with the equation. -/
lemma IsSol.iterSD (hS : 0 < S) {f w : HPlane → ℂ} (h : IsSol S f w) (J : List (Fin 2)) :
    IsSol S (Magnetic.iterSD J f) (Magnetic.iterSD J w) := by
  have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  refine ⟨h.source.iterSD hS J, h.path.iterSD hS J, fun x => ?_, fun z hz => ?_⟩
  · have e1 : (fun y => w (0, y)) = fun _ => (0 : ℂ) := funext h.zero
    have e2 : iterD e J (fun _ : Plane => (0 : ℂ)) x = 0 := by
      have : ∀ K : List (Fin 2), iterD e K (fun _ : Plane => (0 : ℂ)) = fun _ => 0 := by
        intro K
        induction K with
        | nil => rfl
        | cons k K ih =>
          funext y
          change fderiv ℝ (iterD e K fun _ : Plane => (0 : ℂ)) y (e k) = 0
          rw [ih]
          simp
      rw [this]
    rw [← e1, iterD_slice_eq_iterSD] at e2
    exact e2
  · obtain ⟨r, x⟩ := z
    have hr : r ∈ Ioo 0 S := hz.1
    have hw := h.path.slice hS r (Ioo_subset_Icc_self hr)
    have hf := h.source.slice hS r (Ioo_subset_Icc_self hr)
    have d : ∀ j, Hinf (pd j (pd j fun y => w (r, y))) := fun j => hinf_pd (hinf_pd hw j) j
    have hcomm : ∀ j, iterD e J (pd j (pd j fun y => w (r, y))) =
        pd j (pd j (iterD e J fun y => w (r, y))) := fun j => by
      rw [iterD_pd (hinf_pd hw j).1, iterD_pd hw.1]
    rw [← Magnetic.tderiv_eq (h.path.iterSD hS J).1 _ hz,
      tderiv_iterSD hS h.path J ⟨Ioo_subset_Icc_self hr, mem_univ x⟩,
      lap_slice ((h.path.iterSD hS J).1.mono (slab_subset_closed _)) hr]
    have e1 := congrFun (iterD_slice_eq_iterSD J (tderiv S w) r) x
    have e2 := iterD_slice_eq_iterSD J w r
    have e3 := congrFun (iterD_slice_eq_iterSD J f r) x
    rw [← e1, ← e2, ← e3, h.tderiv_eq_slice hS hr, iterD_fun_add ((d 0).1.add (d 1).1) hf.1,
      iterD_fun_add (d 0).1 (d 1).1, hcomm, hcomm]

/-- Differences of solutions. -/
lemma IsSol.sub (hS : 0 < S) {f g v w : HPlane → ℂ} (hv : IsSol S f v) (hw : IsSol S g w) :
    IsSol S (fun z => f z - g z) (fun z => v z - w z) := by
  refine ⟨hv.source.sub hw.source, hv.path.sub hw.path, fun x => by simp [hv.zero, hw.zero],
    fun z hz => ?_⟩
  obtain ⟨r, x⟩ := z
  have hr : r ∈ Ioo 0 S := hz.1
  have hrc := Ioo_subset_Icc_self hr
  have hO := isOpen_slab_path S
  have d : ∀ {u : HPlane → ℂ}, HinfPath S u → DifferentiableAt ℝ u (r, x) := fun hu =>
    ((hu.1.mono (slab_subset_closed _)).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have sv := hv.path.slice hS r hrc
  have sw := hw.path.slice hS r hrc
  rw [fderiv_fun_sub (d hv.path) (d hw.path), _root_.sub_apply, hv.eq _ hz, hw.eq _ hz,
    lap_slice ((hv.path.sub hw.path).1.mono (slab_subset_closed _)) hr,
    lap_slice (hv.path.1.mono (slab_subset_closed _)) hr,
    lap_slice (hw.path.1.mono (slab_subset_closed _)) hr]
  simp only [pd_sub sv.1 sw.1, pd_sub (contDiff_pd sv.1 _) (contDiff_pd sw.1 _)]
  ring

/-- Real multiples of solutions. -/
lemma IsSol.smul (hS : 0 < S) {f v : HPlane → ℂ} (hv : IsSol S f v) (c : ℝ) :
    IsSol S (fun z => c • f z) (fun z => c • v z) := by
  set L : ℂ →L[ℝ] ℂ := c • ContinuousLinearMap.id ℝ ℂ with hL
  have hf : HinfPath S fun z => c • f z := hv.source.clm L
  have hw : HinfPath S fun z => c • v z := hv.path.clm L
  refine ⟨hf, hw, fun x => by simp [hv.zero], fun z hz => ?_⟩
  obtain ⟨r, x⟩ := z
  have hr : r ∈ Ioo 0 S := hz.1
  have sv := hv.path.slice hS r (Ioo_subset_Icc_self hr)
  have d : DifferentiableAt ℝ v (r, x) :=
    ((hv.path.1.mono (slab_subset_closed _)).contDiffAt
      ((isOpen_slab_path S).mem_nhds hz)).differentiableAt (by simp)
  have hpd : ∀ {u : Plane → ℂ}, ContDiff ℝ ∞ u → ∀ j, pd j (fun y => c • u y) =
      fun y => c • pd j u y := fun hu j => by
    funext y
    unfold pd
    rw [fderiv_fun_const_smul (differentiable_of_smooth hu y)]
    rfl
  rw [fderiv_fun_const_smul d, _root_.smul_apply, hv.eq _ hz,
    lap_slice (hw.1.mono (slab_subset_closed _)) hr,
    lap_slice (hv.path.1.mono (slab_subset_closed _)) hr]
  simp only [hpd sv.1, hpd (contDiff_pd sv.1 _), smul_add]

/-! ### Estimates -/

/-- The energy estimate for `∂_J w`: no loss of derivatives. -/
lemma IsSol.nrm_le (hS : 0 < S) {f w : HPlane → ℂ} (h : IsSol S f w) (J : List (Fin 2)) {M : ℝ}
    (hM : ∀ r ∈ Icc 0 S, nrm (iterD e J fun x => f (r, x)) ≤ M) :
    ∀ s ∈ Icc 0 S, nrm (iterD e J fun x => w (s, x)) ≤ √(Real.exp S * S) * M := by
  intro s hs
  have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have hM0 : 0 ≤ M := (nrm_nonneg _).trans (hM 0 h0)
  have hJ := h.iterSD hS J
  have hE := path_energy (p := fun _ _ => 0) hS hJ.path hJ.source (fun _ => hinfPath_zero) hJ.zero
    (fun z hz => by rw [hJ.eq z hz]; simp) s hs
  have hI : ∫ r in (0 : ℝ)..s, src (fun _ _ => 0) (Magnetic.iterSD J f) r ≤ S * M ^ 2 := by
    have hc : ContinuousOn (src (fun _ _ => 0) (Magnetic.iterSD J f)) (Icc 0 S) :=
      continuousOn_src hS (fun _ => hinfPath_zero) hJ.source
    refine (intervalIntegral.integral_mono_on hs.1
      (hc.mono (uIcc_subset_Icc h0 hs)).intervalIntegrable
      (intervalIntegrable_const (c := M ^ 2)) fun r hr => ?_).trans ?_
    · have h1 := hM r ⟨hr.1, hr.2.trans hs.2⟩
      rw [iterD_slice_eq_iterSD] at h1
      have h2 : nrm (fun _ : Plane => (0 : ℂ)) = 0 := by simp [nrm]
      simp only [src, h2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      exact pow_le_pow_left₀ (nrm_nonneg _) h1 2
    · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right hs.2 (sq_nonneg _)
  rw [iterD_slice_eq_iterSD]
  have h3 := hE.trans (mul_le_mul_of_nonneg_left hI (Real.exp_pos S).le)
  have h4 : (√(Real.exp S * S) * M) ^ 2 = Real.exp S * (S * M ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (Real.exp_pos S).le hS.le)]
    ring
  rw [← h4] at h3
  exact (pow_le_pow_iff_left₀ (nrm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hM0)
    two_ne_zero).1 h3

/-- The pointwise bound of `∂_J w` in terms of the source. -/
lemma exists_norm_le (hS : 0 < S) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (f w : HPlane → ℂ), IsSol S f w →
    ∀ (J : List (Fin 2)) (M : ℝ), (∀ K ∈ words 2, ∀ r ∈ Icc 0 S,
      nrm (iterD e (K ++ J) fun x => f (r, x)) ≤ M) →
    ∀ s ∈ Icc 0 S, ∀ x, ‖Magnetic.iterSD J w (s, x)‖ ≤ B * M := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_wsum
  refine ⟨C * ((words 2).card * √(Real.exp S * S)), by positivity,
    fun f w h J M hM s hs x => ?_⟩
  have hw : Hinf (iterD e J fun x => w (s, x)) := hinf_iterD (h.path.slice hS s hs) J
  have h1 : wsum 2 (iterD e J fun x => w (s, x)) ≤ (words 2).card * (√(Real.exp S * S) * M) := by
    unfold wsum
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun K hK => ?_
    rw [← iterD_append]
    exact h.nrm_le hS (K ++ J) (hM K hK) s hs
  have h2 := (hC _ hw x).trans (mul_le_mul_of_nonneg_left h1 hC0)
  rw [iterD_slice_eq_iterSD] at h2
  exact h2.trans_eq (by ring)

/-! ### Taylor estimates in `L²` -/

/-- Lipschitz bound in `L²` with an explicit constant. -/
lemma nrm_sub_le (hS : 0 < S) {v : HPlane → ℂ} (hv : HinfPath S v) {B : ℝ}
    (hB : ∀ r ∈ Icc 0 S, nrm (fun x => tderiv S v (r, x)) ≤ B) {a b : ℝ} (ha : a ∈ Icc 0 S)
    (hb : b ∈ Icc 0 S) : nrm (fun x => v (b, x) - v (a, x)) ≤ B * |b - a| := by
  have hg := hv.tderiv hS
  have hB0 : 0 ≤ B := (nrm_nonneg _).trans (hB a ha)
  wlog hab : a ≤ b generalizing a b
  · have h := this hb ha (le_of_not_ge hab)
    rw [abs_sub_comm] at h
    refine le_of_eq_of_le ?_ h
    exact congrArg ENNReal.toReal
      (eLpNorm_sub_comm (fun x => v (b, x)) (fun x => v (a, x)) 2 volume)
  rw [abs_of_nonneg (sub_nonneg.2 hab)]
  have h := eLpNorm_two_le_of_le_lintegral (h := Magnetic.tderiv S v) (M := ENNReal.ofReal B)
    (k := fun x => v (b, x) - v (a, x))
    (hg.1.continuousOn.mono (prod_mono (Icc_subset_Icc ha.1 hb.2) Subset.rfl))
    ((hv.continuous_slice hb).sub (hv.continuous_slice ha)).aestronglyMeasurable
    (hv.enorm_sub_le_lintegral hS ha hb hab) fun r hr => by
      have hr' : r ∈ Icc 0 S := ⟨ha.1.trans hr.1.le, hr.2.le.trans hb.2⟩
      rw [← ENNReal.ofReal_toReal (hinf_memLp (hg.slice hS r hr')).eLpNorm_ne_top]
      exact ENNReal.ofReal_le_ofReal (hB r hr')
  rw [← ENNReal.ofReal_mul hB0] at h
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hB0 (sub_nonneg.2 hab)) h

/-- The second order Taylor estimate in `L²`. -/
lemma nrm_taylor_le (hS : 0 < S) {v : HPlane → ℂ} (hv : HinfPath S v) {B : ℝ}
    (hB : ∀ r ∈ Icc 0 S, nrm (fun x => tderiv S (tderiv S v) (r, x)) ≤ B) {a b : ℝ}
    (ha : a ∈ Icc 0 S) (hb : b ∈ Icc 0 S) :
    nrm (fun x => v (b, x) - v (a, x) - (b - a) • tderiv S v (a, x)) ≤ B * |b - a| ^ 2 := by
  have hg := hv.tderiv hS
  have hB0 : 0 ≤ B := (nrm_nonneg _).trans (hB a ha)
  set c := min a b with hc
  set d := max a b with hd
  have hcd : d - c = |b - a| := by rw [hc, hd, max_sub_min_eq_abs]
  have hsub : Icc c d ⊆ Icc 0 S := Icc_subset_Icc (le_min ha.1 hb.1) (max_le ha.2 hb.2)
  set w : HPlane → ℂ := fun z => tderiv S v z - tderiv S v (a, z.2) with hw
  have hwc : ContinuousOn w (Icc c d ×ˢ univ) :=
    (hg.1.continuousOn.mono (prod_mono hsub Subset.rfl)).sub
      ((hg.continuous_slice ha).comp continuous_snd).continuousOn
  have hcont : Continuous fun x : Plane =>
      v (b, x) - v (a, x) - (b - a) • tderiv S v (a, x) :=
    ((hv.continuous_slice hb).sub (hv.continuous_slice ha)).sub
      ((hg.continuous_slice ha).const_smul (b - a))
  have key : ∀ x, ‖v (b, x) - v (a, x) - (b - a) • tderiv S v (a, x)‖ₑ ≤
      ∫⁻ r in Ioc c d, ‖w (r, x)‖ₑ := by
    intro x
    have hcx : ContinuousOn (fun r => tderiv S v (r, x)) (Icc c d) :=
      (hg.1.continuousOn.mono (prod_mono hsub Subset.rfl)).comp
        (continuous_id.prodMk continuous_const).continuousOn fun r hr => ⟨hr, mem_univ x⟩
    have hint : IntervalIntegrable (fun r => tderiv S v (r, x)) volume a b := by
      refine (hcx.mono ?_).intervalIntegrable
      exact Subset.rfl
    have hftc : ∫ r in a..b, tderiv S v (r, x) = v (b, x) - v (a, x) := by
      have hsub' : uIcc a b ⊆ Icc 0 S := hsub
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (f := fun r => v (r, x))
        (hv.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun r hr => ⟨hsub' hr, mem_univ x⟩) (fun r hr => ?_) hint
      have hr' : r ∈ Ioo 0 S :=
        ⟨(le_min ha.1 hb.1).trans_lt hr.1, hr.2.trans_le (max_le ha.2 hb.2)⟩
      exact ((hv.hasDerivWithinAt_time hS (Ioo_subset_Icc_self hr') x).hasDerivAt
        (Icc_mem_nhds hr'.1 hr'.2)).hasDerivWithinAt
    have h7 : ∫ r in a..b, w (r, x) =
        v (b, x) - v (a, x) - (b - a) • tderiv S v (a, x) := by
      simp only [hw]
      rw [intervalIntegral.integral_sub hint intervalIntegrable_const, hftc,
        intervalIntegral.integral_const]
    rw [← h7, ← ofReal_norm, intervalIntegral.norm_intervalIntegral_eq, ofReal_norm]
    exact eNorm_integral_le_lintegral_eNorm _
  have hM0 : 0 ≤ B * |b - a| := mul_nonneg hB0 (abs_nonneg _)
  have h := eLpNorm_two_le_of_le_lintegral (M := ENNReal.ofReal (B * |b - a|)) hwc
    hcont.aestronglyMeasurable key fun r hr => by
      have hr' : r ∈ Icc 0 S := hsub (Ioo_subset_Icc_self hr)
      have h1 : |r - a| ≤ |b - a| := by
        have h2 : r ∈ uIcc a b := Ioo_subset_Icc_self hr
        have := Real.dist_left_le_of_mem_uIcc h2
        rwa [Real.dist_eq, Real.dist_eq, abs_sub_comm a r, abs_sub_comm a b] at this
      have h3 := (nrm_sub_le hS hg hB ha hr').trans (mul_le_mul_of_nonneg_left h1 hB0)
      have hm : MemLp (fun x => w (r, x)) 2 volume :=
        (hinf_memLp (hg.slice hS r hr')).sub (hinf_memLp (hg.slice hS a ha))
      rw [← ENNReal.ofReal_toReal hm.eLpNorm_ne_top]
      exact ENNReal.ofReal_le_ofReal h3
  rw [hcd, ← ENNReal.ofReal_mul hM0] at h
  refine (ENNReal.toReal_le_of_le_ofReal (mul_nonneg hM0 (abs_nonneg _)) h).trans_eq ?_
  ring

end Magnetic.HeatBox
