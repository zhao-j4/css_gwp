module

public import css_gwp.Conclusion.Defs
public import css_gwp.Strichartz.Defs
public import css_gwp.Conclusion.Heat.Basic
public import css_gwp.Picard.Energy
import css_gwp.Picard.Path.Slices
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Basic

/-!
# Energy estimates for the heat equation (Section 11)

`heat_energy_grad` is Lemma 11.4, the estimate for `(∂_t - Δ) w_j = ∂_j f`, and `heat_hTwo` is
the `H²` bound for the solution of `(∂_t - Δ) χ = f` with `χ(0) = 0`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-! ### The first estimate -/

/-- The integral of the squared `L²` norms of a path is at most that of another one dominating it
on every slice. -/
private theorem heatAux_integral_le {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) {u : HPlane → ℝ}
    (hu : HinfPath T u) (H : ℝ → ℝ≥0∞)
    (h : ∀ r ∈ Ioo 0 T, eLpNorm (fun x => u (r, x)) 2 volume ≤ H r) :
    ENNReal.ofReal (∫ r in (0 : ℝ)..t, (l2N fun x => u (r, x)) ^ 2) ≤
      ∫⁻ r in Ioo 0 T, H r ^ 2 := by
  have c : ContinuousOn (fun r => (l2N fun x => u (r, x)) ^ 2) (Icc 0 t) :=
    ((hu.continuousOn_l2N hT).mono (Icc_subset_Icc_right ht.2)).pow 2
  rw [← lintegral_ofReal_Ioo ht.1 c fun _ _ => sq_nonneg _]
  refine (lintegral_mono_set (Ioo_subset_Ioo_right ht.2)).trans ?_
  refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun r hr => ?_)
  rw [ENNReal.ofReal_pow (l2N_nonneg _),
    ofReal_l2N (hu.memLp_slice hT (Ioo_subset_Icc_self hr))]
  exact pow_le_pow_left' (h r hr) 2

/-- The derivatives of the real and imaginary parts of a solution. -/
private theorem heatAux_clm_eq {T : ℝ} {w f : HPlane → ℂ} (hw : HinfPath T w)
    (hf : HinfPath T f) (j : Fin 2) (L : ℂ →L[ℝ] ℝ)
    (h : ∀ z ∈ slab T, fderiv ℝ w z es - lap ex w z = fderiv ℝ f z (ex j)) :
    ∀ z ∈ slab T, fderiv ℝ (fun y => L (w y)) z es - lap ex (fun y => L (w y)) z =
      fderiv ℝ (fun y => L (f y)) z (ex j) := by
  intro z hz
  have hop : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hsub : slab T ⊆ Icc 0 T ×ˢ (univ : Set Plane) := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hwc : ∀ y ∈ slab T, ContDiffAt ℝ ∞ w y := fun y hy =>
    (hw.1.mono hsub).contDiffAt (hop.mem_nhds hy)
  have hfd : DifferentiableAt ℝ f z :=
    ((hf.1.mono hsub).contDiffAt (hop.mem_nhds hz)).differentiableAt (by simp)
  have hL : ∀ {u : HPlane → ℂ} {y : HPlane}, DifferentiableAt ℝ u y → ∀ v,
      fderiv ℝ (fun y => L (u y)) y v = L (fderiv ℝ u y v) := by
    intro u y hu v
    rw [show fderiv ℝ (fun y => L (u y)) y = L.comp (fderiv ℝ u y) from
      (L.hasFDerivAt.comp y hu.hasFDerivAt).fderiv]
    rfl
  have hlap : lap ex (fun y => L (w y)) z = L (lap ex w z) := by
    rw [lap, lap, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have e1 : (fun y => fderiv ℝ (fun y => L (w y)) y (ex l)) =ᶠ[𝓝 z]
        fun y => L (fderiv ℝ w y (ex l)) := by
      filter_upwards [hop.mem_nhds hz] with y hy
      exact hL ((hwc y hy).differentiableAt (by simp)) _
    have hd : DifferentiableAt ℝ (fun y => fderiv ℝ w y (ex l)) z :=
      (((hwc z hz).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt
        (by simp)
    rw [e1.fderiv_eq, hL hd]
  rw [hL ((hwc z hz).differentiableAt (by simp)), hL hfd, hlap, ← map_sub, h z hz]

/-- A complex function is controlled by its real and imaginary parts. -/
private theorem heatAux_eLpNorm_le {g : Plane → ℂ}
    (hr : AEStronglyMeasurable (fun x => Complex.reCLM (g x)) volume)
    (hi : AEStronglyMeasurable (fun x => Complex.imCLM (g x)) volume) :
    eLpNorm g 2 volume ≤ eLpNorm (fun x => Complex.reCLM (g x)) 2 volume +
      eLpNorm (fun x => Complex.imCLM (g x)) 2 volume := by
  have hr' : AEStronglyMeasurable (fun x => ((g x).re : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hr
  have hi' : AEStronglyMeasurable (fun x => ((g x).im : ℂ) * Complex.I) volume :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hi).mul_const _
  have e : g = (fun x => ((g x).re : ℂ)) + fun x => ((g x).im : ℂ) * Complex.I :=
    funext fun x => (Complex.re_add_im (g x)).symm
  conv_lhs => rw [e]
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
  · exact le_of_eq (eLpNorm_congr_norm_ae hr' hr (Eventually.of_forall fun x => by simp))
  · exact le_of_eq (eLpNorm_congr_norm_ae hi' hi (Eventually.of_forall fun x => by simp))

/-- **Lemma 11.4** (`heat-energy-estimate`), energy estimate for the heat equation. -/
theorem heat_energy_grad : ∃ C : ℝ≥0, ∀ (T : ℝ) (f : HPlane → ℂ) (w : Fin 2 → HPlane → ℂ),
    0 < T → HinfPath T f → (∀ j, HinfPath T (w j)) →
    (∀ j, ∀ z ∈ slab T, fderiv ℝ (w j) z es - lap ex (w j) z = fderiv ℝ f z (ex j)) →
    (∀ j, ∀ x : Plane, w j (0, x) = 0) →
    (∀ t ∈ Icc 0 T, ∑ j, eLpNorm (fun x : Plane => w j (t, x)) 2 volume ≤
      C * mixedNorm (Ioo 0 T) 2 2 f) ∧
    ∑ j, ∑ l, mixedNorm (Ioo 0 T) 2 2 (fun z => fderiv ℝ (w j) z (ex l)) ≤
      C * mixedNorm (Ioo 0 T) 2 2 f := by
  refine ⟨8, fun T f w hT hf hw heq h0 => ?_⟩
  set F : ℝ≥0∞ := mixedNorm (Ioo 0 T) 2 2 f with hF
  -- the right side
  have hFsq : ∫⁻ r in Ioo 0 T, eLpNorm (fun x => f (r, x)) 2 volume ^ 2 = F ^ 2 := by
    have hm : AEStronglyMeasurable (fun r => eLpNorm (sl f r) 2 volume)
        (volume.restrict (Ioo 0 T)) := by
      have c : ContinuousOn (fun r => ENNReal.ofReal (l2N fun x => f (r, x))) (Ioo 0 T) :=
        ENNReal.continuous_ofReal.comp_continuousOn
          ((hf.continuousOn_l2N hT).mono Ioo_subset_Icc_self)
      refine (c.aestronglyMeasurable measurableSet_Ioo).congr ?_
      exact ae_restrict_of_forall_mem measurableSet_Ioo fun r hr =>
        ofReal_l2N (hf.memLp_slice hT (Ioo_subset_Icc_self hr))
    rw [hF, mixedNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hm]
    simp only [ENNReal.toReal_ofNat, eNorm_eq_self, ENNReal.rpow_two]
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
    rfl
  have hw' : ∀ (L : ℂ →L[ℝ] ℝ), (∀ z : ℂ, ‖L z‖ ≤ ‖z‖) → ∀ j, ∀ t ∈ Icc 0 T,
      ENNReal.ofReal ((l2N fun x => L (w j (t, x))) ^ 2) ≤ F ^ 2 ∧
      ∀ l, ENNReal.ofReal (∫ r in (0 : ℝ)..t,
        (l2N fun x => sderiv l (fun y => L (w j y)) (r, x)) ^ 2) ≤ F ^ 2 := by
    intro L hL j t ht
    have hwL := (hw j).clm L
    have hfL := hf.clm L
    have hen := heat_div_energy hT hwL hfL j (heatAux_clm_eq (hw j) hf j L (heq j))
      (fun x => by rw [h0 j x, map_zero]) t ht
    have hR : ENNReal.ofReal (∫ r in (0 : ℝ)..t, (l2N fun x => L (f (r, x))) ^ 2) ≤ F ^ 2 := by
      rw [← hFsq]
      refine heatAux_integral_le hT ht hfL _ fun r hr => ?_
      refine eLpNorm_mono
        (hfL.memLp_slice hT (Ioo_subset_Icc_self hr)).aestronglyMeasurable fun x => ?_
      exact hL _
    have P0 : ∀ r, 0 ≤ ∑ l, (l2N fun x => sderiv l (fun y => L (w j y)) (r, x)) ^ 2 :=
      fun r => Finset.sum_nonneg fun l _ => sq_nonneg _
    have iP := intervalIntegral.integral_nonneg (μ := volume) ht.1 fun r _ => P0 r
    refine ⟨(ENNReal.ofReal_le_ofReal (by linarith)).trans hR, fun l => ?_⟩
    have c : ∀ l, ContinuousOn
        (fun r => (l2N fun x => sderiv l (fun y => L (w j y)) (r, x)) ^ 2) (Icc 0 t) :=
      fun l => (((hwL.sderiv hT l).continuousOn_l2N hT).mono (Icc_subset_Icc_right ht.2)).pow 2
    have hle : ∫ r in (0 : ℝ)..t, (l2N fun x => sderiv l (fun y => L (w j y)) (r, x)) ^ 2 ≤
        ∫ r in (0 : ℝ)..t, ∑ l, (l2N fun x => sderiv l (fun y => L (w j y)) (r, x)) ^ 2 := by
      refine intervalIntegral.integral_mono_on ht.1 ((c l).intervalIntegrable_of_Icc ht.1)
        ((continuousOn_finsetSum _ fun l _ => c l).intervalIntegrable_of_Icc ht.1) fun r _ => ?_
      exact Finset.single_le_sum
        (f := fun l => (l2N fun x => sderiv l (fun y => L (w j y)) (r, x)) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ l)
    refine (ENNReal.ofReal_le_ofReal ?_).trans hR
    nlinarith only [hle, hen, sq_nonneg (l2N fun x => L (w j (t, x)))]
  have hre : ∀ z : ℂ, ‖Complex.reCLM z‖ ≤ ‖z‖ := fun z => Complex.abs_re_le_norm z
  have him : ∀ z : ℂ, ‖Complex.imCLM z‖ ≤ ‖z‖ := fun z => Complex.abs_im_le_norm z
  have sq_le : ∀ {a : ℝ≥0∞}, a ^ 2 ≤ F ^ 2 → a ≤ F := fun h =>
    (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h
  constructor
  · intro t ht
    have hb : ∀ j, eLpNorm (fun x : Plane => w j (t, x)) 2 volume ≤ F + F := by
      intro j
      have hmr := ((hw j).clm Complex.reCLM).memLp_slice hT ht
      have hmi := ((hw j).clm Complex.imCLM).memLp_slice hT ht
      refine (heatAux_eLpNorm_le hmr.aestronglyMeasurable hmi.aestronglyMeasurable).trans
        (add_le_add (sq_le ?_) (sq_le ?_))
      · rw [← ofReal_l2N hmr, ← ENNReal.ofReal_pow (l2N_nonneg _)]
        exact (hw' _ hre j t ht).1
      · rw [← ofReal_l2N hmi, ← ENNReal.ofReal_pow (l2N_nonneg _)]
        exact (hw' _ him j t ht).1
    refine (Finset.sum_le_sum fun j _ => hb j).trans ?_
    simp only [Fin.sum_univ_two]
    calc F + F + (F + F) = 4 * F := by ring
      _ ≤ ((8 : ℝ≥0) : ℝ≥0∞) * F := by
          gcongr
          exact_mod_cast (by norm_num : (4 : ℝ≥0) ≤ 8)
  · have hb : ∀ j l, mixedNorm (Ioo 0 T) 2 2 (fun z => fderiv ℝ (w j) z (ex l)) ≤ 2 * F := by
      intro j l
      have hsd := (hw j).sderiv hT l
      have hsr := ((hw j).clm Complex.reCLM).sderiv hT l
      have hsi := ((hw j).clm Complex.imCLM).sderiv hT l
      set A : ℝ → ℝ := fun r => l2N fun x =>
        sderiv l (fun y => Complex.reCLM (w j y)) (r, x) with hA
      set B : ℝ → ℝ := fun r => l2N fun x =>
        sderiv l (fun y => Complex.imCLM (w j y)) (r, x) with hB
      have hTm : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
      have cA : ContinuousOn (fun r => A r ^ 2) (Icc 0 T) := (hsr.continuousOn_l2N hT).pow 2
      have cB : ContinuousOn (fun r => B r ^ 2) (Icc 0 T) := (hsi.continuousOn_l2N hT).pow 2
      have hae : ∀ r ∈ Ioo 0 T, eLpNorm (sl (fun z => fderiv ℝ (w j) z (ex l)) r) 2 volume =
          ENNReal.ofReal (l2N fun x => sderiv l (w j) (r, x)) := by
        intro r hr
        rw [ofReal_l2N (hsd.memLp_slice hT (Ioo_subset_Icc_self hr))]
        exact congrArg (fun g => eLpNorm g 2 volume)
          (funext fun x => (sderiv_eq (hw j).1 l (r, x) ⟨hr, mem_univ x⟩).symm)
      have hm : AEStronglyMeasurable
          (fun r => eLpNorm (sl (fun z => fderiv ℝ (w j) z (ex l)) r) 2 volume)
          (volume.restrict (Ioo 0 T)) := by
        have c : ContinuousOn (fun r => ENNReal.ofReal (l2N fun x => sderiv l (w j) (r, x)))
            (Ioo 0 T) := ENNReal.continuous_ofReal.comp_continuousOn
          ((hsd.continuousOn_l2N hT).mono Ioo_subset_Icc_self)
        refine (c.aestronglyMeasurable measurableSet_Ioo).congr ?_
        exact ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => (hae r hr).symm
      have hpt : ∀ r ∈ Ioo 0 T, eLpNorm (sl (fun z => fderiv ℝ (w j) z (ex l)) r) 2 volume ^ 2 ≤
          ENNReal.ofReal (2 * A r ^ 2 + 2 * B r ^ 2) := by
        intro r hr
        have hr' := Ioo_subset_Icc_self hr
        have hL : ∀ (L : ℂ →L[ℝ] ℝ) (x : Plane), L (sderiv l (w j) (r, x)) =
            sderiv l (fun y => L (w j y)) (r, x) := by
          intro L x
          have hd : DifferentiableAt ℝ (fun y => w j (r, y)) x :=
            (contDiff_slice_closed (hw j).1 hr').differentiable (by simp) x
          change L (fderiv ℝ (fun y => w j (r, y)) x (e l)) =
            fderiv ℝ (fun y => L (w j (r, y))) x (e l)
          rw [show fderiv ℝ (fun y => L (w j (r, y))) x = L.comp
              (fderiv ℝ (fun y => w j (r, y)) x) from
            (L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
          rfl
        have hmr := hsr.memLp_slice hT hr'
        have hmi := hsi.memLp_slice hT hr'
        have h1 : eLpNorm (fun x => sderiv l (w j) (r, x)) 2 volume ≤
            ENNReal.ofReal (A r) + ENNReal.ofReal (B r) := by
          have h := heatAux_eLpNorm_le (g := fun x => sderiv l (w j) (r, x))
            (by simp only [hL]; exact hmr.aestronglyMeasurable)
            (by simp only [hL]; exact hmi.aestronglyMeasurable)
          simp only [hL] at h
          rwa [← ofReal_l2N hmr, ← ofReal_l2N hmi] at h
        rw [hae r hr, ofReal_l2N (hsd.memLp_slice hT hr')]
        refine (pow_le_pow_left' h1 2).trans ?_
        have a0 : 0 ≤ A r := l2N_nonneg _
        have b0 : 0 ≤ B r := l2N_nonneg _
        rw [← ENNReal.ofReal_add a0 b0, ← ENNReal.ofReal_pow (add_nonneg a0 b0)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith only [sq_nonneg (A r - B r)])
      have cS : ContinuousOn (fun r => 2 * A r ^ 2 + 2 * B r ^ 2) (Icc 0 T) :=
        (continuousOn_const.mul cA).add (continuousOn_const.mul cB)
      have hint : ∫⁻ r in Ioo 0 T,
          eLpNorm (sl (fun z => fderiv ℝ (w j) z (ex l)) r) 2 volume ^ 2 ≤ (2 * F) ^ 2 := by
        refine (setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall hpt)).trans ?_
        have i1 : IntervalIntegrable (fun r => 2 * A r ^ 2) volume 0 T :=
          (continuousOn_const.mul cA).intervalIntegrable_of_Icc hT.le
        have i2 : IntervalIntegrable (fun r => 2 * B r ^ 2) volume 0 T :=
          (continuousOn_const.mul cB).intervalIntegrable_of_Icc hT.le
        have hsplit : ∫ r in (0 : ℝ)..T, (2 * A r ^ 2 + 2 * B r ^ 2) =
            2 * (∫ r in (0 : ℝ)..T, A r ^ 2) + 2 * ∫ r in (0 : ℝ)..T, B r ^ 2 := by
          rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul]
        rw [lintegral_ofReal_Ioo hT.le cS (fun r _ => by positivity), hsplit]
        have iA := intervalIntegral.integral_nonneg (μ := volume) hT.le
          fun r _ => sq_nonneg (A r)
        have iB := intervalIntegral.integral_nonneg (μ := volume) hT.le
          fun r _ => sq_nonneg (B r)
        rw [ENNReal.ofReal_add (mul_nonneg zero_le_two iA) (mul_nonneg zero_le_two iB),
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
        refine (add_le_add (mul_le_mul_right ((hw' _ hre j T hTm).2 l) 2)
          (mul_le_mul_right ((hw' _ him j T hTm).2 l) 2)).trans (le_of_eq ?_)
        ring
      rw [mixedNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm]
      simp only [ENNReal.toReal_ofNat, eNorm_eq_self, ENNReal.rpow_two]
      refine (ENNReal.rpow_le_rpow hint (by norm_num)).trans (le_of_eq ?_)
      rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
      norm_num
    refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => hb j l).trans
      (le_of_eq ?_)
    simp only [Fin.sum_univ_two]
    push_cast
    ring

/-! ### The `H²` estimate -/

/-- The second derivatives of a smooth function commute. -/
private theorem heatAux_comm {f : HPlane → ℝ} {x : HPlane} (hf : ContDiffAt ℝ ∞ f x)
    (u v : HPlane) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x u = fderiv ℝ (fun y => fderiv ℝ f y u) x v :=
  fderiv_apply_comm (hf.of_le (by norm_cast)) u v

/-- The spatial derivative of a solution of `(∂_s - Δ) χ = f` solves the differentiated
equation. -/
private theorem heatAux_sderiv_eq {T : ℝ} {χ f : HPlane → ℝ} (hχ : HinfPath T χ)
    (hf : HinfPath T f) (h : ∀ z ∈ slab T, fderiv ℝ χ z es - lap ex χ z = f z) (j : Fin 2) :
    ∀ z ∈ slab T, fderiv ℝ (sderiv j χ) z es - lap ex (sderiv j χ) z = sderiv j f z := by
  intro z hz
  have hop : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hsub : slab T ⊆ Icc 0 T ×ˢ (univ : Set Plane) := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hc : ∀ y ∈ slab T, ContDiffAt ℝ ∞ χ y := fun y hy =>
    (hχ.1.mono hsub).contDiffAt (hop.mem_nhds hy)
  have hd : ∀ (g : HPlane → ℝ) (v : HPlane), (∀ y ∈ slab T, ContDiffAt ℝ ∞ g y) →
      ∀ y ∈ slab T, ContDiffAt ℝ ∞ (fun y => fderiv ℝ g y v) y := fun g v hg y hy =>
    ((hg y hy).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have h1 : ∀ y ∈ slab T, sderiv j χ =ᶠ[𝓝 y] fun y => fderiv ℝ χ y (ex j) := by
    intro y hy
    filter_upwards [hop.mem_nhds hy] with p hp
    exact sderiv_eq hχ.1 j p hp
  have hlap : lap ex (sderiv j χ) z =
      ∑ l, fderiv ℝ (fun y => fderiv ℝ (fun y => fderiv ℝ χ y (ex l)) y (ex l)) z (ex j) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    have e1 : (fun y => fderiv ℝ (sderiv j χ) y (ex l)) =ᶠ[𝓝 z]
        fun y => fderiv ℝ (fun y => fderiv ℝ χ y (ex l)) y (ex j) := by
      filter_upwards [hop.mem_nhds hz] with y hy
      rw [(h1 y hy).fderiv_eq, heatAux_comm (hc y hy) (ex l) (ex j)]
    rw [e1.fderiv_eq, heatAux_comm (hd χ (ex l) hc z hz) (ex l) (ex j)]
  have hA : DifferentiableAt ℝ (fun y => fderiv ℝ χ y es) z :=
    (hd χ es hc z hz).differentiableAt (by simp)
  have hB : ∀ l, DifferentiableAt ℝ
      (fun y => fderiv ℝ (fun y => fderiv ℝ χ y (ex l)) y (ex l)) z := fun l =>
    (hd _ (ex l) (hd χ (ex l) hc) z hz).differentiableAt (by simp)
  have e2 : f =ᶠ[𝓝 z] fun y => fderiv ℝ χ y es -
      ∑ l, fderiv ℝ (fun y => fderiv ℝ χ y (ex l)) y (ex l) := by
    filter_upwards [hop.mem_nhds hz] with y hy
    exact (h y hy).symm
  rw [sderiv_eq hf.1 j z hz, e2.fderiv_eq,
    fderiv_fun_sub hA (DifferentiableAt.fun_sum fun l _ => hB l),
    fderiv_fun_sum fun l _ => hB l, hlap, (h1 z hz).fderiv_eq,
    heatAux_comm (hc z hz) es (ex j)]
  simp only [sub_apply, _root_.sum_apply]

/-- `H²` estimate for the heat equation with zero data:
`‖χ(t)‖²_{H²} ≤ C e^T ‖f‖²_{L²_t H¹}`. -/
theorem heat_hTwo : ∃ C : ℝ≥0, ∀ (T : ℝ) (χ f : HPlane → ℝ), 0 < T → HinfPath T χ →
    HinfPath T f → (∀ z ∈ slab T, fderiv ℝ χ z es - lap ex χ z = f z) →
    (∀ x : Plane, χ (0, x) = 0) →
    ∀ t ∈ Icc 0 T, hNorm 2 (fun x : Plane => χ (t, x)) ^ 2 ≤
      C * ENNReal.ofReal (Real.exp T) *
        ∫⁻ r in Ioo 0 T, hNorm 1 (fun x : Plane => f (r, x)) ^ 2 := by
  refine ⟨49, fun T χ f hT hχ hf heq h0 t ht => ?_⟩
  set I : ℝ≥0∞ := ∫⁻ r in Ioo 0 T, hNorm 1 (fun x : Plane => f (r, x)) ^ 2 with hI
  set E : ℝ≥0∞ := ENNReal.ofReal (Real.exp T) * I with hE
  have h1E : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp T) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hT.le)
  have hIE : I ≤ E := le_mul_of_one_le_left' h1E
  have htT : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
  -- the parts of the norm of `f`
  have hf0 : ∀ r, eLpNorm (fun x => f (r, x)) 2 volume ≤ hNorm 1 (fun x : Plane => f (r, x)) := by
    intro r
    simp [hNorm, gradNorm, Finset.sum_range_succ, iterD]
  have hf1 : ∀ (j : Fin 2) r, eLpNorm (fun x => sderiv j f (r, x)) 2 volume ≤
      hNorm 1 (fun x : Plane => f (r, x)) := by
    intro j r
    have h1 : eLpNorm (fun x => sderiv j f (r, x)) 2 volume ≤
        gradNorm 1 2 (fun x : Plane => f (r, x)) := by
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun J : Fin 1 → Fin 2 => eLpNorm (iterD e (List.ofFn J) fun x => f (r, x)) 2 volume)
        (a := fun _ => j) (fun _ _ => zero_le) (Finset.mem_univ fun _ => j))
      simp only [List.ofFn_succ, List.ofFn_zero]
      rfl
    refine h1.trans ?_
    rw [hNorm, Finset.sum_range_succ]
    exact le_add_self
  have hfI : ∀ (g : ℝ → ℝ≥0∞), (∀ r, g r ≤ hNorm 1 (fun x : Plane => f (r, x))) →
      ∫⁻ r in Ioo 0 t, g r ^ 2 ≤ I := fun g hg =>
    (lintegral_mono_set htT).trans (lintegral_mono fun r => pow_le_pow_left' (hg r) 2)
  -- the function itself
  have b0 : eLpNorm (fun x => χ (t, x)) 2 volume ^ 2 ≤ E := by
    have h1 := (heat_energy hT hχ hf heq t ht).1
    have e0 : eLpNorm (fun x : Plane => χ (0, x)) 2 volume = 0 := by simp [h0]
    rw [e0, zero_add] at h1
    have c : ContinuousOn (fun r => l2N fun x => f (r, x)) (Icc 0 t) :=
      (hf.continuousOn_l2N hT).mono (Icc_subset_Icc_right ht.2)
    have hm : AEMeasurable (fun r => eLpNorm (fun x : Plane => f (r, x)) 2 volume)
        (volume.restrict (Ioo 0 t)) := by
      refine ((c.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo).ennreal_ofReal.congr ?_
      exact ae_restrict_of_forall_mem measurableSet_Ioo fun r hr =>
        ofReal_l2N (hf.memLp_slice hT ⟨hr.1.le, hr.2.le.trans ht.2⟩)
    have h3 : (∫⁻ r in Ioo 0 t, eLpNorm (fun x : Plane => f (r, x)) 2 volume) ^ 2 ≤
        ENNReal.ofReal t *
          ∫⁻ r in Ioo 0 t, eLpNorm (fun x : Plane => f (r, x)) 2 volume ^ 2 := by
      have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo (0 : ℝ) t))
        Real.HolderConjugate.two_two (f := fun _ => 1) aemeasurable_const hm
      simp only [Pi.mul_apply, one_mul, lintegral_const,
        Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.rpow_two] at hh
      refine (pow_le_pow_left' hh 2).trans (le_of_eq ?_)
      rw [one_pow, one_mul, mul_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul]
      norm_num
    refine (pow_le_pow_left' h1 2).trans (h3.trans ?_)
    exact mul_le_mul'
      (ENNReal.ofReal_le_ofReal (ht.2.trans (by linarith [Real.add_one_le_exp T])))
      (hfI _ hf0)
  have hsd : ∀ j, HinfPath T (sderiv j χ) := fun j => hχ.sderiv hT j
  have z1 : ∀ j : Fin 2, (fun x : Plane => sderiv j χ (0, x)) = fun _ => 0 := by
    intro j
    funext x
    have : (fun y : Plane => χ (0, y)) = fun _ => 0 := funext h0
    change fderiv ℝ (fun y : Plane => χ (0, y)) x (e j) = 0
    simp [this]
  have b1 : ∀ j, eLpNorm (fun x => sderiv j χ (t, x)) 2 volume ^ 2 ≤ E := by
    intro j
    have h1 := (heat_energy hT hχ hf heq t ht).2.2 j
    have e0 : eLpNorm (fun x : Plane => fderiv ℝ (fun y => χ (0, y)) x (e j)) 2 volume = 0 := by
      have : (fun x : Plane => fderiv ℝ (fun y => χ (0, y)) x (e j)) = fun _ => 0 := z1 j
      rw [this]
      exact eLpNorm_zero
    rw [e0] at h1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h1
    exact (le_self_add.trans h1).trans ((hfI _ hf0).trans hIE)
  have b2 : ∀ j l : Fin 2, eLpNorm (fun x => fderiv ℝ (fun y => sderiv j χ (t, y)) x (e l))
      2 volume ^ 2 ≤ E := by
    intro j l
    have h1 := (heat_energy hT (hsd j) (hf.sderiv hT j)
      (heatAux_sderiv_eq hχ hf heq j) t ht).2.2 l
    have e0 : eLpNorm (fun x : Plane => fderiv ℝ (fun y => sderiv j χ (0, y)) x (e l))
        2 volume = 0 := by
      rw [z1 j]
      simp
    rw [e0] at h1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h1
    exact (le_self_add.trans h1).trans ((hfI _ (hf1 j)).trans hIE)
  -- the sum
  set a : ℝ≥0∞ := E ^ (1 / 2 : ℝ) with ha
  have ha2 : a ^ 2 = E := by
    rw [ha, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have le_a : ∀ {b : ℝ≥0∞}, b ^ 2 ≤ E → b ≤ a := fun h =>
    (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (ha2 ▸ h)
  have g0 : gradNorm 0 2 (fun x : Plane => χ (t, x)) ≤ a := by
    simpa [gradNorm, iterD] using le_a b0
  have g1 : gradNorm 1 2 (fun x : Plane => χ (t, x)) ≤ 2 * a := by
    refine (Finset.sum_le_card_nsmul _ _ a fun J _ => ?_).trans (le_of_eq (by simp))
    have : iterD e (List.ofFn J) (fun x : Plane => χ (t, x)) =
        fun x => sderiv (J 0) χ (t, x) := by
      simp only [List.ofFn_succ, List.ofFn_zero]
      rfl
    rw [this]
    exact le_a (b1 _)
  have g2 : gradNorm 2 2 (fun x : Plane => χ (t, x)) ≤ 4 * a := by
    refine (Finset.sum_le_card_nsmul _ _ a fun J _ => ?_).trans (le_of_eq (by simp))
    have : iterD e (List.ofFn J) (fun x : Plane => χ (t, x)) =
        fun x => fderiv ℝ (fun y => sderiv (J 1) χ (t, y)) x (e (J 0)) := by
      simp only [List.ofFn_succ, List.ofFn_zero]
      rfl
    rw [this]
    exact le_a (b2 _ _)
  have hsum : hNorm 2 (fun x : Plane => χ (t, x)) ≤ 7 * a := by
    rw [hNorm, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    refine (add_le_add (add_le_add g0 g1) g2).trans (le_of_eq ?_)
    ring
  refine (pow_le_pow_left' hsum 2).trans (le_of_eq ?_)
  rw [mul_pow, ha2, hE]
  push_cast
  ring

end Magnetic
