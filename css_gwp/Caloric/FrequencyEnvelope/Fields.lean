module

public import css_gwp.Caloric.Equations
public import css_gwp.Magnetic.HeatPropagator
public import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Caloric.Evolution
import css_gwp.Caloric.GaussTension.Derivative
import css_gwp.Magnetic.MagneticFieldSmoothing
import css_gwp.Magnetic.Covariant.Iterated

/-!
# The fields entering the energy profile

The components `s^{1/2} ∂_a e^{sΔ} g` and `s^{1/2} 𝐃_J φ(s)` of the energy profile, their heat-time
derivatives, and bounds for the magnetic field.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

namespace FreqEnv

/-- The heat extension `(s, x) ↦ e^{sΔ} g (x)`. -/
@[expose] noncomputable def heatField (g : Plane → ℂ) (z : HPlane) : ℂ := heat z.1 g z.2

/-- `s^{1/2} W`. -/
@[expose] noncomputable def wt (W : HPlane → ℂ) (z : HPlane) : ℂ := z.1 ^ (1 / 2 : ℝ) • W z

theorem contDiffOn_wt {T : ℝ} {W : HPlane → ℂ} (hW : ContDiffOn ℝ ∞ W (slab T)) :
    ContDiffOn ℝ ∞ (wt W) (slab T) :=
  (contDiff_fst.contDiffOn.rpow_const_of_ne fun _ hz => (mem_slab.1 hz).1.ne').smul hW

theorem eLpNorm_wt (W : HPlane → ℂ) {s : ℝ} (hs : 0 ≤ s) :
    eLpNorm (fun x : Plane => wt W (s, x)) 2 volume =
      ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * eLpNorm (fun x : Plane => W (s, x)) 2 volume := by
  have h : (fun x : Plane => wt W (s, x)) = (s ^ (1 / 2 : ℝ)) • fun x : Plane => W (s, x) := rfl
  rw [h, eLpNorm_const_smul, Real.eNorm_of_nonneg (Real.rpow_nonneg hs _)]

private lemma rpow_three_halves {s : ℝ} (hs : 0 < s) :
    s ^ (1 / 2 : ℝ) * s = s ^ (3 / 2 : ℝ) := by
  nth_rewrite 2 [← Real.rpow_one s]
  rw [← Real.rpow_add hs]
  norm_num

/-- `‖s ∂_s (s^{1/2} W)‖ ≤ ‖s^{1/2} W‖ + s^{3/2} ‖∂_s W‖`. -/
theorem eLpNorm_sds_wt_le {T s : ℝ} {W : HPlane → ℂ} (hW : ContDiffOn ℝ ∞ W (slab T))
    (hs : s ∈ Ioo 0 T) :
    eLpNorm (fun x : Plane => s • fderiv ℝ (wt W) (s, x) es) 2 volume ≤
      eLpNorm (fun x : Plane => wt W (s, x)) 2 volume +
        ENNReal.ofReal (s ^ (3 / 2 : ℝ)) *
          eLpNorm (fun x : Plane => fderiv ℝ W (s, x) es) 2 volume := by
  have hs0 : 0 < s := hs.1
  have heq : (fun x : Plane => s • fderiv ℝ (wt W) (s, x) es) =
      (1 / 2 : ℝ) • (fun x : Plane => wt W (s, x)) +
        (s ^ (3 / 2 : ℝ)) • fun x : Plane => fderiv ℝ W (s, x) es := by
    funext x
    have h1 : HasDerivAt (fun r : ℝ => wt W (r, x))
        (s ^ (1 / 2 : ℝ) • fderiv ℝ W (s, x) es +
          (1 / 2 * s ^ ((1 / 2 : ℝ) - 1)) • W (s, x)) s :=
      (Real.hasDerivAt_rpow_const (p := 1 / 2) (Or.inl hs0.ne')).smul
        (hasDerivAt_slice_of_contDiffOn hW hs x)
    have h2 := hasDerivAt_slice_of_contDiffOn (contDiffOn_wt hW) hs x
    have h3 : s * (1 / 2 * s ^ ((1 / 2 : ℝ) - 1)) = 1 / 2 * s ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_sub_one hs0.ne']
      field_simp
    rw [h2.unique h1, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_add, smul_smul, smul_smul,
      h3, add_comm, wt, smul_smul, mul_comm s, rpow_three_halves hs0]
  rw [heq]
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
  · rw [eLpNorm_const_smul]
    refine mul_le_of_le_one_left' ?_
    rw [Real.eNorm_of_nonneg (by norm_num)]
    exact ENNReal.ofReal_le_one.2 (by norm_num)
  · rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (Real.rpow_nonneg hs0.le _)]

/-! ### The heat extension -/

variable {g g' : Plane → ℂ}

theorem contDiffOn_heatField (hg : MemLp g 2 volume) (T : ℝ) :
    ContDiffOn ℝ ∞ (heatField g) (slab T) :=
  (Heat.contDiffOn_heat (Heat.heatAdm_of_memLp one_le_two hg)).mono
    (prod_mono (fun _ hr => hr.1) Subset.rfl)

theorem contDiffOn_dheatField (hg : MemLp g 2 volume) (T : ℝ) (J : List (Fin 2)) :
    ContDiffOn ℝ ∞ (iterD ex J (heatField g)) (slab T) := by
  rw [← iterCovD_zero]
  exact contDiffOn_iterCovD (isOpen_slab T) contDiffOn_const (contDiffOn_heatField hg T) ex J

/-- The slices of the derivatives of the heat extension. -/
theorem dheatField_slice (hg : MemLp g 2 volume) (J : List (Fin 2)) {s : ℝ} (hs : 0 < s) :
    (fun x : Plane => iterD ex J (heatField g) (s, x)) = iterD e J (heat s g) := by
  funext x
  exact iterD_slice (contDiffOn_heatField hg (s + 1)) ⟨hs, lt_add_one s⟩ J x

/-- The heat extension solves the heat equation, and so do its derivatives. -/
theorem fderiv_es_dheatField (hg : MemLp g 2 volume) {s : ℝ} (hs : 0 < s) (x : Plane)
    (a : Fin 2) :
    fderiv ℝ (iterD ex [a] (heatField g)) (s, x) es =
      ∑ l, iterD ex [l, l, a] (heatField g) (s, x) := by
  have hsm := contDiffOn_heatField hg (s + 1)
  have hzero : ∀ z ∈ slab (s + 1), parOp 0 (heatField g) z = 0 := by
    rintro ⟨r, y⟩ hz
    have hr : r ∈ Ioo 0 (s + 1) := (mem_slab.1 hz)
    have h1 := hasDerivAt_slice_of_contDiffOn hsm hr y
    have h2 := Heat.hasDerivAt_heat_time (Heat.heatAdm_of_memLp one_le_two hg) hr.1 y
    have h3 : fderiv ℝ (heatField g) (r, y) es = ∑ j, iterD e [j, j] (heat r g) y :=
      h1.unique h2
    have h4 : covLap (0 : HPlane → HPlane →L[ℝ] ℝ) ex (heatField g) (r, y) =
        ∑ j, iterD e [j, j] (heat r g) y := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← dheatField_slice hg [j, j] hr.1]
      exact congrFun (iterCovD_zero ex [j, j] (heatField g)) (r, y)
    have h5 : covD (0 : HPlane → HPlane →L[ℝ] ℝ) es (heatField g) (r, y) =
        fderiv ℝ (heatField g) (r, y) es := by
      rw [covD_zero_connection]
    rw [parOp, h4, h5, h3, sub_self]
  have hz : ((s, x) : HPlane) ∈ slab (s + 1) := mem_slab.2 ⟨hs, lt_add_one s⟩
  have h := parOp_covD (gauss_isYMHeatFlow_zero (s + 1)) hsm hzero hz a
  have hcurv : ∀ l, curv (0 : HPlane → HPlane →L[ℝ] ℝ) (ex a) (ex l) (s, x) = 0 := by
    intro l
    simp [curv]
  simp only [hcurv, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, mul_zero] at h
  rw [parOp, sub_eq_zero] at h
  beta_reduce at h
  have h1 : covD (0 : HPlane → HPlane →L[ℝ] ℝ) (ex a) (heatField g) =
      iterD ex [a] (heatField g) := iterCovD_zero ex [a] (heatField g)
  rw [h1, covD_zero_connection] at h
  refine h.trans (Finset.sum_congr rfl fun l _ => ?_)
  exact congrFun (iterCovD_zero ex [l, l] (iterD ex [a] (heatField g))) (s, x)

/-- `s^{1/2} ∂_a e^{sΔ} g`. -/
@[expose] noncomputable def gU (g : Plane → ℂ) (a : Fin 2) : HPlane → ℂ :=
  wt (iterD ex [a] (heatField g))

theorem contDiffOn_gU (hg : MemLp g 2 volume) (T : ℝ) (a : Fin 2) :
    ContDiffOn ℝ ∞ (gU g a) (slab T) :=
  contDiffOn_wt (contDiffOn_dheatField hg T [a])

theorem eLpNorm_gU (hg : MemLp g 2 volume) (a : Fin 2) {s : ℝ} (hs : 0 < s) :
    eLpNorm (fun x : Plane => gU g a (s, x)) 2 volume =
      ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * eLpNorm (iterD e [a] (heat s g)) 2 volume := by
  rw [gU, eLpNorm_wt _ hs.le, dheatField_slice hg [a] hs]

private lemma eLpNorm_word_le_gradNorm {n : ℕ} (f : Plane → ℂ) (J : List (Fin 2))
    (hJ : J.length = n) : eLpNorm (iterD e J f) 2 volume ≤ gradNorm n 2 f := by
  subst hJ
  refine le_of_eq_of_le ?_ (Finset.single_le_sum
    (f := fun K : Fin J.length → Fin 2 => eLpNorm (iterD e (List.ofFn K) f) 2 volume)
    (fun _ _ => zero_le) (Finset.mem_univ J.get))
  simp only [List.ofFn_get]

/-- `‖s^{1/2} ∂ e^{sΔ} g‖₂ ≲ ‖g‖₂`, and both `‖s^{1/2} ∂ e^{sΔ} g‖` and its `s ∂_s` are bounded
in `L²_{ds/s}` by `‖g‖₂`. -/
theorem gU_bounds : ∃ K : ℝ≥0, ∀ g : Plane → ℂ, MemLp g 2 volume → ∀ (a : Fin 2) (S : ℝ),
    (∀ s, 0 < s → eLpNorm (fun x : Plane => gU g a (s, x)) 2 volume ≤ K * eLpNorm g 2 volume) ∧
    ∫⁻ s in Ioo 0 S, (eLpNorm (fun x : Plane => gU g a (s, x)) 2 volume ^ 2 +
        eLpNorm (fun x : Plane => s • fderiv ℝ (gU g a) (s, x) es) 2 volume ^ 2) *
          ENNReal.ofReal s⁻¹ ≤ K * eLpNorm g 2 volume ^ 2 := by
  obtain ⟨C0, h0⟩ := heat_smoothing 1
  obtain ⟨C1, h1⟩ := heat_strichartz 1 (p := 2) le_rfl (by simp)
  obtain ⟨C3, h3⟩ := heat_strichartz 3 (p := 2) le_rfl (by simp)
  refine ⟨C0 + (3 * C1 ^ 2 + 8 * C3 ^ 2), fun g hg a S => ⟨fun s hs => ?_, ?_⟩⟩
  · have h := h0 2 2 g s one_le_two le_rfl hg hs
    have hexp : (((2 : ℝ≥0∞))⁻¹).toReal - (((2 : ℝ≥0∞))⁻¹).toReal + ((1 : ℕ) : ℝ) / 2 = 1 / 2 := by
      norm_num
    rw [hexp] at h
    rw [eLpNorm_gU hg a hs]
    refine (mul_le_mul' le_rfl (eLpNorm_word_le_gradNorm _ [a] rfl)).trans (h.trans ?_)
    exact mul_le_mul' (ENNReal.coe_le_coe.2 le_self_add) le_rfl
  set N1 : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (s ^ (1 / 2 - (((2 : ℝ≥0∞))⁻¹).toReal
    + ((1 : ℕ) : ℝ) / 2)) * gradNorm 1 2 (heat s g) with hN1
  set N3 : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (s ^ (1 / 2 - (((2 : ℝ≥0∞))⁻¹).toReal
    + ((3 : ℕ) : ℝ) / 2)) * gradNorm 3 2 (heat s g) with hN3
  have he1 : (1 / 2 - (((2 : ℝ≥0∞))⁻¹).toReal + ((1 : ℕ) : ℝ) / 2) = 1 / 2 := by norm_num
  have he3 : (1 / 2 - (((2 : ℝ≥0∞))⁻¹).toReal + ((3 : ℕ) : ℝ) / 2) = 3 / 2 := by norm_num
  have hm : ∀ n : ℕ, ∀ α : ℝ, AEMeasurable
      (fun s => ENNReal.ofReal (s ^ α) * gradNorm n 2 (heat s g)) (volume.restrict (Ioo 0 S)) := by
    intro n α
    refine (by fun_prop : Measurable fun s : ℝ => ENNReal.ofReal (s ^ α)).aemeasurable.mul ?_
    refine Finset.aemeasurable_fun_sum _ fun J _ => ?_
    refine (aemeasurable_sliceNorm (S := S)
      (contDiffOn_dheatField hg S (List.ofFn J)).continuousOn 2).congr ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => by
      simp only [dheatField_slice hg _ hs.1]
  have hsq : ∀ (F : ℝ → ℝ≥0∞) (C : ℝ≥0), AEMeasurable F (volume.restrict (Ioo 0 S)) →
      scaleNorm (Ioi 0) 2 F ≤ C * eLpNorm g 2 volume →
      ∫⁻ s in Ioo 0 S, F s ^ 2 * ENNReal.ofReal s⁻¹ ≤ (C * eLpNorm g 2 volume) ^ 2 := by
    intro F C hF h
    have h' : scaleNorm (Ioo 0 S) 2 F ≤ C * eLpNorm g 2 volume := by
      refine le_trans (eLpNorm_mono_measure _ ?_) h
      refine Measure.le_iff.2 fun t ht => ?_
      rw [heatMeasure, heatMeasure, withDensity_apply _ ht, withDensity_apply _ ht]
      exact lintegral_mono' (Measure.restrict_mono subset_rfl
        (Measure.restrict_mono (Ioo_subset_Ioi_self : Ioo (0 : ℝ) S ⊆ Ioi 0) le_rfl)) le_rfl
    rw [scaleNorm_two_eq hF] at h'
    have h2 := ENNReal.rpow_le_rpow h' (z := 2) (by norm_num)
    rw [← ENNReal.rpow_mul] at h2
    norm_num at h2
    exact h2
  have hI1 := hsq N1 C1 (hm 1 _) (h1 g hg)
  have hI3 := hsq N3 C3 (hm 3 _) (h3 g hg)
  have hpt : ∀ s ∈ Ioo 0 S, (eLpNorm (fun x : Plane => gU g a (s, x)) 2 volume ^ 2 +
      eLpNorm (fun x : Plane => s • fderiv ℝ (gU g a) (s, x) es) 2 volume ^ 2) *
        ENNReal.ofReal s⁻¹ ≤
      3 * (N1 s ^ 2 * ENNReal.ofReal s⁻¹) + 8 * (N3 s ^ 2 * ENNReal.ofReal s⁻¹) := by
    intro s hs
    have hN : eLpNorm (fun x : Plane => gU g a (s, x)) 2 volume ≤ N1 s := by
      rw [eLpNorm_gU hg a hs.1, hN1]
      dsimp only
      rw [he1]
      exact mul_le_mul' le_rfl (eLpNorm_word_le_gradNorm _ [a] rfl)
    have hM : eLpNorm (fun x : Plane => s • fderiv ℝ (gU g a) (s, x) es) 2 volume ≤
        N1 s + 2 * N3 s := by
      refine (eLpNorm_sds_wt_le (contDiffOn_dheatField hg (s + 1) [a])
        ⟨hs.1, lt_add_one s⟩).trans (add_le_add hN ?_)
      rw [hN3]
      dsimp only
      rw [he3, mul_left_comm]
      refine mul_le_mul' le_rfl ?_
      have heq : (fun x : Plane => fderiv ℝ (iterD ex [a] (heatField g)) (s, x) es) =
          ∑ l : Fin 2, iterD e [l, l, a] (heat s g) := by
        funext x
        rw [fderiv_es_dheatField hg hs.1, Finset.sum_apply]
        exact Finset.sum_congr rfl fun l _ => congrFun (dheatField_slice hg [l, l, a] hs.1) x
      rw [heq]
      refine (eLpNorm_sum_le one_le_two).trans ?_
      · rw [Fin.sum_univ_two, two_mul]
        exact add_le_add (eLpNorm_word_le_gradNorm _ _ rfl) (eLpNorm_word_le_gradNorm _ _ rfl)
    have h2 : ∀ a b : ℝ≥0∞, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b => by
      have := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := 2) one_le_two
      norm_num at this
      exact this
    have hsum : eLpNorm (fun x : Plane => gU g a (s, x)) 2 volume ^ 2 +
        eLpNorm (fun x : Plane => s • fderiv ℝ (gU g a) (s, x) es) 2 volume ^ 2 ≤
        3 * N1 s ^ 2 + 8 * N3 s ^ 2 := by
      refine (add_le_add (pow_le_pow_left' hN 2) ((pow_le_pow_left' hM 2).trans (h2 _ _))).trans
        (le_of_eq ?_)
      ring
    refine (mul_le_mul' hsum le_rfl).trans_eq ?_
    ring
  refine (setLIntegral_mono' measurableSet_Ioo hpt).trans ?_
  have hwm : AEMeasurable (fun s : ℝ => ENNReal.ofReal s⁻¹) (volume.restrict (Ioo 0 S)) :=
    (by fun_prop : Measurable fun s : ℝ => ENNReal.ofReal s⁻¹).aemeasurable
  rw [lintegral_add_left' (f := fun s => 3 * (N1 s ^ 2 * ENNReal.ofReal s⁻¹))
      ((((hm 1 _).pow_const 2).mul hwm).const_mul _),
    lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]
  refine (add_le_add (mul_le_mul' le_rfl hI1) (mul_le_mul' le_rfl hI3)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul' (ENNReal.coe_le_coe.2 le_add_self) le_rfl)
  push_cast
  ring

/-- Linearity of `gU` in the data, on slices. -/
theorem gU_sub (hg : MemLp g 2 volume) (hg' : MemLp g' 2 volume) (a : Fin 2) {s : ℝ}
    (hs : 0 < s) (x : Plane) : gU (g - g') a (s, x) = gU g a (s, x) - gU g' a (s, x) := by
  have key : ∀ f : Plane → ℂ, MemLp f 2 volume →
      gU f a (s, x) = s ^ (1 / 2 : ℝ) • fderiv ℝ (heat s f) x (e a) := fun f hf =>
    congrArg (s ^ (1 / 2 : ℝ) • ·) (congrFun (dheatField_slice hf [a] hs) x)
  have hA := Heat.heatAdm_of_memLp one_le_two hg
  have hA' := Heat.heatAdm_of_memLp one_le_two hg'
  have h : heat s (g - g') = heat s g - heat s g' := funext fun y => Heat.heat_sub hA hA' hs y
  rw [key g hg, key g' hg', key _ (hg.sub hg'), h,
    fderiv_sub ((Heat.differentiable_heat hA hs) x) ((Heat.differentiable_heat hA' hs) x),
    _root_.sub_apply, smul_sub]

/-! ### The magnetic field -/

/-- The coefficient with `F_{al} = κ_{al} F_{12}`. -/
@[expose] noncomputable def κ (a l : Fin 2) : ℝ := if a = l then 0 else if a = 0 then 1 else -1

theorem abs_κ_le (a l : Fin 2) : |κ a l| ≤ 1 := by
  unfold κ
  split_ifs <;> simp

theorem curv_eq_κ (A : HPlane → HPlane →L[ℝ] ℝ) (a l : Fin 2) :
    curv A (ex a) (ex l) = fun z => κ a l * magField A z := by
  funext z
  fin_cases a <;> fin_cases l <;> simp [κ, magField, curv]

/-- `‖F(s)‖_∞ ≤ s^{-1/2} ‖F̄‖₂` and `‖∂F(s)‖_∞ ≤ 2 s^{-1} ‖F̄‖₂` for the heat extension. -/
theorem heat_F_bounds {F : Plane → ℝ} (hF : MemLp F 2 volume) {s : ℝ} (hs : 0 < s) (j : Fin 2) :
    eLpNorm (heat s F) ⊤ volume ≤ ENNReal.ofReal (s ^ (-(1 / 2) : ℝ)) * eLpNorm F 2 volume ∧
    eLpNorm (fun x => fderiv ℝ (heat s F) x (e j)) ⊤ volume ≤
      ENNReal.ofReal (2 * s ^ (-1 : ℝ)) * eLpNorm F 2 volume := by
  refine ⟨?_, ?_⟩
  · have h := Heat.eLpNorm_heat_le hF.aestronglyMeasurable hs (σ := 2) (p := ⊤) one_le_two le_top
    have he : -((((2 : ℝ≥0∞))⁻¹).toReal - (((⊤ : ℝ≥0∞))⁻¹).toReal) = -(1 / 2) := by norm_num
    rwa [he] at h
  · have h := Heat.eLpNorm_fderiv_heat_le hF.aestronglyMeasurable hs (σ := 2) (p := ⊤) one_le_two
      le_top j
    have he : -(1 / 2) - ((((2 : ℝ≥0∞))⁻¹).toReal - (((⊤ : ℝ≥0∞))⁻¹).toReal) = (-1 : ℝ) := by
      norm_num
    rwa [he] at h

/-- `‖-2i ∑ c_i U_i‖₂ ≤ 2 ∑ ‖c_i‖_∞ ‖U_i‖₂`. -/
theorem eLpNorm_source_le {ι : Type*} [Fintype ι] (c : ι → Plane → ℝ) (U : ι → Plane → ℂ)
    (α : ι → ℝ≥0∞) (hc : ∀ i, Continuous (c i))
    (hα : ∀ i, eLpNorm (c i) ⊤ volume ≤ α i) :
    eLpNorm (fun x => -2 * Complex.I * ∑ i, (c i x : ℂ) * U i x) 2 volume ≤
      2 * ∑ i, α i * eLpNorm (U i) 2 volume := by
  have heq : (fun x => -2 * Complex.I * ∑ i, (c i x : ℂ) * U i x) =
      (-2 * Complex.I) • ∑ i, fun x => (c i x : ℂ) * U i x := by
    funext x
    simp [Finset.sum_apply]
  rw [heq, eLpNorm_const_smul]
  have h2 : ‖(-2 * Complex.I : ℂ)‖ₑ = 2 := by
    rw [← ofReal_norm]
    norm_num
  rw [h2]
  refine mul_le_mul' le_rfl ((eLpNorm_sum_le one_le_two).trans
    (Finset.sum_le_sum fun i _ => ?_))
  have h := eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm (μ := volume) (f := U i)
    (φ := fun x => (c i x : ℂ)) 2 (Complex.continuous_ofReal.comp (hc i)).aestronglyMeasurable
  have hn : eLpNorm (fun x => (c i x : ℂ)) ⊤ volume = eLpNorm (c i) ⊤ volume :=
    eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp (hc i)).aestronglyMeasurable
      (hc i).aestronglyMeasurable (Eventually.of_forall fun x => Complex.norm_real _)
  rw [hn] at h
  exact h.trans (mul_le_mul' (hα i) le_rfl)

end FreqEnv

end Magnetic
