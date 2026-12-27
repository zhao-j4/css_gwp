module

public import css_gwp.Caloric.Existence.Assembly
public import css_gwp.Caloric.Existence.Main
public import css_gwp.Caloric.Energy
public import css_gwp.Caloric.ScalarData

/-!
The uniform `L²` bound for the covariant derivative, by the parabolic maximum principle applied
to `𝐃_j φ`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic.Existence

open Magnetic.Heat

variable {X : FEConfig} {S : ℝ}

/-- If `𝐃_j φ(s)` is bounded in `L⁴ + L²` uniformly in `s` and has trace `𝐃_j φ̄`, then it is
bounded in `L²` uniformly in `s`. -/
theorem exists_bound_covD {X : FEConfig} {S : ℝ} (hS : 0 < S) (hX : X.IsCoulomb) {φ : HPlane → ℂ}
    (hφs : ContDiffOn ℝ ∞ φ (slab S)) (heq : ∀ z ∈ slab S, parOp (heatConn X.a) φ z = 0)
    {M3 : ℝ≥0∞} (hM3t : M3 ≠ ⊤)
    (hsp : ∀ j, ∀ r ∈ Ioo 0 S, Split M3 fun x => covD (heatConn X.a) (ex j) φ (r, x))
    (htrψ : ∀ j, HasTrace 2 (covD (heatConn X.a) (ex j) φ) (X.Dφ j)) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ s ∈ Ioo 0 S, ∀ j,
      eLpNorm (fun x : Plane => covD (heatConn X.a) (ex j) φ (s, x)) 2 volume ≤ M := by
  have hopen := isOpen_slab' S
  have hslab : MeasurableSet (slab S) := measurableSet_Ioo.prod MeasurableSet.univ
  set c : ℝ≥0∞ := ENNReal.ofReal (max 1 S) with hcdef
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc1 : 1 ≤ c := by
    rw [hcdef, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  set P : ℝ → ℝ → ℝ≥0∞ := fun r α => ENNReal.ofReal (r ^ (-α)) with hP
  have hpow : ∀ r ∈ Ioo 0 S, ∀ α β : ℝ, α ≤ β → β - α ≤ 1 → P r α ≤ c * P r β :=
    fun r hr α β h h' => rpow_le_max hr h h'
  have hslice : ∀ (f : HPlane → ℂ), ContinuousOn f (slab S) →
      ∀ r ∈ Ioo 0 S, Continuous fun x => f (r, x) := fun f hf r hr =>
    hf.comp_continuous (Continuous.prodMk_right r) fun y => ⟨hr, mem_univ _⟩
  have haem : ∀ f : HPlane → ℂ, ContinuousOn f (slab S) →
      AEMeasurable (fun z => ‖f z‖ₑ) (volume.restrict (slab S)) := fun f hf =>
    (hf.aestronglyMeasurable hslab).eNorm
  have hFm : MemLp X.F 2 volume := X.memLp_F
  have hadF : HeatAdm X.F := heatAdm_of_memLp one_le_two hFm
  have hym := isYM_heatConn hX S
  have hI0 : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo 0 S := Ioo_mem_nhdsGT hS
  set ψ : Fin 2 → HPlane → ℂ := fun j => covD (heatConn X.a) (ex j) φ with hψ
  have hψs : ∀ j, ContDiffOn ℝ ∞ (ψ j) (slab S) := fun j =>
    contDiffOn_covD hopen (heatConn_smooth X S) hφs (ex j)
  set F4 : ℝ≥0∞ := eLpNorm X.F 2 volume with hF4
  have hF4t : F4 ≠ ⊤ := hFm.eLpNorm_ne_top
  have hFi : ∀ r ∈ Ioo 0 S, ∀ x, ‖heat r X.F x‖ₑ ≤ P r (1 / 2) * F4 := by
    intro r hr x
    have h := enorm_heat_le_eLpNorm hr.1 one_le_two hFm.aestronglyMeasurable x
    have e : -((2 : ℝ≥0∞)⁻¹).toReal = -(1 / 2) := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
    rwa [e] at h
  have hF44 : ∀ r ∈ Ioo 0 S, eLpNorm (heat r X.F) 4 volume ≤ P r (1 / 4) * F4 := by
    intro r hr
    have h := eLpNorm_heat_le hFm.aestronglyMeasurable hr.1 (σ := 2) (p := 4) one_le_two
      (by norm_num)
    have e : -(((2 : ℝ≥0∞)⁻¹).toReal - ((4 : ℝ≥0∞)⁻¹).toReal) = -(1 / 4) := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
      norm_num
    rwa [e] at h
  have hcurv : ∀ z ∈ slab S, ∀ j l : Fin 2,
      ‖((curv (heatConn X.a) (ex j) (ex l) z : ℝ) : ℂ)‖ₑ ≤ ‖heat z.1 X.F z.2‖ₑ := by
    intro z hz j l
    have h01 : curv (heatConn X.a) (ex 0) (ex 1) z = heat z.1 X.F z.2 := magField_heatConn X hz
    have h10 : curv (heatConn X.a) (ex 1) (ex 0) z = -heat z.1 X.F z.2 := by
      rw [congrFun (curv_antisymm (heatConn X.a) (ex 1) (ex 0)) z, h01]
    have hn : ∀ t : ℝ, ‖((t : ℝ) : ℂ)‖ₑ = ‖t‖ₑ := fun t => by
      rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
    rw [hn]
    fin_cases j <;> fin_cases l <;> simp [h01, h10]
  set M5 : ℝ≥0∞ := c * F4 * M3 with hM5
  have hM5t : M5 ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hct hF4t) hM3t
  set M6 : ℝ≥0∞ := 16 * M5 with hM6
  have hM6t : M6 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hM5t
  refine ⟨eLpNorm (X.Dφ 0) 2 volume + eLpNorm (X.Dφ 1) 2 volume +
    M6 * ENNReal.ofReal (2 * S ^ (1 / 2 : ℝ)), ?_, fun s hs j => ?_⟩
  · exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨(X.memLp_Dφ 0).eLpNorm_ne_top,
      (X.memLp_Dφ 1).eLpNorm_ne_top⟩, ENNReal.mul_ne_top hM6t ENNReal.ofReal_ne_top⟩
  set Q : HPlane → ℂ := parOp (heatConn X.a) (ψ j) with hQ
  have hQe : ∀ z ∈ slab S, Q z = -2 * Complex.I *
      ∑ l, (curv (heatConn X.a) (ex j) (ex l) z : ℂ) * ψ l z := fun z hz =>
    parOp_covD hym hφs heq hz j
  have hQc : ContinuousOn Q (slab S) := by
    have h : ContinuousOn (fun z => -2 * Complex.I *
        ∑ l, (curv (heatConn X.a) (ex j) (ex l) z : ℂ) * ψ l z) (slab S) := by
      refine continuousOn_const.mul (continuousOn_finsetSum _ fun l _ => ?_)
      refine (Complex.continuous_ofReal.comp_continuousOn ?_).mul (hψs l).continuousOn
      exact (contDiffOn_curv hopen (heatConn_smooth X S) (ex j) (ex l)).continuousOn
    exact h.congr hQe
  obtain ⟨n, hnm, hne⟩ := exists_measurable_rep (S := S) (F := fun z => ‖Q z‖ₑ) (haem _ hQc)
  have hnn : ∀ᵐ r ∂(volume.restrict (Ioo 0 S)),
      eLpNorm (n r) 2 volume ≤ M6 * P r (1 / 2) := by
    filter_upwards [hne, ae_restrict_mem measurableSet_Ioo] with r hr hrS
    have mF : AEMeasurable (fun x => ‖heat r X.F x‖ₑ) volume :=
      (continuous_heat hadF hrS.1).aestronglyMeasurable.eNorm
    choose g4 g2' m4'' m2'' hbb n4'' n2'' using fun l => hsp l r hrS
    have hk : ∀ l : Fin 2, eLpNorm (fun x => ‖heat r X.F x‖ₑ * g4 l x +
        ‖heat r X.F x‖ₑ * g2' l x) 2 volume ≤ 2 * (M5 * P r (1 / 2)) := by
      intro l
      have m4' := m4'' l
      have m2' := m2'' l
      have n4' := n4'' l
      have n2' := n2'' l
      have h1 : eLpNorm (fun x => ‖heat r X.F x‖ₑ * g4 l x) 2 volume ≤ M5 * P r (1 / 2) := by
        refine (eLpNorm_mul_four_ennreal mF m4').trans ?_
        rw [eLpNorm_eNorm _ (continuous_heat hadF hrS.1).aestronglyMeasurable]
        refine (mul_le_mul' (hF44 r hrS) n4').trans ?_
        calc P r (1 / 4) * F4 * M3 ≤ (c * P r (1 / 2)) * F4 * M3 := by
              gcongr; exact hpow r hrS _ _ (by norm_num) (by norm_num)
          _ = M5 * P r (1 / 2) := by rw [hM5]; ring
      have h3 : eLpNorm (fun x => ‖heat r X.F x‖ₑ * g2' l x) 2 volume ≤ M5 * P r (1 / 2) := by
        have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (g := g2' l) (c := P r (1 / 2) * F4)
          (f := fun x => ‖heat r X.F x‖ₑ * g2' l x) (μ := volume) 2
          (mF.mul m2').aestronglyMeasurable (Eventually.of_forall fun x => by
            simp only [eNorm_eq_self]; exact mul_le_mul_left (hFi r hrS x) _)
        refine h.trans ((mul_le_mul_right n2' _).trans ?_)
        calc P r (1 / 2) * F4 * M3 = (1 * F4 * M3) * P r (1 / 2) := by ring
          _ ≤ M5 * P r (1 / 2) := by rw [hM5]; gcongr
      have m1 : AEStronglyMeasurable (fun x => ‖heat r X.F x‖ₑ * g4 l x) volume :=
        (mF.mul m4').aestronglyMeasurable
      have m3 : AEStronglyMeasurable (fun x => ‖heat r X.F x‖ₑ * g2' l x) volume :=
        (mF.mul m2').aestronglyMeasurable
      rw [two_mul]
      exact (eLpNorm_add_le one_le_two).trans (add_le_add h1 h3)
    set Z : Fin 2 → Plane → ℝ≥0∞ := fun l x => ‖heat r X.F x‖ₑ * g4 l x +
        ‖heat r X.F x‖ₑ * g2' l x with hZ
    have mZ : ∀ l, AEStronglyMeasurable (Z l) volume := fun l => by
      exact ((mF.mul (m4'' l)).add (mF.mul (m2'' l))).aestronglyMeasurable
    have hle : ∀ᵐ x, ‖n r x‖ₑ ≤ ‖((Z 0 + Z 1) + (Z 0 + Z 1)) x‖ₑ := by
      filter_upwards [hr, hbb 0, hbb 1] with x hx hb0 hb1
      simp only [eNorm_eq_self]
      have hz : ((r, x) : HPlane) ∈ slab S := ⟨hrS, mem_univ _⟩
      have h2n : ‖(-2 : ℂ) * Complex.I‖ₑ = 2 := by
        rw [← ofReal_norm, norm_mul, Complex.norm_I, mul_one, norm_neg, RCLike.norm_ofNat,
          ENNReal.ofReal_ofNat]
      have hb : ∀ l : Fin 2, ‖(curv (heatConn X.a) (ex j) (ex l) (r, x) : ℂ) * ψ l (r, x)‖ₑ ≤
          Z l x := by
        intro l
        rw [eNorm_mul]
        have hψl : ‖ψ l (r, x)‖ₑ ≤ g4 l x + g2' l x := by
          fin_cases l
          exacts [hb0, hb1]
        refine (mul_le_mul' (hcurv _ hz j l) hψl).trans_eq ?_
        simp only [hZ, mul_add]
      rw [← hx, hQe _ hz, eNorm_mul, h2n, two_mul, Fin.sum_univ_two]
      exact add_le_add ((eNorm_add_le _ _).trans (add_le_add (hb 0) (hb 1)))
        ((eNorm_add_le _ _).trans (add_le_add (hb 0) (hb 1)))
    refine (eLpNorm_mono_eNorm_ae (g := (Z 0 + Z 1) + (Z 0 + Z 1))
      ((hnm.comp measurable_prodMk_left).aemeasurable.aestronglyMeasurable) hle).trans ?_
    have h01 : eLpNorm (Z 0 + Z 1) 2 volume ≤ 4 * (M5 * P r (1 / 2)) := by
      refine (eLpNorm_add_le one_le_two).trans ((add_le_add (hk 0) (hk 1)).trans_eq (by ring))
    refine (eLpNorm_add_le one_le_two).trans ((add_le_add h01 h01).trans ?_)
    rw [hM6]
    calc _ = 8 * (M5 * P r (1 / 2)) := by ring
      _ ≤ 16 * (M5 * P r (1 / 2)) := by gcongr; norm_num
      _ = _ := by ring
  have htr1 : HasTrace 1 (ψ j) (X.Dφ j) := by
    intro K hK
    have hV : volume K ^ (1 / 2 : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK.measure_lt_top.ne
    have t := ENNReal.Tendsto.mul_const (b := volume K ^ (1 / 2 : ℝ)) (htrψ j K hK) (Or.inr hV)
    rw [zero_mul] at t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hI0] with t' ht'
    have mh : AEStronglyMeasurable (fun x => ψ j (t', x) - X.Dφ j x) volume :=
      (hslice _ (hψs j).continuousOn t' ht').aestronglyMeasurable.sub
        (X.memLp_Dφ j).aestronglyMeasurable
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict K) (p := 1) (q := 2)
      one_le_two mh.restrict
    rw [Measure.restrict_apply_univ] at h1
    refine h1.trans_eq ?_
    congr 2
    rw [ENNReal.toReal_one, ENNReal.toReal_ofNat]
    norm_num
  have hgrow : ExpGrowth S (ψ j) := expGrowth_of_split hM3t (fun r hr => hsp j r hr)
    ((hψs j).continuousOn.aestronglyMeasurable hslab)
  have hmax := parabolic_maximum_principle (S := S) (A := heatConn X.a) (Φ := ψ j)
    (Φ₀ := X.Dφ j) ((heatConn_smooth X S).of_le (by exact_mod_cast le_top))
    (contDiffOn_infty.1 (hψs j) 2) hgrow htr1 hs
  set d : Plane → ℝ≥0∞ := fun y => ‖X.Dφ j y‖ₑ with hd
  have hdm : AEMeasurable d volume := (X.memLp_Dφ j).aestronglyMeasurable.eNorm
  set W : Plane → ℝ≥0∞ := fun x => ∫⁻ r in Ioo 0 s, heatL (s - r) (n r) x with hW
  have hGm : Measurable fun q : ℝ × Plane => heatL (s - q.1) (n q.1) q.2 := by
    have hk : Measurable fun p : (ℝ × Plane) × Plane =>
        heatKernel (s - p.1.1) (p.1.2 - p.2) :=
      measurable_heatKernel_uncurry.comp (Measurable.prodMk
        (measurable_const.sub (measurable_fst.comp measurable_fst))
        ((measurable_snd.comp measurable_fst).sub measurable_snd))
    have h : Measurable fun p : (ℝ × Plane) × Plane =>
        ENNReal.ofReal (heatKernel (s - p.1.1) (p.1.2 - p.2)) * n p.1.1 p.2 :=
      hk.ennreal_ofReal.mul (hnm.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    exact h.lintegral_prod_right'
  have hWm : AEMeasurable W volume :=
    (hGm.comp measurable_swap).lintegral_prod_right'.aemeasurable
  have hle : ∀ x, ‖ψ j (s, x)‖ₑ ≤ heatL s d x + W x := by
    intro x
    refine (hmax x).trans (add_le_add le_rfl (le_of_eq ?_))
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hs.2.le) hne]
      with r hr
    refine le_antisymm (heatL_mono _ (hr.mono fun y hy => hy.le) x)
      (heatL_mono _ (hr.mono fun y hy => hy.ge) x)
  have hψm : AEStronglyMeasurable (fun x => ψ j (s, x)) volume :=
    (hslice _ (hψs j).continuousOn s hs).aestronglyMeasurable
  have hHm : AEStronglyMeasurable (heatL s d) volume :=
    (aemeasurable_heatL s hdm).aestronglyMeasurable
  change eLpNorm (fun x => ψ j (s, x)) 2 volume ≤ _
  refine (eLpNorm_mono_eNorm_ae (g := heatL s d + W) hψm
    (Eventually.of_forall fun x => by simpa only [Pi.add_apply, eNorm_eq_self] using hle x)).trans ?_
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
  · refine (eLpNorm_heatL_le hs.1 hdm one_le_two ENNReal.ofNat_ne_top).trans ?_
    rw [hd, eLpNorm_eNorm _ (X.memLp_Dφ j).aestronglyMeasurable]
    fin_cases j
    · exact le_self_add
    · exact le_add_self
  · refine (eLpNorm_lintegral_le hGm.aemeasurable (by norm_num) ENNReal.ofNat_ne_top).trans ?_
    have h1 : ∀ᵐ r ∂(volume.restrict (Ioo 0 s)),
        eLpNorm (fun x => heatL (s - r) (n r) x) 2 volume ≤ M6 * P r (1 / 2) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hs.2.le) hnn,
        ae_restrict_mem measurableSet_Ioo] with r hr hrs
      exact (eLpNorm_heatL_le (sub_pos.2 hrs.2) (hnm.comp measurable_prodMk_left).aemeasurable
        one_le_two ENNReal.ofNat_ne_top).trans hr
    refine (lintegral_mono_ae h1).trans ?_
    rw [lintegral_const_mul' _ _ hM6t]
    refine mul_le_mul_right ?_ _
    simp only [hP]
    rw [lintegral_rpow_neg_half hs.1.le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hs.1.le hs.2.le (by norm_num)) zero_le_two)

end Magnetic.Existence
