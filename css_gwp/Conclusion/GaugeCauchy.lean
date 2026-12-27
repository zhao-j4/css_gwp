module

public import css_gwp.Conclusion.Defs
public import css_gwp.Conclusion.Heat
import css_gwp.Conclusion.Weak
import css_gwp.Conclusion.Elec
import css_gwp.Conclusion.ElecPotential
import css_gwp.Gauge.Potentials.DivX
import css_gwp.Picard.Path.Slices
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Convergence of the gauge transformations to DeTurck gauge (Section 11)

`ct_gauge_cauchy`: for smooth solutions in caloric-temporal gauge whose data converge, the gauge
transformations to DeTurck gauge are Cauchy in `C_t([0, T] → H²)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-! ### The heat operator on a path -/

/-- `(∂_t - Δ) χ`, as a path in `C^∞([0, T]; H^∞)`. -/
private noncomputable def gcSource (T : ℝ) (χ : HPlane → ℝ) : HPlane → ℝ := fun z =>
  tderiv T χ z - ∑ l, sderiv l (sderiv l χ) z

private theorem gcSource_path {T : ℝ} (hT : 0 < T) {χ : HPlane → ℝ} (hχ : HinfPath T χ) :
    HinfPath T (gcSource T χ) := by
  have h : HinfPath T fun z => sderiv 0 (sderiv 0 χ) z + sderiv 1 (sderiv 1 χ) z :=
    ((hχ.sderiv hT 0).sderiv hT 0).add ((hχ.sderiv hT 1).sderiv hT 1)
  have e1 : gcSource T χ = fun z => tderiv T χ z -
      (sderiv 0 (sderiv 0 χ) z + sderiv 1 (sderiv 1 χ) z) := by
    funext z
    simp only [gcSource, Fin.sum_univ_two]
  rw [e1]
  exact (hχ.tderiv hT).sub h

private theorem gcSource_eq {T : ℝ} (hT : 0 < T) {χ : HPlane → ℝ} (hχ : HinfPath T χ) :
    ∀ z ∈ slab T, fderiv ℝ χ z es - lap ex χ z = gcSource T χ z := by
  intro z hz
  have hop : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have h2 : ∀ l, sderiv l (sderiv l χ) z = fderiv ℝ (fun y => fderiv ℝ χ y (ex l)) z (ex l) := by
    intro l
    rw [sderiv_eq (hχ.sderiv hT l).1 l z hz]
    have e1 : sderiv l χ =ᶠ[𝓝 z] fun y => fderiv ℝ χ y (ex l) := by
      filter_upwards [hop.mem_nhds hz] with y hy
      exact sderiv_eq hχ.1 l y hy
    rw [e1.fderiv_eq]
  unfold gcSource lap
  rw [tderiv_eq hχ.1 z hz]
  simp only [h2]

/-- The heat operator of a difference. -/
private theorem gc_heat_sub {T : ℝ} {u v : HPlane → ℝ} (hu : HinfPath T u) (hv : HinfPath T v) :
    ∀ z ∈ slab T, fderiv ℝ (fun y => u y - v y) z es - lap ex (fun y => u y - v y) z =
      (fderiv ℝ u z es - lap ex u z) - (fderiv ℝ v z es - lap ex v z) := by
  intro z hz
  have hop : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hsub : slab T ⊆ Icc 0 T ×ˢ (univ : Set Plane) := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hc : ∀ {w : HPlane → ℝ}, HinfPath T w → ∀ y ∈ slab T, ContDiffAt ℝ ∞ w y :=
    fun hw y hy => (hw.1.mono hsub).contDiffAt (hop.mem_nhds hy)
  have hd : ∀ {w : HPlane → ℝ}, HinfPath T w → ∀ y ∈ slab T, DifferentiableAt ℝ w y :=
    fun hw y hy => (hc hw y hy).differentiableAt (by simp)
  have hsub1 : ∀ y ∈ slab T, ∀ d, fderiv ℝ (fun y => u y - v y) y d =
      fderiv ℝ u y d - fderiv ℝ v y d := by
    intro y hy d
    rw [fderiv_fun_sub (hd hu y hy) (hd hv y hy)]
    rfl
  have hd2 : ∀ {w : HPlane → ℝ}, HinfPath T w → ∀ d,
      DifferentiableAt ℝ (fun y => fderiv ℝ w y d) z := fun hw d =>
    (((hc hw z hz).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt
      (by simp)
  have hlap : lap ex (fun y => u y - v y) z = lap ex u z - lap ex v z := by
    unfold lap
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have e1 : (fun y => fderiv ℝ (fun y => u y - v y) y (ex l)) =ᶠ[𝓝 z]
        fun y => fderiv ℝ u y (ex l) - fderiv ℝ v y (ex l) := by
      filter_upwards [hop.mem_nhds hz] with y hy
      exact hsub1 y hy _
    rw [e1.fderiv_eq, fderiv_fun_sub (hd2 hu _) (hd2 hv _)]
    rfl
  rw [hsub1 z hz, hlap]
  ring

/-! ### The norm of the source -/

/-- `‖∂^j a_j‖_{H¹}` in terms of the first two derivatives of `a`. -/
private theorem gc_hNorm_div {a : Fin 2 → Plane → ℝ} (ha : ∀ k, ContDiff ℝ ∞ (a k)) :
    hNorm 1 (fun x => ∑ j, fderiv ℝ (a j) x (e j)) ≤
      2 * ∑ k, (gradNorm 1 2 (a k) + gradNorm 2 2 (a k)) := by
  have hd : ∀ (k j : Fin 2), ContDiff ℝ ∞ fun x => fderiv ℝ (a k) x (e j) := fun k j =>
    ((ha k).fderiv_right (by simp)).clm_apply contDiff_const
  have g1 : ∀ k j : Fin 2, eLpNorm (fun x => fderiv ℝ (a k) x (e j)) 2 volume ≤
      gradNorm 1 2 (a k) := by
    intro k j
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun J : Fin 1 → Fin 2 => eLpNorm (iterD e (List.ofFn J) (a k)) 2 volume)
      (a := fun _ => j) (fun _ _ => zero_le) (Finset.mem_univ fun _ => j))
    simp only [List.ofFn_succ, List.ofFn_zero]
    rfl
  have g2 : ∀ k i j : Fin 2,
      eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ (a k) y (e j)) x (e i)) 2 volume ≤
      gradNorm 2 2 (a k) := by
    intro k i j
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun J : Fin 2 → Fin 2 => eLpNorm (iterD e (List.ofFn J) (a k)) 2 volume)
      (a := ![i, j]) (fun _ _ => zero_le) (Finset.mem_univ ![i, j]))
    simp only [List.ofFn_succ, List.ofFn_zero]
    rfl
  have h0 : gradNorm 0 2 (fun x => ∑ j, fderiv ℝ (a j) x (e j)) ≤ ∑ k, gradNorm 1 2 (a k) := by
    have e0 : gradNorm 0 2 (fun x => ∑ j, fderiv ℝ (a j) x (e j)) =
        eLpNorm ((fun x => fderiv ℝ (a 0) x (e 0)) + fun x => fderiv ℝ (a 1) x (e 1)) 2 volume := by
      simp only [gradNorm, Finset.univ_unique, List.ofFn_zero, Finset.sum_singleton,
        Fin.sum_univ_two]
      rfl
    rw [e0, Fin.sum_univ_two]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add (g1 0 0) (g1 1 1))
  have h1 : gradNorm 1 2 (fun x => ∑ j, fderiv ℝ (a j) x (e j)) ≤
      2 * ∑ k, gradNorm 2 2 (a k) := by
    refine (Finset.sum_le_card_nsmul _ _ (∑ k, gradNorm 2 2 (a k)) fun J _ => ?_).trans
      (le_of_eq (by simp [mul_add]))
    have e1 : iterD e (List.ofFn J) (fun x => ∑ j, fderiv ℝ (a j) x (e j)) =
        (fun x => fderiv ℝ (fun y => fderiv ℝ (a 0) y (e 0)) x (e (J 0))) +
          fun x => fderiv ℝ (fun y => fderiv ℝ (a 1) y (e 1)) x (e (J 0)) := by
      simp only [List.ofFn_succ, List.ofFn_zero]
      funext x
      change fderiv ℝ (fun x => ∑ j, fderiv ℝ (a j) x (e j)) x (e (J 0)) = _
      rw [fderiv_fun_sum fun j _ => (hd j j).differentiable (by simp) x, _root_.sum_apply,
        Fin.sum_univ_two]
      rfl
    rw [e1, Fin.sum_univ_two]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add (g2 0 _ 0) (g2 1 _ 1))
  rw [hNorm, Finset.sum_range_succ, Finset.sum_range_one]
  refine (add_le_add h0 h1).trans ?_
  rw [Finset.sum_add_distrib, mul_add]
  exact add_le_add (le_mul_of_one_le_left' one_le_two) le_rfl

/-- The triangle inequality for `‖·‖_{H¹}` and smooth functions. -/
private theorem gc_hNorm_sub {f g : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    hNorm 1 (fun x => f x - g x) ≤ hNorm 1 f + hNorm 1 g := by
  have h0 : gradNorm 0 2 (fun x => f x - g x) ≤ gradNorm 0 2 f + gradNorm 0 2 g := by
    simp only [gradNorm, Finset.univ_unique, List.ofFn_zero, Finset.sum_singleton]
    exact eLpNorm_sub_le (f := f) (g := g) one_le_two
  have h1 : gradNorm 1 2 (fun x => f x - g x) ≤ gradNorm 1 2 f + gradNorm 1 2 g := by
    unfold gradNorm
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun J _ => ?_
    have e1 : iterD e (List.ofFn J) (fun x => f x - g x) =
        iterD e (List.ofFn J) f - iterD e (List.ofFn J) g := by
      simp only [List.ofFn_succ, List.ofFn_zero]
      funext x
      change fderiv ℝ (fun x => f x - g x) x (e (J 0)) = _
      rw [fderiv_fun_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
      rfl
    rw [e1]
    exact eLpNorm_sub_le one_le_two
  simp only [hNorm, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  refine (add_le_add h0 h1).trans (le_of_eq ?_)
  ring

/-! ### The electric field -/

/-- The `L²` norm of the slices of a function continuous on the slab is measurable in time. -/
private theorem gc_aemeasurable {T : ℝ} {h : HPlane → ℝ} (hh : ContinuousOn h (slab T)) :
    AEMeasurable (fun r => eLpNorm (fun x => h (r, x)) 2 volume) (volume.restrict (Ioo 0 T)) := by
  have hm : AEMeasurable h ((volume.restrict (Ioo 0 T)).prod (volume : Measure Plane)) := by
    have e1 : (volume.restrict (Ioo (0 : ℝ) T)).prod (volume : Measure Plane) =
        (volume : Measure HPlane).restrict (slab T) := by
      conv_lhs => rw [← Measure.restrict_univ (μ := (volume : Measure Plane))]
      rw [Measure.prod_restrict]
      rfl
    rw [e1]
    exact hh.aemeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
  have h2 : AEMeasurable (fun z : HPlane => ‖h z‖ₑ ^ 2)
      ((volume.restrict (Ioo 0 T)).prod (volume : Measure Plane)) := hm.eNorm.pow_const 2
  have h3 := (h2.lintegral_prod_right'.pow_const (1 / 2 : ℝ))
  refine h3.congr (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => ?_)
  have hc : Continuous fun x : Plane => h (r, x) :=
    hh.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨hr, mem_univ x⟩
  dsimp only
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hc.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]

/-- The electric field at heat-time `0` is continuous on the open slab. -/
private theorem gc_continuousOn_elec {lam T S : ℝ} (hS : 0 < S) {A : DConn} {φ : DSpace → ℂ}
    {X : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X) (j : Fin 2) :
    ContinuousOn (fun z : HPlane => A.elec z.1 0 j z.2) (slab T) := by
  have hop : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hmaps : MapsTo (fun y : HPlane => ((0 : ℝ), y)) (slab T) (dboxClosed T S) :=
    fun y hy => ⟨⟨le_rfl, hS.le⟩, Ioo_subset_Icc_self hy.1, mem_univ _⟩
  have hA : ContDiffOn ℝ ∞ (fun y : HPlane => A (0, y)) (slab T) :=
    h.smooth_A.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmaps
  have hc : ∀ w : HPlane, ContDiffOn ℝ ∞ (fun y => A.atS 0 y w) (slab T) := fun w =>
    hA.clm_apply contDiffOn_const
  have hd : ∀ w v : HPlane, ContinuousOn (fun z => fderiv ℝ (fun y => A.atS 0 y w) z v)
      (slab T) := fun w v =>
    ((hc w).continuousOn_fderiv_of_isOpen hop (by simp)).clm_apply continuousOn_const
  exact (hd (ex j) es).sub (hd es (ex j))

/-! ### The main result -/

/-- The gauge transformations from caloric-temporal gauge to DeTurck gauge of a sequence of
smooth solutions with convergent data are Cauchy in `C_t([0, T] → H²)`. -/
theorem ct_gauge_cauchy {lam T S Γ : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S)
    {A : ℕ → DConn} {φ : ℕ → DSpace → ℂ} {X : ℕ → ℝ → ℝ → FEConfig} {X₀ : FEConfig}
    (h : IsSmoothCTSeq lam T S Γ A φ X X₀) {χ : ℕ → HPlane → ℝ}
    (hχ : ∀ n, IsGaugeToDT T (A n) (χ n)) :
    Tendsto (fun p : ℕ × ℕ => ⨆ t ∈ Icc 0 T,
      hNorm 2 (fun x : Plane => χ p.1 (t, x) - χ p.2 (t, x))) atTop (𝓝 0) := by
  obtain ⟨Ce, hCe⟩ := at_le_elec hS
  obtain ⟨K, hK⟩ := heat_hTwo
  set D : ℕ × ℕ → ℝ≥0∞ := fun p => ⨆ t ∈ Icc 0 T, distPathE0 2 1 S (X p.1 t 0) (X p.2 t 0)
    ((A p.1).slice t) ((A p.2).slice t) (dslice (φ p.1) t) (dslice (φ p.2) t) with hD
  set I : Fin 2 → ℕ × ℕ → ℝ≥0∞ := fun j p => ∫⁻ t in Ioo 0 T,
    eLpNorm (fun x => (A p.1).elec t 0 j x - (A p.2).elec t 0 j x) 2 volume ^ 2 with hI
  have hD0 : Tendsto D atTop (𝓝 0) :=
    ct_weak_cauchy hlam hT hS (by norm_num : 1 ≤ 1) one_le_two le_rfl h
  have hI0 : ∀ j, Tendsto (I j) atTop (𝓝 0) := fun j => ct_elec_cauchy hlam hT hS h j
  set B : ℕ × ℕ → ℝ≥0∞ := fun p =>
    (8 * ENNReal.ofReal T) * D p ^ 2 + 4 * (Ce : ℝ≥0∞) ^ 2 * (I 0 p + I 1 p) with hB
  have hB0 : Tendsto B atTop (𝓝 0) := by
    have h1 : Tendsto (fun p => (8 * ENNReal.ofReal T) * D p ^ 2) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow (n := 2) hD0)
        (a := 8 * ENNReal.ofReal T)
        (Or.inr (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top))
      simpa using this
    have h2 : Tendsto (fun p => 4 * (Ce : ℝ≥0∞) ^ 2 * (I 0 p + I 1 p)) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul ((hI0 0).add (hI0 1)) (a := 4 * (Ce : ℝ≥0∞) ^ 2)
        (Or.inr (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
          (ENNReal.pow_ne_top ENNReal.coe_ne_top)))
      simpa using this
    simpa using h1.add h2
  -- the bound at fixed indices
  have main : ∀ p : ℕ × ℕ, (⨆ t ∈ Icc 0 T,
      hNorm 2 (fun x : Plane => χ p.1 (t, x) - χ p.2 (t, x))) ≤
      (K * ENNReal.ofReal (Real.exp T) * B p) ^ (1 / 2 : ℝ) := by
    intro p
    obtain ⟨n, m⟩ := p
    have hn := hχ n
    have hm := hχ m
    have hsn := h.sol n
    have hsm := h.sol m
    set f : HPlane → ℝ := fun z => gcSource T (χ n) z - gcSource T (χ m) z with hf
    have hfp : HinfPath T f := (gcSource_path hT hn.path).sub (gcSource_path hT hm.path)
    have heq : ∀ z ∈ slab T, fderiv ℝ (fun y => χ n y - χ m y) z es -
        lap ex (fun y => χ n y - χ m y) z = f z := by
      intro z hz
      rw [gc_heat_sub hn.path hm.path z hz, gcSource_eq hT hn.path z hz,
        gcSource_eq hT hm.path z hz]
    have hpt : ∀ r ∈ Ioo 0 T, hNorm 1 (fun x : Plane => f (r, x)) ^ 2 ≤
        8 * D (n, m) ^ 2 + 4 * (Ce : ℝ≥0∞) ^ 2 *
          (eLpNorm (fun x => (A n).elec r 0 0 x - (A m).elec r 0 0 x) 2 volume ^ 2 +
            eLpNorm (fun x => (A n).elec r 0 1 x - (A m).elec r 0 1 x) 2 volume ^ 2) := by
      intro r hr
      have hr' := Ioo_subset_Icc_self hr
      have hsl : ∀ (A' : DConn) (φ' : DSpace → ℂ) (X' : ℝ → ℝ → FEConfig),
          IsSmoothCT lam T S A' φ' X' → ∀ s ∈ Icc 0 S, ∀ v : DSpace,
          ContDiff ℝ ∞ fun x : Plane => A' (s, (r, x)) v := by
        intro A' φ' X' h' s hs v
        exact contDiffOn_univ.1 ((h'.dp.smooth_A.clm_apply contDiffOn_const).comp
          (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
          fun x _ => ⟨hs, hr', mem_univ x⟩)
      have hSS : S ∈ Icc 0 S := ⟨hS.le, le_rfl⟩
      have h0S : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
      set a : Fin 2 → Plane → ℝ := fun k x => (A n).pot r S k x - (A m).pot r S k x with ha
      have hpn : ∀ k, ContDiff ℝ ∞ ((A n).pot r S k) := fun k => hsl _ _ _ hsn S hSS (dx k)
      have hpm : ∀ k, ContDiff ℝ ∞ ((A m).pot r S k) := fun k => hsl _ _ _ hsm S hSS (dx k)
      have hac : ∀ k, ContDiff ℝ ∞ (a k) := fun k => (hpn k).sub (hpm k)
      set P : Plane → ℝ := fun x => ∑ j, fderiv ℝ (a j) x (e j) with hP
      set Q : Plane → ℝ := fun x => A n (0, (r, x)) dt - A m (0, (r, x)) dt with hQ
      have hPc : ContDiff ℝ ∞ P := ContDiff.sum fun j _ =>
        ((hac j).fderiv_right (by simp)).clm_apply contDiff_const
      have hQc : ContDiff ℝ ∞ Q := (hsl _ _ _ hsn 0 h0S dt).sub (hsl _ _ _ hsm 0 h0S dt)
      have hfPQ : (fun x : Plane => f (r, x)) = fun x => P x - Q x := by
        funext x
        have hz : ((r, x) : HPlane) ∈ slab T := ⟨hr, mem_univ x⟩
        have e1 := (gcSource_eq hT hn.path _ hz).symm.trans (hn.heat _ hz)
        have e2 := (gcSource_eq hT hm.path _ hz).symm.trans (hm.heat _ hz)
        have d1 := IsSmoothDP.divX_eq hT hS hsn.dp hsn.gauge.caloric hr' h0S x
        have d2 := IsSmoothDP.divX_eq hT hS hsm.dp hsm.gauge.caloric hr' h0S x
        have dP : P x = (A n).divX r S x - (A m).divX r S x := by
          simp only [hP, DConn.divX, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ha]
          dsimp only
          rw [fderiv_fun_sub ((hpn j).differentiable (by simp) x)
            ((hpm j).differentiable (by simp) x)]
          rfl
        simp only [hf, e1, e2, d1, d2, dP, hQ]
        ring
      have hPle : hNorm 1 P ≤ 2 * D (n, m) := by
        refine (gc_hNorm_div hac).trans (mul_le_mul_right ?_ _)
        refine le_trans ?_ (le_iSup₂ (f := fun t (_ : t ∈ Icc 0 T) =>
          distPathE0 2 1 S (X n t 0) (X m t 0) ((A n).slice t) ((A m).slice t)
            (dslice (φ n) t) (dslice (φ m) t)) r hr')
        have e1 : ∑ k, (gradNorm 1 2 (a k) + gradNorm 2 2 (a k)) =
            ∑ i ∈ Finset.range (1 + 1), ∑ k, gradNorm (i + 1) 2
              fun x => (A n).slice r S x (e k) - (A m).slice r S x (e k) := by
          rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_add_distrib]
          rfl
        rw [e1]
        unfold distPathE0
        exact (le_add_self.trans le_add_self).trans le_self_add
      have hQle : hNorm 1 Q ≤ Ce * ∑ j,
          eLpNorm (fun x => (A n).elec r 0 j x - (A m).elec r 0 j x) 2 volume :=
        hCe lam T (A n) (A m) (φ n) (φ m) (X n) (X m) r hT hsn hsm hr
      rw [hfPQ]
      have hsum := (gc_hNorm_sub hPc hQc).trans (add_le_add hPle hQle)
      refine (pow_le_pow_left' hsum 2).trans ?_
      rw [Fin.sum_univ_two]
      have sq : ∀ u v : ℝ≥0∞, (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
        intro u v
        have := ENNReal.rpow_add_le_mul_rpow_add_rpow u v (p := 2) one_le_two
        norm_num at this
        exact this
      refine (sq _ _).trans ?_
      rw [mul_pow, mul_pow]
      set u := eLpNorm (fun x => (A n).elec r 0 0 x - (A m).elec r 0 0 x) 2 volume
      set v := eLpNorm (fun x => (A n).elec r 0 1 x - (A m).elec r 0 1 x) 2 volume
      refine (mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right (sq u v) _)) _).trans
        (le_of_eq ?_)
      ring
    have hint : ∫⁻ r in Ioo 0 T, hNorm 1 (fun x : Plane => f (r, x)) ^ 2 ≤ B (n, m) := by
      refine (setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall hpt)).trans ?_
      have hm0 : AEMeasurable (fun r =>
          eLpNorm (fun x => (A n).elec r 0 0 x - (A m).elec r 0 0 x) 2 volume ^ 2)
          (volume.restrict (Ioo 0 T)) :=
        (gc_aemeasurable ((gc_continuousOn_elec hS hsn.dp 0).sub
          (gc_continuousOn_elec hS hsm.dp 0))).pow_const 2
      rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)),
        lintegral_add_left' hm0, setLIntegral_const, Real.volume_Ioo, sub_zero]
      exact le_of_eq (by simp only [hB, hI]; ring)
    refine iSup₂_le fun t ht => ?_
    have h2 := hK T _ f hT (hn.path.sub hm.path) hfp heq
      (fun x => by rw [hn.init, hm.init, sub_zero]) t ht
    have h3 := h2.trans (mul_le_mul_right hint _)
    have h4 := ENNReal.rpow_le_rpow h3 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← ENNReal.rpow_two, ← ENNReal.rpow_mul,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at h4
  have hlim : Tendsto (fun p => (K * ENNReal.ofReal (Real.exp T) * B p) ^ (1 / 2 : ℝ))
      atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul hB0 (a := K * ENNReal.ofReal (Real.exp T))
      (Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top))
    rw [mul_zero] at h1
    have h2 := h1.ennrpow_const (1 / 2 : ℝ)
    rwa [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) main

end Magnetic
