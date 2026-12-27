module

public import css_gwp.Tension.Main.Slices
public import css_gwp.Tension.MagneticField
public import css_gwp.Tension.HeatTools.Source
public import css_gwp.Magnetic.LinearDefs
import css_gwp.Tension.Ampere.Basic
import css_gwp.Tension.Slice.Restrict
import css_gwp.Caloric.DyadicSmoothing.Tools
import css_gwp.Caloric.GradientSmoothing.Tools
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The sources of the heat equation for the Ampère tension field

The Duhamel integrals of the sources of a smooth solution are those of the flow at a fixed time,
and they are continuous up to the heat-time `s = S`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {lam T S t : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}

/-- A slice gauge restricts to shorter intervals. -/
theorem IsSliceGauge.mono {B : HConn} {ψ : HPlane → ℂ} {a : ℝ → Plane → Plane →L[ℝ] ℝ}
    {u : ℝ → Plane → ℂ} (h : IsSliceGauge S B ψ a u) {r : ℝ} (hr : r ≤ S) :
    IsSliceGauge r B ψ a u :=
  { flow := by
      obtain ⟨T, hT, h1, h2⟩ := h.flow
      exact ⟨T, hr.trans_lt hT, h1, h2⟩
    smooth_a := fun s hs => h.smooth_a s (Ioc_subset_Ioc_right hr hs)
    smooth_u := fun s hs => h.smooth_u s (Ioc_subset_Ioc_right hr hs)
    gauge := fun s hs => h.gauge s (Ioc_subset_Ioc_right hr hs) }

/-- The restriction of a solution to a fixed time has the slices of the solution. -/
theorem IsSmoothDP.isSliceGauge_atT (h : IsSmoothDP lam T S A φ X) (ht : t ∈ Ioo 0 T) {r : ℝ}
    (hr : r ∈ Ioo 0 S) :
    IsSliceGauge r (A.atT t) (atTime φ t) (A.slice t) (dslice φ t) := by
  have hA : ContDiffOn ℝ ∞ A (dbox T S) := h.smooth_A.mono (dbox_subset_closed T S)
  have hφ : ContDiffOn ℝ ∞ φ (dbox T S) := h.smooth_φ.mono (dbox_subset_closed T S)
  have hA' : ContDiffOn ℝ ∞ (A.atT t) (slab S) :=
    (contDiffOn_atPt_dbox hA ht).clm_comp (contDiffOn_const (c := inST))
  have hu : ContDiffOn ℝ ∞ (atTime φ t) (slab S) := contDiffOn_atPt_dbox hφ ht
  have hicc : ∀ s ∈ Ioc 0 r, s ∈ Icc 0 S := fun s hs => ⟨hs.1.le, hs.2.trans hr.2.le⟩
  have ht' := Ioo_subset_Icc_self ht
  refine
    { flow := ⟨S, hr.2, hA', hu⟩
      smooth_a := fun s hs => h.contDiff_connSlice (hicc s hs) ht'
      smooth_u := fun s hs => h.contDiff_dslice (hicc s hs) ht'
      gauge := fun s _ => ⟨0, contDiff_const, ?_, ?_⟩ }
  · funext x
    ext v
    simp [gaugeA, sliceA, DConn.atT, DConn.slice, DConn.atS]
  · funext x
    simp [gaugeΦ, atTime, dslice]

/-- The higher and lower order terms of the Ampère tension field are the Duhamel integrals of the
sources of the flow. -/
theorem IsSmoothDP.amp_duhamel_eq (h : IsSmoothDP lam T S A φ X) (ht : t ∈ Ioo 0 T)
    {B : HConn} {ψ : HPlane → ℂ} (hg : IsSliceGauge S B ψ (A.slice t) (dslice φ t)) {s : ℝ}
    (hs : s ∈ Ioc 0 S) (j : Fin 2) (x : Plane) :
    ampHigh A φ t s j x = duhamel (fun w => (highSource B ψ j w : ℂ)) (s, x) ∧
      ampLow A φ t s j x = duhamel (fun w => (lowSource B ψ j w : ℂ)) (s, x) := by
  have key : ∀ r ∈ Ioo 0 s, ∀ y : Plane,
      highSource (A.atT t) (atTime φ t) j (r, y) = highSource B ψ j (r, y) ∧
        lowSource (A.atT t) (atTime φ t) j (r, y) = lowSource B ψ j (r, y) := by
    intro r hr y
    have hr' : r ∈ Ioo 0 S := ⟨hr.1, hr.2.trans_le hs.2⟩
    exact (h.isSliceGauge_atT ht hr').source_eq (hg.mono hr'.2.le) j (right_mem_Ioc.2 hr.1) y
  unfold ampHigh ampLow duhamel
  constructor
  · refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    dsimp only
    congr 1
    funext y
    rw [(key r hr y).1]
  · refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    dsimp only
    congr 1
    funext y
    rw [(key r hr y).2]

private theorem lintegral_bound_ne_top {S : ℝ} (hS : 0 < S) {f : ℝ → ℝ≥0∞} {K K' : ℝ≥0∞}
    (hK : K ≠ ⊤) (hK' : K' ≠ ⊤)
    (h : ∀ r ∈ Ioo 0 S, f r ≤ K + K' * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ))) :
    ∫⁻ r in Ioo 0 S, f r < ⊤ := by
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo h) ?_
  rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioo,
    lintegral_const_mul' _ _ hK', lintegral_Ioo_rpow_neg hS.le (by norm_num)]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top hK.lt_top ENNReal.ofReal_lt_top,
    ENNReal.mul_lt_top hK'.lt_top ENNReal.ofReal_lt_top⟩

/-- The sources of a caloric extension are integrable on `(0, S) × ℝ²`. -/
theorem IsSmoothExt.source_lintegral_lt_top (hlam : 0 < lam) {Y : FEConfig} {B : HConn}
    {ψ : HPlane → ℂ} (h : IsSmoothExt lam S Y B ψ) (j : Fin 2) :
    ∫⁻ r in Ioo 0 S, eLpNorm (fun x : Plane => (highSource B ψ j (r, x) : ℂ)) 1 volume < ⊤ ∧
      ∫⁻ r in Ioo 0 S, eLpNorm (fun x : Plane => (lowSource B ψ j (r, x) : ℂ)) 1 volume < ⊤ := by
  have hS := (h.basic hlam).1
  obtain ⟨T', hT', hB, hψ⟩ := h.exists_contDiffOn
  have hB' : ContDiffOn ℝ ∞ B (slab S) :=
    hB.mono (prod_mono (Ioo_subset_Ioo_right hT'.le) Subset.rfl)
  have hψ' : ContDiffOn ℝ ∞ ψ (slab S) :=
    hψ.mono (prod_mono (Ioo_subset_Ioo_right hT'.le) Subset.rfl)
  obtain ⟨C0, h0⟩ := IsSmoothExt.parNorm_scalar_le 0
  obtain ⟨C1, h1⟩ := IsSmoothExt.parNorm_scalar_le 1
  obtain ⟨CL, hL⟩ := IsSmoothExt.eLpNorm_scalar_top_le
  set D := ∑ j, eLpNorm (Y.Dφ j) 2 volume with hD
  have hDtop : D ≠ ⊤ := Y.dNorm_ne_top
  have hFtop : eLpNorm Y.F 2 volume ≠ ⊤ := Y.memLp_F.eLpNorm_ne_top
  have h2 : ((2⁻¹ : ℝ≥0∞)).toReal = 2⁻¹ := by simp
  -- first derivatives
  have hd1 : ∀ r ∈ Ioo 0 S, ∀ l : Fin 2,
      eLpNorm (fun x : Plane => covD B (ex l) ψ (r, x)) 2 volume ≤ C0 * D := by
    intro r hr l
    have key := h0 lam S Y B ψ 2 r hlam h le_rfl (Ioo_subset_Ioc_self hr)
    have hexp : -((2⁻¹ : ℝ≥0∞)).toReal + ((0 + 1 : ℕ) : ℝ) / 2 = 0 := by
      rw [h2]
      norm_num
    rw [parNorm, hexp, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at key
    refine le_trans ?_ key
    exact Finset.single_le_sum
      (f := fun J : Fin 1 → Fin 2 =>
        eLpNorm (fun x : Plane => iterCovD B ex (List.ofFn J) ψ (r, x)) 2 volume)
      (a := fun _ => l) (fun _ _ => zero_le) (Finset.mem_univ fun _ => l)
  -- second derivatives
  have hd2 : ∀ r ∈ Ioo 0 S, ∑ J : Fin 2 → Fin 2,
      eLpNorm (fun x : Plane => iterCovD B ex (List.ofFn J) ψ (r, x)) 2 volume ≤
        C1 * D * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) := by
    intro r hr
    have key := h1 lam S Y B ψ 2 r hlam h le_rfl (Ioo_subset_Ioc_self hr)
    have hexp : -((2⁻¹ : ℝ≥0∞)).toReal + ((1 + 1 : ℕ) : ℝ) / 2 = 1 / 2 := by
      rw [h2]
      norm_num
    rw [parNorm, hexp] at key
    have h3 : ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal (r ^ (1 / 2 : ℝ)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.1.le _), ← Real.rpow_add hr.1,
        neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    refine le_of_eq_of_le (one_mul _).symm ?_
    rw [← h3, mul_assoc, mul_comm (C1 * D : ℝ≥0∞)]
    exact mul_le_mul' le_rfl key
  have hsum : ∀ r ∈ Ioo 0 S,
      ∑ l, eLpNorm (fun x : Plane => covD B (ex l) ψ (r, x)) 2 volume ≤ 2 * (C0 * D) := by
    intro r hr
    refine (Finset.sum_le_sum fun l _ => hd1 r hr l).trans_eq ?_
    simp [two_mul]
  have hCD : (C0 : ℝ≥0∞) * D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hDtop
  have h2CD : 2 * ((C0 : ℝ≥0∞) * D) ≠ ⊤ := ENNReal.mul_ne_top (by simp) hCD
  constructor
  · refine lintegral_bound_ne_top hS (K := 0) (K' := 8 * (2 * (C0 * D) * (C1 * D)))
      ENNReal.zero_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top h2CD
        (ENNReal.mul_ne_top ENNReal.coe_ne_top hDtop))) fun r hr => ?_
    refine (eLpNorm_highSource_le hB' hψ' hr j).trans ?_
    rw [zero_add, mul_assoc, mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul' (hsum r hr) (hd2 r hr))
  · set P := eLpNorm (fun x : Plane => ψ (S, x)) ⊤ volume with hP
    have hPtop : P ≠ ⊤ := h.eLpNorm_scalar_top_ne_top hlam (right_mem_Ioc.2 hS)
    set M := eLpNorm Y.F 2 volume * (2 * (C0 * D)) with hM
    have hMtop : M ≠ ⊤ := ENNReal.mul_ne_top hFtop h2CD
    have hQ : (CL : ℝ≥0∞) * ENNReal.ofReal (√S) * D ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hDtop
    refine lintegral_bound_ne_top hS (K := 8 * (P * M))
      (K' := 8 * (CL * ENNReal.ofReal (√S) * D * M))
      (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top hPtop hMtop))
      (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top hQ hMtop)) fun r hr => ?_
    refine (eLpNorm_lowSource_le hB' hψ' hr j).trans ?_
    have hlog : Real.log (S / r) ^ (1 / 2 : ℝ) ≤ √S * r ^ (-(1 / 2) : ℝ) := by
      have h4 : 0 ≤ Real.log (S / r) :=
        Real.log_nonneg ((one_le_div hr.1).2 hr.2.le)
      have h5 : Real.log (S / r) ≤ S / r := Real.log_le_self (div_pos hS hr.1).le
      refine (Real.rpow_le_rpow h4 h5 (by norm_num)).trans_eq ?_
      rw [Real.div_rpow hS.le hr.1.le, Real.rpow_neg hr.1.le, Real.sqrt_eq_rpow,
        div_eq_mul_inv]
    have htop : eLpNorm (fun x : Plane => ψ (r, x)) ⊤ volume ≤
        P + CL * ENNReal.ofReal (√S) * D * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) := by
      refine (hL lam S Y B ψ r S hlam h hr.1 hr.2.le le_rfl).trans (add_le_add le_rfl ?_)
      refine (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hlog)) le_rfl).trans_eq ?_
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg S)]
      ring
    have hF : eLpNorm (fun x : Plane => magField B (r, x)) 2 volume ≤ eLpNorm Y.F 2 volume :=
      eLpNorm_magField_slice_le h hr
    refine (mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' htop hF) (hsum r hr))).trans_eq ?_
    rw [hM]
    ring

/-- The Duhamel integrals of the sources of a caloric extension are continuous up to `s = S`. -/
theorem IsSmoothExt.tendsto_duhamel_source (hlam : 0 < lam) {Y : FEConfig} {B : HConn}
    {ψ : HPlane → ℂ} (h : IsSmoothExt lam S Y B ψ) (j : Fin 2) (x : Plane) :
    Tendsto (fun s => duhamel (fun w => (highSource B ψ j w : ℂ)) (s, x)) (𝓝[<] S)
        (𝓝 (duhamel (fun w => (highSource B ψ j w : ℂ)) (S, x))) ∧
      Tendsto (fun s => duhamel (fun w => (lowSource B ψ j w : ℂ)) (s, x)) (𝓝[<] S)
        (𝓝 (duhamel (fun w => (lowSource B ψ j w : ℂ)) (S, x))) := by
  have hS := (h.basic hlam).1
  obtain ⟨S', hS', h'⟩ := h.exists_longer hlam
  obtain ⟨T', hT', hB, hψ⟩ := h'.exists_contDiffOn
  have hB' : ContDiffOn ℝ ∞ B (slab S') :=
    hB.mono (prod_mono (Ioo_subset_Ioo_right hT'.le) Subset.rfl)
  have hψ' : ContDiffOn ℝ ∞ ψ (slab S') :=
    hψ.mono (prod_mono (Ioo_subset_Ioo_right hT'.le) Subset.rfl)
  have hz : ((S, x) : HPlane) ∈ slab S' := ⟨⟨hS, hS'⟩, mem_univ x⟩
  have cont : ∀ N : HPlane → ℂ, ContinuousOn N (slab S') →
      ∫⁻ r in Ioo 0 S', eLpNorm (fun x : Plane => N (r, x)) 1 volume < ⊤ →
      Tendsto (fun s => duhamel N (s, x)) (𝓝[<] S) (𝓝 (duhamel N (S, x))) := by
    intro N hN hi
    have hc := (duhamel_of_integrable_source hN hi).2.2
    have h1 : ContinuousAt (duhamel N) (S, x) :=
      hc.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz)
    exact (h1.tendsto.comp
      ((continuous_id.prodMk continuous_const).tendsto S)).mono_left nhdsWithin_le_nhds
  have hi := h'.source_lintegral_lt_top hlam j
  exact ⟨cont _ (Complex.continuous_ofReal.comp_continuousOn
      (contDiffOn_highSource hB' hψ' j).continuousOn) hi.1,
    cont _ (Complex.continuous_ofReal.comp_continuousOn
      (contDiffOn_lowSource hB' hψ' j).continuousOn) hi.2⟩

end Magnetic
