module

public import css_gwp.Gauge.Potentials.CfTransport
public import css_gwp.Gauge.Existence.Gauge
public import css_gwp.Gauge.Helmholtz
public import css_gwp.Paradifferential.SolutionFields
public import css_gwp.Picard.PathHelmholtz
public import css_gwp.Picard.Path.Family
public import css_gwp.Tension.Slice
public import Mathlib.MeasureTheory.Integral.Prod
import css_gwp.Gauge.GaugeTransform.Regular

/-!
# Section 7: the decomposition `A_x = ℙ^df A_x + ℙ^cf A_x`

The path `t ↦ ∂_t A_x(t, S)` belongs to `C^∞_t H^∞_x`, by (CSS) at `s = 0` and the heat equation
in `s`. Its Helmholtz decomposition, integrated in time, and the decomposition of `A_x(0, S)` give
the smooth representatives of `ℙ^df A_x` and `ℙ^cf A_x` (`IsSmoothDP.exists_potentialDecomp`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {lam T S : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}

/-- The restriction to `s = 0` of a smooth solution of (dP-CSS) is a smooth solution of (CSS). -/
theorem IsSmoothDP.isSmoothSolution_zero (h : IsSmoothDP lam T S A φ X) (hT : 0 < T)
    (hS : 0 < S) : IsSmoothSolution lam T (A.atS 0) (fun w => φ (0, w)) fun t => X t 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have hmaps : MapsTo (fun w : HPlane => ((0, w) : DSpace)) (Icc 0 T ×ˢ univ)
      (dboxClosed T S) := fun w hw => ⟨h0, hw⟩
  have hin : ContDiffOn ℝ ∞ (fun w : HPlane => ((0, w) : DSpace)) (Icc 0 T ×ˢ univ) :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  refine
    { smooth_A := ?_
      smooth_φ := h.smooth_φ.comp hin hmaps
      eq := h.css
      slice_a := fun t ht k => h.slice_a t ht 0 h0 k
      slice_φ := fun t ht => h.slice_φ t ht 0 h0
      smooth_slice := fun t ht => h.smooth_slice t ht 0 h0
      energy := fun N => ?_
      continuous := h.continuous
      potential_t := (h.hinf_connT.slice_s hT hS h0).2
      potential_x := fun j k J => ?_ }
  · exact (h.smooth_A.comp hin hmaps).clm_comp contDiffOn_const
  · obtain ⟨M, hM, hb⟩ := h.energy N
    exact ⟨M, hM, fun t ht => hb t ht 0 h0⟩
  · obtain ⟨M, hM, hb⟩ := ((h.hinf_dConn hT hS j k).slice_s hT hS h0).2 J
    refine ⟨M, hM, fun t ht => ?_⟩
    have heq : (fun x : Plane =>
        iterD etx J (fun z => fderiv ℝ (fun w => A.atS 0 w (ex k)) z (ex j)) (t, x)) =
        fun x => iterD etx J (fun w => dConn T S A j k (0, w)) (t, x) := by
      funext x
      refine iterD_congr (isOpen_slab_path T) (fun w hw => ?_) J ⟨ht, mem_univ x⟩
      exact fderiv_slice_time_space (h.smooth_connX k) h0 hw (ex j)
    rw [heq]
    exact hb t ht

/-- At `s = 0` the path `t ↦ ∂_t A_k(t, 0)` belongs to `C^∞_t H^∞_x`, by (CSS). -/
private theorem IsSmoothDP.hinfPath_dt_zero (h : IsSmoothDP lam T S A φ X) (hT : 0 < T)
    (hS : 0 < S) (k : Fin 2) :
    HinfPath T fun w : HPlane => dBox T S (some none) (connX A k) (0, w) := by
  have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  obtain ⟨-, hψ, -, -, hDψ, -⟩ := (h.isSmoothSolution_zero hT hS).fields_of_solution hT
  have hD : ∀ j : Fin 2, ∀ w ∈ Icc 0 T ×ˢ (univ : Set Plane),
      boxD T S A j φ (0, w) =
        covD (sliceA (A.atS 0) w.1) (e j) (sl (fun w => φ (0, w)) w.1) w.2 := by
    rintro j ⟨t, x⟩ ⟨ht, -⟩
    rw [covD_apply, boxD]
    have h1 : fderiv ℝ (sl (fun w => φ (0, w)) t) x (e j) =
        dBox T S (some (some j)) φ (0, (t, x)) := fderiv_slice_box h.smooth_φ h0 ht x j
    rw [h1]
    rfl
  set M : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) with hM
  set J : Fin 2 → HPlane → ℝ := fun j w =>
    (conj (φ (0, w)) * boxD T S A j φ (0, w)).im with hJ
  have hJH : ∀ j, HinfPath T (J j) := by
    intro j
    exact ((CbPath.bilin_hinf M hψ (hDψ j)).clm Complex.imCLM).congr fun w hw => by
      simp only [hJ, hD j w hw]
      rfl
  have hC : ∀ l m, HinfPath T fun w : HPlane => dCurv T S A l m (0, w) :=
    fun l m => (h.hinf_dCurv hT hS l m).slice_s hT hS h0
  set Q : Fin 2 → HPlane → ℝ := fun m w =>
    J m w + (dCurv T S A 0 m (0, w) + dCurv T S A 1 m (0, w)) with hQ
  have hQH : ∀ m, HinfPath T (Q m) := fun m => (hJH m).add ((hC 0 m).add (hC 1 m))
  have hAt : HinfPath T fun w : HPlane => dBox T S (some (some k)) (connT A) (0, w) :=
    (h.hinf_connT.dBox hT hS _).slice_s hT hS h0
  have hE := (((hQH 0).clm ((-eps k 0 : ℝ) • ContinuousLinearMap.id ℝ ℝ)).add
    ((hQH 1).clm ((-eps k 1 : ℝ) • ContinuousLinearMap.id ℝ ℝ))).add hAt
  refine hE.congr ?_
  have hmaps : MapsTo (fun w : HPlane => ((0, w) : DSpace)) (Icc 0 T ×ˢ univ)
      (dboxClosed T S) := fun w hw => ⟨h0, hw⟩
  have hcont : ContinuousOn (fun w : HPlane => dBox T S (some none) (connX A k) (0, w))
      (Icc 0 T ×ˢ univ) :=
    (contDiffOn_dBox hT hS (h.smooth_connX k) _).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hmaps
  refine Set.EqOn.of_subset_closure (s := slab T) (fun w hw => ?_) hcont hE.1.continuousOn
    (slab_subset_closed T) (by
      simp only [slab, closure_prod_eq, closure_Ioo hT.ne, closure_univ, subset_rfl])
  obtain ⟨t, x⟩ := w
  have h1 := h.elecBox_zero hT hS hw.1 k x
  rw [elecBox, Fin.sum_univ_two] at h1
  simp only [Fin.sum_univ_two] at h1
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hQ, hJ]
  linear_combination h1

/-- At `s = S` the path `t ↦ ∂_t A_k(t, S)` belongs to `C^∞_t H^∞_x`. -/
private theorem IsSmoothDP.hinfPath_dt_top (h : IsSmoothDP lam T S A φ X) (hT : 0 < T)
    (hS : 0 < S) (hA : ∀ z ∈ dboxClosed T S, A z ds = 0) (k : Fin 2) :
    HinfPath T fun w : HPlane => dBox T S (some none) (connX A k) (S, w) := by
  have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have hS' : S ∈ Icc 0 S := ⟨hS.le, le_rfl⟩
  have hH : HinfBox T S fun w => dCurv T S A 0 k w + dCurv T S A 1 k w :=
    (h.hinf_dCurv hT hS 0 k).add (h.hinf_dCurv hT hS 1 k)
  have hG := hH.dBox hT hS (some none)
  have hP := (hG.primitive_s hT hS).slice_s hT hS h0
  have hut := contDiffOn_dBox hT hS (h.smooth_connX k) (some none)
  have hds : EqOn (dBox T S none (dBox T S (some none) (connX A k)))
      (dBox T S (some none) fun w => dCurv T S A 0 k w + dCurv T S A 1 k w)
      (dboxClosed T S) := by
    refine eqOn_dboxClosed hT hS (contDiffOn_dBox hT hS hut none).continuousOn
      hG.1.continuousOn fun z hz => ?_
    have he : dBox T S none (connX A k) =ᶠ[𝓝 z]
        fun w => dCurv T S A 0 k w + dCurv T S A 1 k w := by
      filter_upwards [(isOpen_dbox T S).mem_nhds hz] with w hw
      exact h.dBox_s_connX_caloric hA k hw
    rw [dBox_comm (h.smooth_connX k) none (some none) hz, dBox_eq _ hz, dBox_eq _ hz,
      he.fderiv_eq]
  refine ((h.hinfPath_dt_zero hT hS k).add hP).congr ?_
  rintro ⟨t, x⟩ ⟨ht, -⟩
  have hftc := sub_eq_integral_dBox_s hT hS hut ht x h0 hS'
  have hint : (∫ r in (0 : ℝ)..S, dBox T S none (dBox T S (some none) (connX A k)) (r, (t, x))) =
      ∫ r in (0 : ℝ)..S, dBox T S (some none)
        (fun w => dCurv T S A 0 k w + dCurv T S A 1 k w) (r, (t, x)) :=
    intervalIntegral.integral_congr fun r hr =>
      hds ⟨uIcc_subset_Icc h0 hS' hr, ht, mem_univ x⟩
  rw [hint] at hftc
  linear_combination hftc

private theorem integral_mul_intervalIntegral {T t : ℝ} (ht : t ∈ Icc 0 T) {u : HPlane → ℝ}
    (hu : ContinuousOn u (Icc 0 T ×ˢ univ)) {η : Plane → ℝ} (hη : Continuous η)
    (hc : HasCompactSupport η) :
    Integrable (fun x => η x * ∫ r in (0 : ℝ)..t, u (r, x)) ∧
      ∫ x, η x * (∫ r in (0 : ℝ)..t, u (r, x)) =
        ∫ r in (0 : ℝ)..t, ∫ x, η x * u (r, x) := by
  set f : ℝ × Plane → ℝ := fun p => η p.2 * u p with hf
  have hfc : ContinuousOn f (Icc 0 t ×ˢ tsupport η) :=
    (hη.comp continuous_snd).continuousOn.mul
      (hu.mono (prod_mono (Icc_subset_Icc_right ht.2) (subset_univ _)))
  have hint : Integrable f ((volume.restrict (uIoc 0 t)).prod volume) := by
    have h1 : IntegrableOn f (Ioc 0 t ×ˢ univ) (volume.prod volume) := by
      refine IntegrableOn.of_forall_sdiff_eq_zero
        ((hfc.integrableOn_compact (isCompact_Icc.prod hc)).mono_set
          (prod_mono Ioc_subset_Icc_self subset_rfl))
        (measurableSet_Ioc.prod MeasurableSet.univ) fun p hp => ?_
      have : p.2 ∉ tsupport η := fun h2 => hp.2 ⟨hp.1.1, h2⟩
      simp only [hf, image_eq_zero_of_notMem_tsupport this, zero_mul]
    rw [uIoc_of_le ht.1]
    rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h1
  have heq : (fun x => η x * ∫ r in (0 : ℝ)..t, u (r, x)) =
      fun x => ∫ r in (0 : ℝ)..t, f (r, x) :=
    funext fun x => (intervalIntegral.integral_const_mul _ _).symm
  refine ⟨?_, ?_⟩
  · have h2 := hint.integral_prod_right
    rw [heq]
    simp only [intervalIntegral.integral_of_le ht.1]
    rwa [uIoc_of_le ht.1] at h2
  · rw [heq]
    exact (intervalIntegral_integral_swap (f := fun r x => f (r, x)) hint).symm

/-- The construction of `B = ℙ^df A_x` and `C = ℙ^cf A_x`, with `∂_t C(t, S) = ℙ^cf ∂_t A_x(t, S)`
in `C^∞_t H^∞_x`. -/
theorem IsSmoothDP.exists_decomp_data (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (hA : ∀ z ∈ dboxClosed T S, A z ds = 0) :
    ∃ (Bw Cw : Pot) (c₀ : Fin 2 → Plane → ℝ) (B C : Fin 2 → DSpace → ℝ),
      IsPotentialDecomp T S A B C ∧ (∀ k, HinfPath T (Cw k)) ∧
      (∀ t ∈ Icc 0 T, IsHelmholtz 2
        (fun k x => dBox T S (some none) (connX A k) (S, (t, x))) (Bw.at t) (Cw.at t)) ∧
      ∀ k, ∀ t : ℝ, ∀ x : Plane,
        C k (S, (t, x)) = (∫ r in (0 : ℝ)..t, Cw k (r, x)) + c₀ k x := by
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hS' : S ∈ Icc 0 S := ⟨hS.le, le_rfl⟩
  have h4 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  set w : Pot := fun k z => dBox T S (some none) (connX A k) (S, z) with hw
  have hwH : ∀ k, HinfPath T (w k) := fun k => h.hinfPath_dt_top hT hS hA k
  obtain ⟨Bw, Cw, hBw, hCw, hH, hpt⟩ := HinfPath.helmholtz hT hwH
  set a : Fin 2 → Plane → ℝ := A.pot 0 S with ha
  have hac : ∀ k, ContDiff ℝ ∞ (a k) := fun k =>
    contDiff_slice_box (h.smooth_connX k) hS' h0T
  have ha4 : ∀ k, MemLp (a k) 4 volume := fun k => by
    have h1 := (X 0 S).memLp_a k
    rw [h.slice_a 0 h0T S hS' k] at h1
    exact h1
  obtain ⟨b₀, c₀, -, hb₀, hc₀, -, H0, hab, -, -, -, -⟩ :=
    exists_smooth_helmholtz_four hac ha4
      (hinf_fderiv_pot hT hS h.smooth_A h.potential_x h0T hS')
  set C : Fin 2 → DSpace → ℝ := fun k z =>
    (∫ r in (0 : ℝ)..z.2.1, Cw k (r, z.2.2)) + c₀ k z.2.2 with hC
  have hPC := fun k => (HinfPath.primitive hT (hCw k)).1
  have hPB := fun k => (HinfPath.primitive hT (hBw k)).1
  have hCs : ∀ k, ContDiffOn ℝ ∞ (C k) (dboxClosed T S) := fun k =>
    ((hPC k).1.comp (s := dboxClosed T S) contDiff_snd.contDiffOn
      fun _ (hz : _ ∈ dboxClosed T S) => hz.2).add
      ((hc₀ k).comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  refine ⟨Bw, Cw, c₀, fun k z => connX A k z - C k z, C, ⟨fun k => ?_, hCs, ?_⟩, hCw,
    hH, fun k t x => rfl⟩
  · exact (h.smooth_connX k).sub (hCs k)
  intro t ht s hs
  set PB : Fin 2 → Plane → ℝ := fun k x => ∫ r in (0 : ℝ)..t, Bw k (r, x) with hPBd
  set PC : Fin 2 → Plane → ℝ := fun k x => ∫ r in (0 : ℝ)..t, Cw k (r, x) with hPCd
  have hPBH : ∀ k, Hinf (PB k) := fun k => (hPB k).slice hT t ht
  have hPCH : ∀ k, Hinf (PC k) := fun k => (hPC k).slice hT t ht
  have hcont : ∀ u : HPlane → ℝ, HinfPath T u → ∀ x : Plane,
      IntervalIntegrable (fun r => u (r, x)) volume 0 t := fun u hu x =>
    (hu.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r (hr : r ∈ Icc 0 t) =>
        ⟨⟨hr.1, hr.2.trans ht.2⟩, mem_univ x⟩).intervalIntegrable_of_Icc ht.1
  have htop : ∀ k x, A.pot t S k x = (b₀ k x + PB k x) + (c₀ k x + PC k x) := by
    intro k x
    have h1 := sub_eq_integral_dBox_t hT hS (h.smooth_connX k) hS' x h0T ht
    have h2 : (∫ r in (0 : ℝ)..t, dBox T S (some none) (connX A k) (S, (r, x))) =
        PB k x + PC k x := by
      rw [hPBd, hPCd]
      simp only
      rw [← intervalIntegral.integral_add (hcont _ (hBw k) x) (hcont _ (hCw k) x)]
      refine intervalIntegral.integral_congr fun r hr => ?_
      have hr' : r ∈ Icc 0 T := uIcc_subset_Icc h0T ht hr
      exact (hpt (r, x) ⟨hr', mem_univ x⟩).1 k
    have h3 : connX A k (S, (0, x)) = b₀ k x + c₀ k x := hab k x
    rw [h2] at h1
    change connX A k (S, (t, x)) = _
    linarith
  have Htop : IsHelmholtz 4 (A.pot t S) (fun k x => b₀ k x + PB k x)
      (fun k x => c₀ k x + PC k x) := by
    have weak : ∀ (V : Pot), (∀ k, HinfPath T (V k)) → ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ →
        HasCompactSupport ψ → ∀ (b : Fin 2 → Plane → ℝ), (∀ k, LocallyIntegrable (b k)) →
        ∀ (i j : Fin 2) (σ : ℝ),
          (∀ r ∈ Icc 0 T, ∫ x, (fderiv ℝ ψ x (e 0) * V i (r, x) +
            σ * (fderiv ℝ ψ x (e 1) * V j (r, x))) = 0) →
          ∫ x, (fderiv ℝ ψ x (e 0) * b i x + σ * (fderiv ℝ ψ x (e 1) * b j x)) = 0 →
          ∫ x, (fderiv ℝ ψ x (e 0) * (b i x + ∫ r in (0 : ℝ)..t, V i (r, x)) +
            σ * (fderiv ℝ ψ x (e 1) * (b j x + ∫ r in (0 : ℝ)..t, V j (r, x)))) = 0 := by
      intro V hV ψ hψ hc b hb i j σ hz hb0
      have hη : ∀ v : Plane, Continuous fun x => fderiv ℝ ψ x v := fun v =>
        (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
      have hηc : ∀ v : Plane, HasCompactSupport fun x => fderiv ℝ ψ x v := fun v =>
        hc.fderiv_apply ℝ v
      have ib : ∀ k v, Integrable fun x => fderiv ℝ ψ x v * b k x := fun k v =>
        (hb k).integrable_smul_left_of_hasCompactSupport (hη v) (hηc v)
      have iu : ∀ k v r, r ∈ Icc 0 T → Integrable fun x => fderiv ℝ ψ x v * V k (r, x) :=
        fun k v r hr => ((hη v).mul (contDiff_slice_closed (hV k).1 hr).continuous
          ).integrable_of_hasCompactSupport (hηc v).mul_right
      have s0 := integral_mul_intervalIntegral ht (hV i).1.continuousOn (hη (e 0)) (hηc (e 0))
      have s1 := integral_mul_intervalIntegral ht (hV j).1.continuousOn (hη (e 1)) (hηc (e 1))
      have hsum : ∫ x, (fderiv ℝ ψ x (e 0) * (∫ r in (0 : ℝ)..t, V i (r, x)) +
          σ * (fderiv ℝ ψ x (e 1) * ∫ r in (0 : ℝ)..t, V j (r, x))) = 0 := by
        have ii : ∀ k v, IntervalIntegrable
            (fun r => ∫ x, fderiv ℝ ψ x v * V k (r, x)) volume 0 t := by
          intro k v
          have hcI : ContinuousOn (fun r => ∫ x, fderiv ℝ ψ x v * V k (r, x)) (Icc 0 t) := by
            refine continuousOn_integral_of_compact_support (k := tsupport ψ) hc ?_ ?_
            · exact ((hη v).comp continuous_snd).continuousOn.mul
                ((hV k).1.continuousOn.mono
                  (prod_mono (Icc_subset_Icc_right ht.2) (subset_univ _)))
            · intro r x _ hx
              have : fderiv ℝ ψ x = 0 := image_eq_zero_of_notMem_tsupport
                fun h => hx (tsupport_fderiv_subset ℝ h)
              simp [this]
          exact hcI.intervalIntegrable_of_Icc ht.1
        rw [integral_add s0.1 (s1.1.const_mul σ), integral_const_mul, s0.2, s1.2,
          ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (ii i (e 0)) ((ii j (e 1)).const_mul σ)]
        refine (intervalIntegral.integral_congr (g := fun _ => 0) fun r hr => ?_).trans
          intervalIntegral.integral_zero
        have hr' : r ∈ Icc 0 T := uIcc_subset_Icc h0T ht hr
        change (∫ x, fderiv ℝ ψ x (e 0) * V i (r, x)) +
          σ * (∫ x, fderiv ℝ ψ x (e 1) * V j (r, x)) = 0
        rw [← integral_const_mul,
          ← integral_add (iu i (e 0) r hr') ((iu j (e 1) r hr').const_mul σ)]
        exact hz r hr'
      have I1 : Integrable fun x => fderiv ℝ ψ x (e 0) * b i x +
          σ * (fderiv ℝ ψ x (e 1) * b j x) := (ib i _).add ((ib j _).const_mul σ)
      have I2 : Integrable fun x => fderiv ℝ ψ x (e 0) * (∫ r in (0 : ℝ)..t, V i (r, x)) +
          σ * (fderiv ℝ ψ x (e 1) * ∫ r in (0 : ℝ)..t, V j (r, x)) :=
        s0.1.add (s1.1.const_mul σ)
      have hsplit := integral_add I1 I2
      rw [hb0, hsum, add_zero] at hsplit
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) hsplit
      ring
    refine
      { memLp_df := fun k => (H0.memLp_df k).add (hPBH k).memLp_four_of_sobolev
        memLp_cf := fun k => (H0.memLp_cf k).add (hPCH k).memLp_four_of_sobolev
        add := fun k => Eventually.of_forall (htop k)
        div_free := fun ψ hψ hc => ?_
        curl_free := fun ψ hψ hc => ?_ }
    · have := weak Bw hBw ψ hψ hc b₀ (fun k => (H0.memLp_df k).locallyIntegrable h4) 0 1 1
        (fun r hr => by
          simp only [one_mul]
          exact (hH r hr).div_free ψ hψ hc)
        (by
          simp only [one_mul]
          exact H0.div_free ψ hψ hc)
      simpa only [one_mul] using this
    · have := weak Cw hCw ψ hψ hc c₀ (fun k => (H0.memLp_cf k).locallyIntegrable h4) 1 0 (-1)
        (fun r hr => by
          simp only [neg_one_mul, ← sub_eq_add_neg]
          exact (hH r hr).curl_free ψ hψ hc)
        (by
          simp only [neg_one_mul, ← sub_eq_add_neg]
          exact H0.curl_free ψ hψ hc)
      simpa only [neg_one_mul, ← sub_eq_add_neg] using this
  -- general heat-time
  choose F hF hFe using fun j => h.exists_sdiff hT hS hA j
  set d : Fin 2 → Plane → ℝ := fun j y => -F j (s, (t, y)) with hd
  have hdH : ∀ j, Hinf fun y => F j (s, (t, y)) := fun j => ((hF j).slice hT hS).1 s hs t ht
  have hd1 : ∀ j, ContDiff ℝ 1 (d j) := fun j =>
    ((hdH j).1.of_le (by exact_mod_cast le_top)).neg
  have hpot : ∀ u ∈ Icc 0 S, ∀ j, ContDiff ℝ 1 (A.pot t u j) := fun u hu j =>
    (contDiff_slice_box (h.smooth_connX j) hu ht).of_le (by exact_mod_cast le_top)
  have hsum : ∀ j, (fun y => A.pot t S j y + d j y) = A.pot t s j := by
    intro j
    funext y
    have h1 := hFe j s hs t ht y
    change A (S, (t, y)) (dx j) + -F j (s, (t, y)) = A (s, (t, y)) (dx j)
    linarith
  have hdiv : ∀ y, fderiv ℝ (d 0) y (e 0) + fderiv ℝ (d 1) y (e 1) = 0 := by
    intro y
    have h1 : ∀ j, fderiv ℝ (A.pot t s j) y =
        fderiv ℝ (A.pot t S j) y + fderiv ℝ (d j) y := by
      intro j
      rw [← hsum j]
      exact fderiv_fun_add ((hpot S hS' j).differentiable one_ne_zero y)
        ((hd1 j).differentiable one_ne_zero y)
    have h2 := h.divX_eq hT hS hA ht hs y
    simp only [DConn.divX, Fin.sum_univ_two, h1, add_apply] at h2
    linarith
  have H := Htop.add_divFree h4 hd1 (fun j => (hdH j).memLp_four_of_sobolev.neg) hdiv
  have e1 : (fun j y => A.pot t S j y + d j y) = A.pot t s := funext hsum
  rw [e1] at H
  have eB : (fun j x => (b₀ j x + PB j x) + d j x) =
      fun k => dslice (fun z => connX A k z - C k z) t s := by
    funext k x
    have h1 := congrFun (hsum k) x
    have h2 := htop k x
    change _ = A.pot t s k x - (PC k x + c₀ k x)
    rw [← h1, h2]
    ring
  have eC : (fun k x => c₀ k x + PC k x) = fun k => dslice (C k) t s := by
    funext k x
    exact add_comm _ _
  rw [eB, eC] at H
  exact H

/-- In caloric gauge the two parts of the magnetic potential have smooth representatives. -/
theorem IsSmoothDP.exists_potentialDecomp {lam T S : ℝ} (hT : 0 < T) (hS : 0 < S) {A : DConn}
    {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X)
    (hA : ∀ z ∈ dboxClosed T S, A z ds = 0) : ∃ B C, IsPotentialDecomp T S A B C := by
  obtain ⟨-, -, -, B, C, hBC, -⟩ := h.exists_decomp_data hT hS hA
  exact ⟨B, C, hBC⟩

end Magnetic
