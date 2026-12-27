module

public import css_gwp.Conclusion.Defs
public import css_gwp.Conclusion.Smooth.Coulomb
import css_gwp.Conclusion.Basic
import css_gwp.Conclusion.Smooth.Congr
import css_gwp.Conclusion.Smooth.Constant
import css_gwp.Energy.ControlParameter
import css_gwp.Paradifferential.Existence
import css_gwp.Paradifferential.Box.Slices
import css_gwp.Gauge.Existence
import css_gwp.Gauge.GaugeTransform
import css_gwp.Gauge.GaugeTransform.Regular
import css_gwp.Gauge.Potentials.DivX
import css_gwp.Gauge.Potentials.Decomp
import css_gwp.Strichartz.Energy.Paths
import css_gwp.Picard.ExistsIterate.Solve
import css_gwp.Picard.Algebra

/-!
# Section 11: smooth solutions in caloric-temporal and in DeTurck gauge

* `exists_smooth_ct`: smooth data in Coulomb gauge have a smooth solution in caloric-temporal gauge
  on every time interval.
* `ctc_to_dt`: Proposition 11.2 (`prop:ctc-to-dt`) for smooth solutions.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- The zero function on heat-time × time × space is in `C^∞_{t,s} H^∞_x`. -/
private theorem boundedHinfDP_zero (T S : ℝ) : BoundedHinfDP T S fun _ : DSpace => (0 : ℝ) := by
  intro J
  have h : ∀ J : List (Option (Option (Fin 2))),
      iterD dstx J (fun _ : DSpace => (0 : ℝ)) = fun _ => 0 := by
    intro J
    induction J with
    | nil => rfl
    | cons j J ih =>
      funext z
      change fderiv ℝ (iterD dstx J fun _ : DSpace => (0 : ℝ)) z (dstx j) = 0
      rw [ih]
      simp
  refine ⟨0, ENNReal.zero_ne_top, fun s _ t _ => ?_⟩
  rw [h]
  exact le_of_eq eLpNorm_zero

/-- Constants are regular gauge transformations. -/
private theorem isRegularGauge_const {T S : ℝ} (hT : 0 < T) (hS : 0 < S) (c : ℝ) :
    IsRegularGauge T S fun _ : DSpace => c :=
  IsRegularGauge.of_hinf hT hS contDiffOn_const fun i => by
    simpa using boundedHinfDP_zero T S

/-- Smooth data in Coulomb gauge which belong to `𝔈(S)` are the data of a smooth solution of
(dP-CSS) in caloric-temporal gauge on `[0, T] × ℝ² × [0, S]` (Section 11 of the paper). -/
theorem exists_smooth_ct {lam T S : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S) {X₀ : FEConfig}
    (h : IsSmoothConfig X₀) (hc : X₀.IsCoulomb) (hm : MemE (1 / 2) lam S X₀) :
    ∃ (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig),
      IsSmoothCT lam T S A φ X ∧ (X 0 0).Equiv X₀ := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  have h0S : (0 : ℝ) ∈ Icc 0 S := left_mem_Icc.2 hS.le
  obtain ⟨K, κ, hg⟩ := global_regularity_smooth hlam
  obtain ⟨a, ψ, Y, hsol, hY, -⟩ := hg X₀ h hc
  obtain ⟨A, φ, X, hdp, hz⟩ := exists_smooth_dP hlam.le hT hS (hsol T hT) (hY.symm.memE hm)
  have h00 : (X 0 0).Equiv (Y 0) := by
    have hm0 : ∀ x : Plane, ((0 : ℝ), x) ∈ Icc 0 T ×ˢ (univ : Set Plane) :=
      fun x => ⟨h0, mem_univ x⟩
    refine ⟨fun k => .of_eq ?_, .of_eq ?_⟩
    · rw [hdp.slice_a 0 h0 0 h0S k, (hsol T hT).slice_a 0 h0 k]
      funext x
      change A.atS 0 (0, x) (ex k) = dtConn a (0, x) (ex k)
      rw [(hz _ (hm0 x)).1]
    · rw [hdp.slice_φ 0 h0 0 h0S, (hsol T hT).slice_φ 0 h0]
      funext x
      exact (hz _ (hm0 x)).2
  -- the caloric-temporal gauge
  obtain ⟨θ, -, -, -, hreg, hct, hcoul, X', hdp'⟩ := exists_ctc hT hS hdp
  set χ := ctcGauge S A θ with hχ
  set A' := A.gaugeBox T S χ with hA'
  have h' : IsSmoothCT lam T S A' (gaugeΦ χ φ) X' := ⟨hdp', hct, hcoul⟩
  set χ₀ : Plane → ℝ := fun x => χ (0, (0, x)) with hχ₀
  have hχ₀s : ContDiff ℝ ∞ χ₀ := contDiff_slice_box hreg.smooth h0S h0
  have ha' : ∀ k, (X' 0 0).a k = fun x => (X 0 0).a k x + fderiv ℝ χ₀ x (e k) := fun k => by
    rw [hdp'.slice_a 0 h0 0 h0S k, hdp.slice_a 0 h0 0 h0S k]
    funext x
    rw [hχ₀, fderiv_slice_box hreg.smooth h0S h0 x k]
    rfl
  have hsm : ∀ k, ContDiff ℝ ∞ (A.pot 0 0 k) := fun k =>
    contDiff_slice_box (f := fun w => A w (dx k)) (hdp.smooth_A.clm_apply contDiffOn_const) h0S h0
  have hconst : ∀ x, χ₀ x = χ₀ 0 := fun x =>
    eq_const_of_isCoulomb_gauge ((hY.symm.trans h00.symm).isCoulomb hc) (h'.isCoulomb hT hS) hχ₀s
      (fun k => hreg.deriv_x 0 h0 0 h0S k) hsm (fun k => hdp.slice_a 0 h0 0 h0S k)
      (fun k => by rw [ha' k, hdp.slice_a 0 h0 0 h0S k]; rfl) x 0
  -- the constant is removed
  have hreg1 := isRegularGauge_const hT hS (-χ₀ 0)
  obtain ⟨X'', hdp''⟩ := IsSmoothDP.gauge hT hS hdp' hreg1
  have hA'' : A'.gaugeBox T S (fun _ => -χ₀ 0) = A' := by
    funext z
    simp [DConn.gaugeBox]
  rw [hA''] at hdp''
  refine ⟨A', _, X'', ⟨hdp'', hct, hcoul⟩, FEConfig.Equiv.trans ?_ (h00.trans hY)⟩
  refine ⟨fun k => .of_eq ?_, .of_eq ?_⟩
  · have h1 : (X'' 0 0).a k = (X' 0 0).a k := by
      rw [hdp''.slice_a 0 h0 0 h0S k, hdp'.slice_a 0 h0 0 h0S k]
    have h2 : χ₀ = fun _ => χ₀ 0 := funext hconst
    rw [h1, ha' k, h2]
    funext x
    simp
  · rw [hdp''.slice_φ 0 h0 0 h0S, hdp.slice_φ 0 h0 0 h0S]
    funext x
    change Complex.exp (Complex.I * ((-χ₀ 0 : ℝ) : ℂ)) *
      (Complex.exp (Complex.I * ((χ₀ x : ℝ) : ℂ)) * φ (0, (0, x))) = φ (0, (0, x))
    rw [hconst x, ← mul_assoc, ← Complex.exp_add]
    simp

/-- **Proposition 11.2** (`prop:ctc-to-dt`), for smooth solutions. -/
theorem ctc_to_dt {lam T S : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S) {A : DConn}
    {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig} (h : IsSmoothCT lam T S A φ X) :
    ∃ (χ : HPlane → ℝ) (Y : ℝ → FEConfig), IsGaugeToDT T A χ ∧
      IsSmoothSolution lam T (dtConn (gaugePot A χ)) (gaugeΦ χ fun z => φ (0, z)) Y ∧
      (Y 0).Equiv (X 0 0) ∧ (Y 0).IsCoulomb := by
  have _ := hlam
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  have h0S : (0 : ℝ) ∈ Icc 0 S := left_mem_Icc.2 hS.le
  set C : Set HPlane := Icc 0 T ×ˢ univ with hC
  have hsub : slab T ⊆ C := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hCu : UniqueDiffOn ℝ C := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  -- the right side of the heat equation
  set f : HPlane → ℝ := fun z => A.divX z.1 0 z.2 - A (0, z) dt with hfdef
  have hf : HinfPath T f := by
    have h1 : ∀ j, HinfPath T fun w : HPlane => dConn T S A j j (0, w) := fun j =>
      (h.dp.hinf_dConn hT hS j j).slice_s hT hS h0S
    refine (((h1 0).add (h1 1)).sub (h.dp.hinfPath_connT hT hS h0S)).congr ?_
    rintro ⟨t, x⟩ ⟨ht, -⟩
    have h2 : ∀ j, fderiv ℝ (A.pot t 0 j) x (e j) = dConn T S A j j (0, (t, x)) := fun j =>
      fderiv_slice_box (f := connX A j) (h.dp.smooth_connX j) h0S ht x j
    simp only [hfdef, DConn.divX, Fin.sum_univ_two, h2]
    rfl
  have hu₀ : Hinf fun _ : Plane => (0 : ℝ) := by
    have h1 : ∀ J : List (Fin 2), iterD e J (fun _ : Plane => (0 : ℝ)) = fun _ => 0 := by
      intro J
      induction J with
      | nil => rfl
      | cons j J ih =>
        funext x
        change fderiv ℝ (iterD e J fun _ : Plane => (0 : ℝ)) x (e j) = 0
        rw [ih]
        simp
    exact ⟨contDiff_const, fun J => by rw [h1]; exact MemLp.zero⟩
  obtain ⟨χ, hχ, hinit, heat⟩ := exists_heat_solution hT hf hu₀
  -- the gauge transformation on the box
  set χb : DSpace → ℝ := fun z => χ z.2 with hχb
  have hbox : HinfBox T S χb := hχ.box S
  have hreg : IsRegularGauge T S χb :=
    IsRegularGauge.of_hinf hT hS hbox.1 fun i =>
      (hbox.dBox hT hS i).2.congr_eqOn_dbox fun z hz => (dBox_eq i hz).symm
  obtain ⟨X', hdp'⟩ := IsSmoothDP.gauge hT hS h.dp hreg
  have hsol := hdp'.isSmoothSolution_zero hT hS
  set B : HConn := (A.gaugeBox T S χb).atS 0 with hBdef
  -- the components of the connection
  have hBk : ∀ z ∈ C, ∀ k, B z (ex k) = gaugePot A χ k z := by
    rintro ⟨t, x⟩ ⟨ht, -⟩ k
    have h1 : fderiv ℝ (fun y : Plane => χ (t, y)) x (e k) =
        fderivWithin ℝ χb (dboxClosed T S) (0, (t, x)) (dx k) :=
      fderiv_slice_box hbox.1 h0S ht x k
    change _ = A (0, (t, x)) (dx k) + fderiv ℝ (fun y : Plane => χ (t, y)) x (e k)
    rw [h1]
    rfl
  have hBt : ∀ z ∈ C, B z es = sdiv (gaugePot A χ) z := by
    have hcont : ContinuousOn (fun z => B z es) C :=
      hsol.smooth_A.continuousOn.clm_apply continuousOn_const
    have hks : ∀ k, ContDiffOn ℝ ∞ (gaugePot A χ k) C := fun k =>
      (hsol.smooth_A.clm_apply contDiffOn_const).congr fun z hz => (hBk z hz k).symm
    have hsl : ∀ k, ∀ z ∈ C, fderiv ℝ (fun y => gaugePot A χ k (z.1, y)) z.2 (e k) =
        fderivWithin ℝ (gaugePot A χ k) C z (ex k) := by
      rintro k ⟨t, x⟩ ⟨ht, -⟩
      have h1 := ((hks k).differentiableOn (by simp) (t, x) ⟨ht, mem_univ x⟩).hasFDerivWithinAt
      have h2 := h1.comp x (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt
        (t := C) (s := univ) fun y _ => ⟨ht, mem_univ y⟩
      rw [hasFDerivWithinAt_univ] at h2
      exact congrArg (fun L => L (e k)) h2.fderiv
    have hsd : ContinuousOn (sdiv (gaugePot A χ)) C := by
      have h1 : ContinuousOn
          (fun z => ∑ k, fderivWithin ℝ (gaugePot A χ k) C z (ex k)) C :=
        continuousOn_finsetSum _ fun k _ =>
          ((hks k).continuousOn_fderivWithin hCu (by simp)).clm_apply continuousOn_const
      refine h1.congr fun z hz => ?_
      exact Finset.sum_congr rfl fun k _ => hsl k z hz
    have hopen : EqOn (fun z => B z es) (sdiv (gaugePot A χ)) (slab T) := by
      rintro ⟨t, x⟩ hz
      have ht : t ∈ Icc 0 T := Ioo_subset_Icc_self hz.1
      have hdχ : ∀ w ∈ slab T, DifferentiableAt ℝ χ w := fun w hw =>
        (hχ.1.contDiffAt (mem_of_superset ((isOpen_slab_path T).mem_nhds hw) hsub)).differentiableAt
          (by simp)
      have hsl1 : ∀ k : Fin 2, (fun y : Plane => fderiv ℝ (fun w : Plane => χ (t, w)) y (e k)) =
          fun y => fderiv ℝ χ (t, y) (ex k) := fun k => by
        funext y
        have h1 := (hdχ (t, y) ⟨hz.1, mem_univ y⟩).hasFDerivAt.comp y (hasFDerivAt_prodMk_right t y)
        have h2 : fderiv ℝ (fun w : Plane => χ (t, w)) y = _ := h1.fderiv
        rw [h2]
        rfl
      have hχC : ContDiffOn ℝ ∞ χ (slab T) := hχ.1.mono hsub
      have hd2 : ∀ k : Fin 2,
          DifferentiableAt ℝ (fun w => fderiv ℝ χ w (ex k)) (t, x) := fun k =>
        (((hχC.contDiffAt ((isOpen_slab_path T).mem_nhds hz)).fderiv_right (m := ∞)
          (by simp)).differentiableAt (by simp)).clm_apply (differentiableAt_const _)
      have hlap : ∀ k : Fin 2,
          fderiv ℝ (fun y : Plane => fderiv ℝ (fun w : Plane => χ (t, w)) y (e k)) x (e k) =
            fderiv ℝ (fun w => fderiv ℝ χ w (ex k)) (t, x) (ex k) := fun k => by
        have h1 := (hd2 k).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
        have h2 : fderiv ℝ (fun y : Plane => fderiv ℝ χ (t, y) (ex k)) x = _ := h1.fderiv
        rw [hsl1 k, h2]
        rfl
      have hdiv : sdiv (gaugePot A χ) (t, x) = A.divX t 0 x + lap ex χ (t, x) := by
        unfold sdiv DConn.divX lap
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hA : DifferentiableAt ℝ (A.pot t 0 k) x :=
          (contDiff_slice_box (f := fun w => A w (dx k))
            (h.dp.smooth_A.clm_apply contDiffOn_const) h0S ht).differentiable (by simp) x
        have hχs : ContDiff ℝ ∞ fun w : Plane => χ (t, w) :=
          contDiff_slice_box hbox.1 h0S ht
        have hχk : DifferentiableAt ℝ
            (fun y : Plane => fderiv ℝ (fun w : Plane => χ (t, w)) y (e k)) x :=
          ((hχs.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).clm_apply
            (differentiableAt_const _)
        change fderiv ℝ (fun y => A.pot t 0 k y +
          fderiv ℝ (fun w : Plane => χ (t, w)) y (e k)) x (e k) = _
        rw [fderiv_fun_add hA hχk, add_apply, hlap k]
      have htime : fderivWithin ℝ χb (dboxClosed T S) (0, (t, x)) dt =
          fderiv ℝ χ (t, x) es := by
        have h1 : HasFDerivAt χb ((fderiv ℝ χ (t, x)).comp (ContinuousLinearMap.snd ℝ ℝ HPlane))
            (0, (t, x)) :=
          HasFDerivAt.comp (g := χ) ((0, (t, x)) : DSpace) (hdχ (t, x) hz).hasFDerivAt
            hasFDerivAt_snd
        rw [h1.hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_dboxClosed hT hS _ ⟨h0S, ht, mem_univ x⟩)]
        rfl
      have h1 := heat (t, x) hz
      change A (0, (t, x)) dt + fderivWithin ℝ χb (dboxClosed T S) (0, (t, x)) dt = _
      rw [htime, hdiv]
      simp only [hfdef] at h1
      linarith
    refine fun z hz => hopen.of_subset_closure hcont hsd hsub ?_ hz
    rw [hC, show slab T = Ioo 0 T ×ˢ (univ : Set Plane) from rfl, closure_prod_eq,
      closure_Ioo hT.ne, closure_univ]
  have hconn : ∀ z ∈ C, dtConn (gaugePot A χ) z = B z := by
    intro z hz
    have hdec : ∀ v : HPlane, v = v.1 • es + ∑ k, v.2 k • ex k := by
      intro v
      refine Prod.ext ?_ ?_
      · simp [es, ex, Fin.sum_univ_two]
      · ext i
        fin_cases i <;> simp [es, ex, e, Fin.sum_univ_two]
    refine ContinuousLinearMap.ext fun v => ?_
    rw [hdec v]
    simp only [map_add, map_sum, map_smul, dtConn_es, dtConn_ex, hBt z hz, hBk z hz]
  have hfin := hsol.congr_conn hconn
  -- the data
  have heq : (X' 0 0).Equiv (X 0 0) := by
    refine ⟨fun k => .of_eq ?_, .of_eq ?_⟩
    · rw [hdp'.slice_a 0 h0 0 h0S k, h.dp.slice_a 0 h0 0 h0S k]
      funext x
      change B (0, x) (ex k) = A (0, (0, x)) (dx k)
      rw [hBk (0, x) ⟨h0, mem_univ x⟩ k]
      have h1 : (fun y : Plane => χ (0, y)) = fun _ => 0 := funext hinit
      simp [gaugePot, h1]
    · rw [hdp'.slice_φ 0 h0 0 h0S, h.dp.slice_φ 0 h0 0 h0S]
      funext x
      change Complex.exp (Complex.I * ((χ (0, x) : ℝ) : ℂ)) * φ (0, (0, x)) = φ (0, (0, x))
      simp [hinit x]
  exact ⟨χ, fun t => X' t 0, ⟨hχ, heat, hinit⟩, hfin, heq,
    heq.symm.isCoulomb (h.isCoulomb hT hS)⟩

end Magnetic
