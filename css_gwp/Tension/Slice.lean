module

public import css_gwp.Tension.Defs
public import css_gwp.Caloric.MetricDefs
public import css_gwp.Tension.Slice.Caloric
import css_gwp.Tension.Slice.Restrict
import css_gwp.Tension.TimeRegularity
import css_gwp.Paradifferential.MotionHeat
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The restriction of a smooth solution of (dP-CSS) to a fixed time

At a fixed time a smooth solution of (dP-CSS) is, after a gauge transformation, a caloric extension
of its data (`IsSmoothDP.exists_caloricSlice`). Together with the electric field and the
Schrödinger tension field it satisfies the equations collected in `IsTensionSlice`
(`IsSmoothDP.exists_tensionSlice`).

## Main statements

* `IsSmoothDP.exists_caloricSlice`
* `IsSmoothDP.exists_tensionSlice`
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- At every time, a smooth solution of (dP-CSS) is, after a gauge transformation, a caloric
extension of its data. In caloric gauge no gauge transformation is needed. -/
theorem IsSmoothDP.exists_caloricSlice {lam T S : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S)
    {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    ∃ (B : HConn) (ψ : HPlane → ℂ) (θ : HPlane → ℝ), IsSmoothExt lam S (X t 0) B ψ ∧
      ContDiffOn ℝ ∞ θ (slab S) ∧ (∀ s ∈ Ioc 0 S, ContDiff ℝ ∞ fun x : Plane => θ (s, x)) ∧
      (∀ s ∈ Ioc 0 S, sliceA B s = gaugeA (fun x => θ (s, x)) (A.slice t s) ∧
        (fun x => ψ (s, x)) = gaugeΦ (fun x => θ (s, x)) (dslice φ t s)) ∧
      ((∀ z ∈ dboxClosed T S, A z ds = 0) → θ = 0) := by
  -- the sign of `lam` plays no role
  have := hlam
  obtain ⟨B, ψ, θ, h1, h2, h3, h4, h5, -⟩ := h.exists_caloricSlice_full hT hS ht
  exact ⟨B, ψ, θ, h1, h2, h3, h4, h5⟩

/-- The restriction of a smooth solution of (dP-CSS) to a fixed time, with its tension fields. -/
theorem IsSmoothDP.exists_tensionSlice {lam T S : ℝ} (hlam : 0 < lam) (hS : 0 < S) {A : DConn}
    {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X) {t : ℝ}
    (ht : t ∈ Ioo 0 T) :
    ∃ (B : HConn) (ψ : HPlane → ℂ) (E : Fin 2 → HPlane → ℝ) (Ψ : HPlane → ℂ) (θ : HPlane → ℝ),
      IsTensionSlice lam S (X t 0) B ψ E Ψ ∧
      (∀ s ∈ Ioc 0 S, ContDiff ℝ ∞ fun x : Plane => θ (s, x)) ∧
      (∀ s ∈ Ioc 0 S, sliceA B s = gaugeA (fun x => θ (s, x)) (A.slice t s) ∧
        (fun x => ψ (s, x)) = gaugeΦ (fun x => θ (s, x)) (dslice φ t s)) ∧
      (∀ s ∈ Ioo 0 S, (∀ j, (fun x => E j (s, x)) = A.elec t s j) ∧
        (fun x => Ψ (s, x)) = gaugeΦ (fun x => θ (s, x)) (schrSlice lam A φ t s)) ∧
      ((∀ z ∈ dboxClosed T S, A z ds = 0) → θ = 0) := by
  have hT : 0 < T := ht.1.trans ht.2
  obtain ⟨B, ψ, θ, hext, hθs, hθx, hsl, hθ0, hBψ⟩ :=
    h.exists_caloricSlice_full hT hS (Ioo_subset_Icc_self ht)
  have hopen : IsOpen (slab S) := isOpen_Ioo.prod isOpen_univ
  have hA : ContDiffOn ℝ ∞ A (dbox T S) := h.smooth_A.mono (dbox_subset_closed T S)
  have hφ : ContDiffOn ℝ ∞ φ (dbox T S) := h.smooth_φ.mono (dbox_subset_closed T S)
  set A' : HConn := A.atT t with hA'
  set u : HPlane → ℂ := atTime φ t with hu
  have hA's : ContDiffOn ℝ ∞ A' (slab S) :=
    (contDiffOn_atPt_dbox hA ht).clm_comp (contDiffOn_const (c := inST))
  have hus : ContDiffOn ℝ ∞ u (slab S) := contDiffOn_atPt_dbox hφ ht
  -- the restrictions of the fields
  set C : Fin 2 → DSpace → ℝ := fun j => curv A dt (dx j) with hC
  set N : DSpace → ℂ := schrTension lam A dt dx φ with hN
  set P : Fin 2 → DSpace → ℝ := ampTension A dt dx φ with hP
  have hCs : ∀ v w, ContDiffOn ℝ ∞ (curv A v w) (dbox T S) := fun v w =>
    contDiffOn_curv (isOpen_dbox T S) hA v w
  have hDs : ∀ {f : DSpace → ℂ}, ContDiffOn ℝ ∞ f (dbox T S) → ∀ v,
      ContDiffOn ℝ ∞ (covD A v f) (dbox T S) :=
    fun hf v => contDiffOn_covD (isOpen_dbox T S) hA hf v
  have hdCs : ∀ v w p, ContDiffOn ℝ ∞ (fun y => fderiv ℝ (curv A v w) y p) (dbox T S) :=
    fun v w p => ((hCs v w).fderiv_of_isOpen (isOpen_dbox T S) (by simp)).clm_apply contDiffOn_const
  have hNs : ContDiffOn ℝ ∞ N (dbox T S) := by
    refine ((contDiffOn_const.mul (hDs hφ dt)).add
      (ContDiffOn.sum fun j _ => hDs (hDs hφ (dx j)) (dx j))).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn
        (contDiffOn_const.mul (contDiffOn_const.sub (hφ.norm_sq ℝ)))).mul hφ)
  have hPs : ∀ j, ContDiffOn ℝ ∞ (P j) (dbox T S) := by
    intro j
    refine (hCs _ _).add (ContDiffOn.sum fun k _ => contDiffOn_const.mul
      (ContDiffOn.add ?_ (ContDiffOn.sum fun l _ => hdCs _ _ _)))
    exact Complex.imCLM.contDiff.comp_contDiffOn
      ((Complex.conjCLE.contDiff.comp_contDiffOn hφ).mul (hDs hφ _))
  set E : Fin 2 → HPlane → ℝ := fun j z => C j (atPt t z) with hE
  set Nt : HPlane → ℂ := fun z => N (atPt t z) with hNt
  set Ψ : HPlane → ℂ := gaugeΦ θ Nt with hΨ
  have hNts : ContDiffOn ℝ ∞ Nt (slab S) := contDiffOn_atPt_dbox hNs ht
  have hΨs : ContDiffOn ℝ ∞ Ψ (slab S) := contDiffOn_gaugePhi hθs hNts
  -- `(B, ψ)` is the gauge transform of the restriction of `(A, φ)`
  have hBev : ∀ z ∈ slab S, B =ᶠ[𝓝 z] gaugeA θ A' := fun z hz => by
    filter_upwards [hopen.mem_nhds hz] with y hy using (hBψ y hy).1
  have hψev : ∀ z ∈ slab S, ψ =ᶠ[𝓝 z] gaugeΦ θ u := fun z hz => by
    filter_upwards [hopen.mem_nhds hz] with y hy using (hBψ y hy).2
  have hcovB : ∀ (v : HPlane) (f g : HPlane → ℂ), ∀ z ∈ slab S, f =ᶠ[𝓝 z] g →
      covD B v f z = covD (gaugeA θ A') v g z := by
    intro v f g z hz hfg
    rw [covD_apply, covD_apply, hfg.fderiv_eq, hfg.eq_of_nhds, (hBev z hz).eq_of_nhds]
  have hcovψ : ∀ (j : Fin 2), ∀ z ∈ slab S, covD B (ex j) ψ z =
      Complex.exp (Complex.I * (θ z : ℂ)) * covD A (dx j) φ (atPt t z) := by
    intro j z hz
    rw [hcovB _ _ _ z hz (hψev z hz), covD_gaugeSlab hθs hus hz, gaugeΦ, hA', hu,
      covD_atPt hφ ht hz]
    rfl
  have hcovcovψ : ∀ (i j : Fin 2), ∀ z ∈ slab S, covD B (ex i) (covD B (ex j) ψ) z =
      Complex.exp (Complex.I * (θ z : ℂ)) * covD A (dx i) (covD A (dx j) φ) (atPt t z) := by
    intro i j z hz
    have he : covD B (ex j) ψ =ᶠ[𝓝 z] covD (gaugeA θ A') (ex j) (gaugeΦ θ u) := by
      filter_upwards [hopen.mem_nhds hz] with y hy using hcovB _ _ _ y hy (hψev y hy)
    rw [hcovB _ _ _ z hz he, covD_covD_gaugeSlab hA's hθs hus hz, gaugeΦ, hA', hu,
      covD_covD_atPt hA hφ ht hz]
    rfl
  have hcurvev : ∀ (v w : HPlane), ∀ z ∈ slab S, curv B v w =ᶠ[𝓝 z] curv A' v w := by
    intro v w z hz
    filter_upwards [hopen.mem_nhds hz] with y hy
    have hy1 : ∀ a : HPlane, (fun q => B q a) =ᶠ[𝓝 y] fun q => gaugeA θ A' q a := fun a =>
      (hBev y hy).fun_comp fun L => L a
    rw [← curv_gaugeSlab hA's hθs hy v w, curv_apply, curv_apply, (hy1 _).fderiv_eq,
      (hy1 _).fderiv_eq]
  have hcurv : ∀ (i j : Fin 2), ∀ z ∈ slab S,
      curv B (ex i) (ex j) z = curv A (dx i) (dx j) (atPt t z) := by
    intro i j z hz
    rw [(hcurvev _ _ z hz).eq_of_nhds, hA', curv_atPt hA ht hz]
    rfl
  have hdcurv : ∀ (i j l : Fin 2), ∀ z ∈ slab S, fderiv ℝ (curv B (ex i) (ex j)) z (ex l) =
      fderiv ℝ (curv A (dx i) (dx j)) (atPt t z) (dx l) := by
    intro i j l z hz
    rw [(hcurvev _ _ z hz).fderiv_eq, hA', fderiv_curv_atPt hA ht hz]
    rfl
  -- the tension fields
  have hamp : ∀ j, EqOn (ampField B ψ E j) (fun z => P j (atPt t z)) (slab S) := by
    intro j z hz
    have hcur : ∀ k, current B ψ (ex k) z = current A φ (dx k) (atPt t z) := by
      intro k
      unfold current
      rw [hcovψ k z hz, (hBψ z hz).2, gaugeΦ, map_mul]
      have h1 : conj (Complex.exp (Complex.I * (θ z : ℂ))) *
          Complex.exp (Complex.I * (θ z : ℂ)) = 1 := by
        rw [Complex.conj_mul', norm_phase_gauge]
        simp
      congr 1
      change _ = conj (u z) * _
      linear_combination (conj (u z) * covD A (dx k) φ (atPt t z)) * h1
    change E j z + _ = curv A dt (dx j) (atPt t z) + _
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => ?_)
    rw [hcur k]
    exact congrArg _ (congrArg₂ (· + ·) rfl
      (Finset.sum_congr rfl fun l _ => hdcurv l k l z hz))
  have hschr : ∀ z : HPlane, z.1 ∈ Ioo 0 S →
      schrSlice lam A φ t z.1 z.2 = Nt z := by
    intro z hs
    have hw : ((t, z.2) : HPlane) ∈ slab T := ⟨ht, mem_univ _⟩
    change schrTension lam (A.atS z.1) es ex (fun w => φ (z.1, w)) (t, z.2) =
      schrTension lam A dt dx φ (z.1, (t, z.2))
    unfold schrTension covLap
    rw [covD_atS hφ hs hw]
    simp only [covD_covD_atS hA hφ hs hw]
    rfl
  have hampS : ∀ (j : Fin 2) (z : HPlane), z.1 ∈ Ioo 0 S →
      ampSlice A φ t z.1 j z.2 = P j (atPt t z) := by
    intro j z hs
    have hw : ((t, z.2) : HPlane) ∈ slab T := ⟨ht, mem_univ _⟩
    change ampTension (A.atS z.1) es ex (fun w => φ (z.1, w)) j (t, z.2) =
      ampTension A dt dx φ j (z.1, (t, z.2))
    unfold ampTension current
    simp only [curv_atS hA hs hw, fderiv_curv_atS hA hs hw, covD_atS hφ hs hw]
    rfl
  have helec : ∀ (j : Fin 2) (s : ℝ), s ∈ Ioo 0 S → (fun x => E j (s, x)) = A.elec t s j := by
    intro j s hs
    funext x
    have hw : ((t, x) : HPlane) ∈ slab T := ⟨ht, mem_univ _⟩
    change curv A dt (dx j) (s, (t, x)) = curv (A.atS s) es (ex j) (t, x)
    rw [curv_atS hA hs hw]
    rfl
  -- the equations
  have hheatE : ∀ j, ∀ z ∈ slab S, fderiv ℝ (E j) z es = lap ex (E j) z := by
    intro j z hz
    have h1 := curv_heat (isOpen_dbox T S) hA h.heat none (some j) _ (atPt_mem_dbox (S := S) ht hz)
    change fderiv ℝ (fun y => C j (atPt t y)) z es = lap ex (fun y => C j (atPt t y)) z
    rw [fderiv_atPt (hCs _ _) ht hz, lap_atPt (hCs _ _) ht hz]
    exact sub_eq_zero.1 h1
  have hheatAmp : ∀ j, ∀ z ∈ slab S,
      fderiv ℝ (ampField B ψ E j) z es - lap ex (ampField B ψ E j) z =
        highSource B ψ j z + lowSource B ψ j z := by
    intro j z hz
    have hev : ampField B ψ E j =ᶠ[𝓝 z] fun y => P j (atPt t y) :=
      (hamp j).eventuallyEq_of_mem (hopen.mem_nhds hz)
    have hlap : lap ex (ampField B ψ E j) z = lap ex (fun y => P j (atPt t y)) z := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (fun y => fderiv ℝ (ampField B ψ E j) y (ex i)) =ᶠ[𝓝 z]
          fun y => fderiv ℝ (fun w => P j (atPt t w)) y (ex i) := by
        filter_upwards [hev.fderiv (𝕜 := ℝ)] with y hy
        rw [hy]
      rw [this.fderiv_eq]
    rw [hev.fderiv_eq, hlap, fderiv_atPt (hPs j) ht hz, lap_atPt (hPs j) ht hz]
    refine (ampTension_heat (isOpen_dbox T S) hA hφ h.heat j _ (atPt_mem_dbox ht hz)).trans ?_
    have hph : conj (Complex.exp (Complex.I * (θ z : ℂ))) *
        Complex.exp (Complex.I * (θ z : ℂ)) = 1 := by
      rw [Complex.conj_mul', norm_phase_gauge]
      simp
    have h1 : ∀ k l : Fin 2, conj (covD B (ex l) ψ z) * covD B (ex l) (covD B (ex k) ψ) z =
        conj (covD A (dx l) φ (atPt t z)) *
          covD A (dx l) (covD A (dx k) φ) (atPt t z) := by
      intro k l
      rw [hcovψ l z hz, hcovcovψ l k z hz, map_mul]
      linear_combination (conj (covD A (dx l) φ (atPt t z)) *
        covD A (dx l) (covD A (dx k) φ) (atPt t z)) * hph
    have h2 : ∀ l : Fin 2, conj (ψ z) * covD B (ex l) ψ z =
        conj (φ (atPt t z)) * covD A (dx l) φ (atPt t z) := by
      intro l
      rw [hcovψ l z hz, (hBψ z hz).2, gaugeΦ, map_mul]
      change _ = conj (u z) * _
      linear_combination (conj (u z) * covD A (dx l) φ (atPt t z)) * hph
    simp only [highSource, lowSource, h1, h2, hcurv _ _ z hz, Fin.sum_univ_two]
    ring
  have heqΨ : ∀ z ∈ slab S, parOp B Ψ z = schrSource lam B ψ E z := by
    intro z hz
    have h1 : parOp B Ψ z = parOp (gaugeA θ A') Ψ z := by
      unfold parOp covLap
      have h2 : ∀ (v : HPlane), ∀ y ∈ slab S, covD B v Ψ y = covD (gaugeA θ A') v Ψ y :=
        fun v y hy => hcovB _ _ _ y hy EventuallyEq.rfl
      rw [h2 es z hz]
      refine congrArg _ (Finset.sum_congr rfl fun j _ => hcovB _ _ _ z hz ?_)
      filter_upwards [hopen.mem_nhds hz] with y hy using h2 _ y hy
    have h3 : parOp A' Nt z = covD A ds N (atPt t z) - covLap A dx N (atPt t z) := by
      unfold parOp covLap
      have e1 : covD A' es Nt z = covD A ds N (atPt t z) := covD_atPt hNs ht hz es
      have e2 : ∀ j, covD A' (ex j) (covD A' (ex j) Nt) z =
          covD A (dx j) (covD A (dx j) N) (atPt t z) := fun j =>
        covD_covD_atPt hA hNs ht hz (ex j) (ex j)
      simp only [e1, e2]
    rw [h1, hΨ, parOp_gaugeSlab hA's hθs hNts hz, gaugeΦ, h3, hN,
      schrTension_heat (isOpen_dbox T S) hA hφ h.heat _ (atPt_mem_dbox ht hz)]
    set c := Complex.exp (Complex.I * (θ z : ℂ)) with hc
    have hph : conj c * c = 1 := by
      rw [Complex.conj_mul', hc, norm_phase_gauge]
      simp
    have hψz : ψ z = c * φ (atPt t z) := (hBψ z hz).2
    have hn : ∀ l : Fin 2, ‖covD B (ex l) ψ z‖ = ‖covD A (dx l) φ (atPt t z)‖ := fun l => by
      rw [hcovψ l z hz, norm_mul, norm_phase_gauge, one_mul]
    have hre : ∀ l : Fin 2, conj (ψ z) * covD B (ex l) ψ z =
        conj (φ (atPt t z)) * covD A (dx l) φ (atPt t z) := by
      intro l
      rw [hcovψ l z hz, hψz, map_mul]
      linear_combination (conj (φ (atPt t z)) * covD A (dx l) φ (atPt t z)) * hph
    have hEz : ∀ l : Fin 2, E l z = curv A dt (dx l) (atPt t z) := fun _ => rfl
    simp only [schrSource, hn, hre, hdcurv _ _ _ z hz, hEz]
    simp only [hcovψ _ z hz, hψz, ← hc, Fin.sum_univ_two]
    ring
  -- the bounds and the traces
  have hbE : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ s ∈ Ioo 0 S, ∀ j,
      eLpNorm (fun x : Plane => E j (s, x)) 2 volume ≤ M := by
    obtain ⟨M, hM, hb⟩ := h.elec_bound hlam hS
    exact ⟨M, hM, fun s hs j => (helec j s hs) ▸ hb t ht s hs j⟩
  have hbΨ : ∃ M : ℝ, ∀ z ∈ slab S, ‖Ψ z‖ ≤ M := by
    obtain ⟨M, hb⟩ := h.schr_bound hlam hS
    refine ⟨M, fun z hz => ?_⟩
    rw [hΨ, gaugeΦ, norm_mul, norm_phase_gauge, one_mul, ← hschr z hz.1]
    exact hb t ht _ hz.1 _
  obtain ⟨htrA, htrS⟩ := h.tension_trace hS ht
  have htrAmp : ∀ j, HasTrace 2 (ampField B ψ E j) 0 := by
    intro j K hK
    refine (htrA j K hK).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hS] with s hs
    have : (fun x => ampSlice A φ t s j x - (0 : Plane → ℝ) x) =
        fun x => ampField B ψ E j (s, x) - (0 : Plane → ℝ) x := by
      funext x
      rw [hampS j (s, x) hs, hamp j (show (s, x) ∈ slab S from ⟨hs, mem_univ _⟩)]
    rw [this]
  have htrΨ : HasTrace 2 Ψ 0 := by
    intro K hK
    refine (htrS K hK).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hS] with s hs
    have hm : ∀ x : Plane, ((s, x) : HPlane) ∈ slab S := fun x => ⟨hs, mem_univ _⟩
    have hc1 : Continuous fun x : Plane => Ψ (s, x) :=
      hΨs.continuousOn.comp_continuous (Continuous.prodMk_right s) hm
    have hc2 : Continuous fun x : Plane => Nt (s, x) :=
      hNts.continuousOn.comp_continuous (Continuous.prodMk_right s) hm
    have he : (fun x => schrSlice lam A φ t s x - (0 : Plane → ℂ) x) = fun x => Nt (s, x) := by
      funext x
      rw [hschr (s, x) hs, Pi.zero_apply, sub_zero]
    have he' : (fun x => Ψ (s, x) - (0 : Plane → ℂ) x) = fun x => Ψ (s, x) := by
      funext x
      rw [Pi.zero_apply, sub_zero]
    rw [he, he']
    refine eLpNorm_congr_norm_ae hc2.aestronglyMeasurable.restrict
      hc1.aestronglyMeasurable.restrict (Eventually.of_forall fun x => ?_)
    rw [hΨ, gaugeΦ, norm_mul, norm_phase_gauge, one_mul]
  refine ⟨B, ψ, E, Ψ, θ, ?_, hθx, hsl, fun s hs => ⟨fun j => helec j s hs, ?_⟩, hθ0⟩
  · exact
      { ext := hext
        smooth_E := fun j => contDiffOn_atPt_dbox (hCs _ _) ht
        heat_E := hheatE
        bound_E := hbE
        heat_amp := hheatAmp
        trace_amp := htrAmp
        smooth_Ψ := hΨs
        eq_Ψ := heqΨ
        bound_Ψ := hbΨ
        trace_Ψ := htrΨ }
  · funext x
    change Complex.exp (Complex.I * (θ (s, x) : ℂ)) * Nt (s, x) =
      Complex.exp (Complex.I * (θ (s, x) : ℂ)) * schrSlice lam A φ t s x
    rw [hschr (s, x) hs]

end Magnetic
