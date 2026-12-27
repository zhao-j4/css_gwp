module

public import css_gwp.Magnetic.LpTheory.Bellman
public import css_gwp.Magnetic.Heat.HeatOp
import css_gwp.Magnetic.ParabolicBochner
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The energy inequality of the Bellman function along two heat flows

For `u = e^{tΔ} f`, `v = e^{tΔ} g` and a cutoff `χ ≥ 0`,
`2 ∫∫ χ |∂_j u ∂_k v| ≤ (K + 1) (∫ χ M(t₀) + ∫∫ |Δ χ| M)` with `M = |u|^p + |v|^q`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Magnetic

open Magnetic.Heat

/-! ### Jets of heat flows -/

/-- A real solution of the heat equation on `(0, ∞) × ℝ²` with its space derivatives. -/
structure HeatJet (u : ℝ → Plane → ℝ) (du ddu : Fin 2 → ℝ → Plane → ℝ) : Prop where
  cu : ContinuousOn (fun z : ℝ × Plane => u z.1 z.2) (Ioi 0 ×ˢ univ)
  cdu : ∀ i, ContinuousOn (fun z : ℝ × Plane => du i z.1 z.2) (Ioi 0 ×ˢ univ)
  cddu : ∀ i, ContinuousOn (fun z : ℝ × Plane => ddu i z.1 z.2) (Ioi 0 ×ˢ univ)
  smooth : ∀ t, 0 < t → ContDiff ℝ ∞ (u t)
  hdu : ∀ i t, 0 < t → ∀ y, HasLineDerivAt ℝ (u t) (du i t y) y (e i)
  hddu : ∀ i t, 0 < t → ∀ y, HasLineDerivAt ℝ (du i t) (ddu i t y) y (e i)
  hdt : ∀ t, 0 < t → ∀ x, HasDerivAt (fun s => u s x) (ddu 0 t x + ddu 1 t x) t

lemma heatJet_heat {f : Plane → ℝ} (hf : HeatAdm f) :
    HeatJet (fun t => heat t f) (fun i t => heatOp (kernDx i 1) f t)
      (fun i t => heatOp (kernDx i (kernDx i 1)) f t) := by
  have hfd : ∀ (i : Fin 2) (t : ℝ), 0 < t →
      (fun y => fderiv ℝ (heat t f) y (e i)) = heatOp (kernDx i 1) f t := fun i t ht =>
    funext fun y => by rw [fderiv_heat_apply hf ht, heatOp_kernDx_one]
  have hsecond : ∀ (i : Fin 2) (t : ℝ), 0 < t → ∀ y,
      fderiv ℝ (heatOp (kernDx i 1) f t) y (e i) = heatOp (kernDx i (kernDx i 1)) f t y := by
    intro i t ht y
    rw [(hasFDerivAt_heatOp_space hf _ ht y).fderiv]
    fin_cases i <;> simp [e, Fin.sum_univ_two]
  refine ⟨(contDiffOn_heat hf).continuousOn, fun i => (contDiffOn_heatOp hf _).continuousOn,
    fun i => (contDiffOn_heatOp hf _).continuousOn, fun t ht => contDiff_heat hf ht,
    fun i t ht y => ?_, fun i t ht y => ?_, fun t ht x => ?_⟩
  · have h := ((differentiable_heat hf ht) y).hasFDerivAt.hasLineDerivAt (e i)
    rwa [congrFun (hfd i t ht) y] at h
  · have h := (hasFDerivAt_heatOp_space hf (kernDx i 1) ht y).differentiableAt.hasFDerivAt
    have h' := h.hasLineDerivAt (e i)
    rwa [hsecond i t ht y] at h'
  · refine (hasDerivAt_heat_time hf ht x).congr_deriv ?_
    rw [Fin.sum_univ_two, hfd 0 t ht, hfd 1 t ht, hsecond 0 t ht, hsecond 1 t ht]

/-! ### Continuity of the Bellman function along continuous fields -/

section Cont

variable {X : Type*} [TopologicalSpace X] {S : Set X} {a b : X → ℝ} {p q d K : ℝ}

private lemma cont_bU (hd : 0 < d) (r : ℝ) (ha : ContinuousOn a S) :
    ContinuousOn (fun z => (a z ^ 2 + d ^ 2) ^ r) S :=
  ((ha.pow 2).add continuousOn_const).rpow_const fun z _ => Or.inl (bU_base_pos hd (a z)).ne'

private lemma cont_bM (hd : 0 < d) (ha : ContinuousOn a S) (hb : ContinuousOn b S) :
    ContinuousOn (fun z => bM p q d (a z) (b z)) S :=
  (cont_bU hd _ ha).add (cont_bU hd _ hb)

private lemma cont_bM_rpow (hd : 0 < d) (r : ℝ) (ha : ContinuousOn a S) (hb : ContinuousOn b S) :
    ContinuousOn (fun z => bM p q d (a z) (b z) ^ r) S :=
  (cont_bM hd ha hb).rpow_const fun z _ => Or.inl (bM_pos hd p q (a z) (b z)).ne'

private lemma cont_bQ (hd : 0 < d) (ha : ContinuousOn a S) (hb : ContinuousOn b S) :
    ContinuousOn (fun z => bQ p q d K (a z) (b z)) S :=
  (continuousOn_const.mul (cont_bM hd ha hb)).add ((ha.pow 2).mul (cont_bM_rpow hd _ ha hb))

private lemma cont_bU' (hd : 0 < d) (r : ℝ) (ha : ContinuousOn a S) :
    ContinuousOn (fun z => bU' r d (a z)) S :=
  (continuousOn_const.mul ha).mul (cont_bU hd _ ha)

private lemma cont_bQa (hd : 0 < d) (ha : ContinuousOn a S) (hb : ContinuousOn b S) :
    ContinuousOn (fun z => bQa p q d K (a z) (b z)) S :=
  ((continuousOn_const.mul (cont_bU' hd _ ha)).add
    ((continuousOn_const.mul ha).mul (cont_bM_rpow hd _ ha hb))).add
    ((((ha.pow 2).mul continuousOn_const).mul (cont_bM_rpow hd _ ha hb)).mul (cont_bU' hd _ ha))

private lemma cont_bQb (hd : 0 < d) (ha : ContinuousOn a S) (hb : ContinuousOn b S) :
    ContinuousOn (fun z => bQb p q d K (a z) (b z)) S :=
  (continuousOn_const.mul (cont_bU' hd _ hb)).add
    ((((ha.pow 2).mul continuousOn_const).mul (cont_bM_rpow hd _ ha hb)).mul (cont_bU' hd _ hb))

end Cont

/-! ### Slices -/

lemma cont_slice {F : ℝ → Plane → ℝ}
    (hF : ContinuousOn (fun z : ℝ × Plane => F z.1 z.2) (Ioi 0 ×ˢ univ)) {t : ℝ} (ht : 0 < t) :
    Continuous (F t) :=
  hF.comp_continuous (Continuous.prodMk_right t) fun _ => ⟨ht, mem_univ _⟩

lemma integrable_slice {φ : Plane → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    {F : Plane → ℝ} (hF : Continuous F) : Integrable (fun x => φ x * F x) :=
  (hφ.mul hF).integrable_of_hasCompactSupport hφc.mul_right

private lemma cont_integral {φ : Plane → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    {X : Type*} [TopologicalSpace X] {S : Set X} {F : X → Plane → ℝ}
    (hF : ContinuousOn (fun z : X × Plane => F z.1 z.2) (S ×ˢ univ)) :
    ContinuousOn (fun t => ∫ x, φ x * F t x) S := by
  refine continuousOn_integral_of_compact_support (k := tsupport φ) hφc ?_ fun t x _ hx => ?_
  · exact (hφ.comp continuous_snd).continuousOn.mul hF
  · simp [image_eq_zero_of_notMem_tsupport hx]

lemma intervalIntegrable_integral {φ : Plane → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) {F : ℝ → Plane → ℝ}
    (hF : ContinuousOn (fun z : ℝ × Plane => F z.1 z.2) (Ioi 0 ×ˢ univ)) {t0 t1 : ℝ}
    (h0 : 0 < t0) (h01 : t0 ≤ t1) :
    IntervalIntegrable (fun t => ∫ x, φ x * F t x) volume t0 t1 := by
  refine ((cont_integral hφ hφc hF).mono ?_).intervalIntegrable
  rw [uIcc_of_le h01]
  exact fun t ht => h0.trans_le ht.1

/-! ### The energy inequality for the Bellman function -/

/-- `|∂_1² χ| + |∂_2² χ|`. -/
@[expose] noncomputable def lapAbs (χ : Plane → ℝ) (x : Plane) : ℝ :=
  ∑ i : Fin 2, |fderiv ℝ (fun y => fderiv ℝ χ y (e i)) x (e i)|

private lemma contDiff_dir {χ : Plane → ℝ} (hχ : ContDiff ℝ ∞ χ) (v : Plane) :
    ContDiff ℝ ∞ fun y => fderiv ℝ χ y v :=
  (hχ.fderiv_right (m := ∞) (by exact_mod_cast le_rfl)).clm_apply contDiff_const

lemma continuous_lapAbs {χ : Plane → ℝ} (hχ : ContDiff ℝ ∞ χ) : Continuous (lapAbs χ) :=
  continuous_finsetSum _ fun i _ =>
    ((contDiff_dir (contDiff_dir hχ (e i)) (e i)).continuous).abs

lemma hasCompactSupport_lapAbs {χ : Plane → ℝ} (hχc : HasCompactSupport χ) :
    HasCompactSupport (lapAbs χ) := by
  have h : ∀ i : Fin 2, HasCompactSupport
      fun x => |fderiv ℝ (fun y => fderiv ℝ χ y (e i)) x (e i)| := fun i =>
    ((hχc.fderiv_apply ℝ (e i)).fderiv_apply ℝ (e i)).comp_left (g := abs) abs_zero
  have : lapAbs χ = (fun x => |fderiv ℝ (fun y => fderiv ℝ χ y (e 0)) x (e 0)|)
      + fun x => |fderiv ℝ (fun y => fderiv ℝ χ y (e 1)) x (e 1)| := by
    funext x; simp [lapAbs, Fin.sum_univ_two]
  rw [this]
  exact (h 0).add (h 1)

/-- Integration by parts twice. -/
private lemma integral_mul_second {χ w : Plane → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hw : ContDiff ℝ 2 w) (v : Plane) :
    ∫ x, χ x * fderiv ℝ (fun y => fderiv ℝ w y v) x v =
      ∫ x, w x * fderiv ℝ (fun y => fderiv ℝ χ y v) x v := by
  have hw1 : ContDiff ℝ 1 w := hw.of_le one_le_two
  have hdw : ContDiff ℝ 1 fun y => fderiv ℝ w y v :=
    (hw.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by exact_mod_cast le_top)
  have hdχ : ContDiff ℝ 1 fun y => fderiv ℝ χ y v :=
    (contDiff_dir hχ v).of_le (by exact_mod_cast le_top)
  have h1 := integral_mul_fderiv_of_tsupport_subset (μ := volume) isOpen_univ hdw.contDiffOn hχ1
    hχc (subset_univ _) v
  have h2 := integral_mul_fderiv_of_tsupport_subset (μ := volume) isOpen_univ hw1.contDiffOn hdχ
    (hχc.fderiv_apply ℝ v) (subset_univ _) v
  simp only [mul_comm (χ _)]
  rw [h2, h1, neg_neg]

section Energy

variable {p q d : ℝ} {u v : ℝ → Plane → ℝ} {du ddu dv ddv : Fin 2 → ℝ → Plane → ℝ}
  {χ : Plane → ℝ}

/-- The energy inequality at a fixed time. -/
private lemma slice_le (hpq : p.HolderConjugate q) (hp : 2 ≤ p) (hd : 0 < d)
    (Ju : HeatJet u du ddu) (Jv : HeatJet v dv ddv) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχ0 : ∀ x, 0 ≤ χ x) (j k : Fin 2) {t : ℝ} (ht : 0 < t) :
    2 * ∫ x, χ x * |du j t x * dv k t x| ≤
      -(∫ x, χ x * (bQa p q d (bellmanK p q) (u t x) (v t x) * (ddu 0 t x + ddu 1 t x)
          + bQb p q d (bellmanK p q) (u t x) (v t x) * (ddv 0 t x + ddv 1 t x)))
        + (bellmanK p q + 1) * ∫ x, lapAbs χ x * bM p q d (u t x) (v t x) := by
  set K := bellmanK p q with hKdef
  have hK : 0 ≤ K := bellmanK_nonneg hp hpq.symm.lt
  set w : Plane → ℝ := fun y => bQ p q d K (u t y) (v t y) with hw
  set H : Fin 2 → Plane → ℝ := fun i y =>
    bQaa p q d K (u t y) (v t y) * du i t y ^ 2
      + 2 * bQab p q d (u t y) (v t y) * du i t y * dv i t y
      + bQbb p q d K (u t y) (v t y) * dv i t y ^ 2 with hH
  have cu := cont_slice Ju.cu ht
  have cv := cont_slice Jv.cu ht
  have cdu : ∀ i, Continuous (du i t) := fun i => cont_slice (Ju.cdu i) ht
  have cdv : ∀ i, Continuous (dv i t) := fun i => cont_slice (Jv.cdu i) ht
  have cddu : ∀ i, Continuous (ddu i t) := fun i => cont_slice (Ju.cddu i) ht
  have cddv : ∀ i, Continuous (ddv i t) := fun i => cont_slice (Jv.cddu i) ht
  have hsm : ContDiff ℝ ∞ w := by
    have hU : ∀ (r : ℝ) (a : Plane → ℝ), ContDiff ℝ ∞ a → ContDiff ℝ ∞ fun y => bU r d (a y) :=
      fun r a ha => ((ha.pow 2).add contDiff_const).rpow_const_of_ne
        fun y => (bU_base_pos hd (a y)).ne'
    have hM : ContDiff ℝ ∞ fun y => bM p q d (u t y) (v t y) :=
      (hU p _ (Ju.smooth t ht)).add (hU q _ (Jv.smooth t ht))
    exact (contDiff_const.mul hM).add (((Ju.smooth t ht).pow 2).mul
      (hM.rpow_const_of_ne fun y => (bM_pos hd _ _ _ _).ne'))
  have hw2 : ContDiff ℝ 2 w := hsm.of_le (by
    have : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
    exact this)
  set D : Fin 2 → Plane → ℝ := fun i y =>
    bQa p q d K (u t y) (v t y) * du i t y + bQb p q d K (u t y) (v t y) * dv i t y with hD
  -- the chain rule along the coordinate lines
  have hfd : ∀ i, (fun y => fderiv ℝ w y (e i)) = D i := by
    intro i
    funext y
    have h1 : HasLineDerivAt ℝ w (D i y) y (e i) := by
      have h := hasDerivAt_bQ hd p q K (τ := 0) (Ju.hdu i t ht y) (Jv.hdu i t ht y)
      simpa only [zero_smul, add_zero] using! h
    have h2 := ((hsm.differentiable (by simp)) y).hasFDerivAt.hasLineDerivAt (e i)
    exact h2.unique h1
  have hfd2 : ∀ i y, fderiv ℝ (fun y => fderiv ℝ w y (e i)) y (e i) =
      H i y + (bQa p q d K (u t y) (v t y) * ddu i t y
        + bQb p q d K (u t y) (v t y) * ddv i t y) := by
    intro i y
    have h1 : HasLineDerivAt ℝ (D i) (H i y + (bQa p q d K (u t y) (v t y) * ddu i t y
        + bQb p q d K (u t y) (v t y) * ddv i t y)) y (e i) := by
      have ha := hasDerivAt_bQa hd p q K (τ := 0) (Ju.hdu i t ht y) (Jv.hdu i t ht y)
      have hb := hasDerivAt_bQb hd p q K (τ := 0) (Ju.hdu i t ht y) (Jv.hdu i t ht y)
      have h := (ha.mul (Ju.hddu i t ht y)).add (hb.mul (Jv.hddu i t ht y))
      refine h.congr_deriv ?_
      simp only [zero_smul, add_zero, hH]
      ring
    have hdiff : DifferentiableAt ℝ (fun y => fderiv ℝ w y (e i)) y :=
      (((hw2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
        one_ne_zero) y
    have h2 := hdiff.hasFDerivAt.hasLineDerivAt (e i)
    rw [hfd i] at h2 ⊢
    exact h2.unique h1
  have cQa : Continuous fun x => bQa p q d K (u t x) (v t x) :=
    continuousOn_univ.1 (cont_bQa hd cu.continuousOn cv.continuousOn)
  have cQb : Continuous fun x => bQb p q d K (u t x) (v t x) :=
    continuousOn_univ.1 (cont_bQb hd cu.continuousOn cv.continuousOn)
  have cM : Continuous fun x => bM p q d (u t x) (v t x) :=
    continuousOn_univ.1 (cont_bM hd cu.continuousOn cv.continuousOn)
  have cw : Continuous w := hsm.continuous
  have c2 : ∀ i, Continuous fun x => fderiv ℝ (fun y => fderiv ℝ w y (e i)) x (e i) := fun i =>
    (((hw2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous_fderiv
      one_ne_zero).clm_apply continuous_const
  set R : Fin 2 → Plane → ℝ := fun i y => bQa p q d K (u t y) (v t y) * ddu i t y
    + bQb p q d K (u t y) (v t y) * ddv i t y with hR
  have cR : ∀ i, Continuous (R i) := fun i => (cQa.mul (cddu i)).add (cQb.mul (cddv i))
  have cH : ∀ i, Continuous (H i) := fun i => by
    have : H i = fun y => fderiv ℝ (fun y => fderiv ℝ w y (e i)) y (e i) - R i y := by
      funext y; rw [hfd2 i y]; ring
    rw [this]
    exact (c2 i).sub (cR i)
  have cχ := hχ.continuous
  have hiH : ∀ i, Integrable fun x => χ x * H i x := fun i => integrable_slice cχ hχc (cH i)
  have hiR : ∀ i, Integrable fun x => χ x * R i x := fun i => integrable_slice cχ hχc (cR i)
  set L : Fin 2 → Plane → ℝ := fun i x => fderiv ℝ (fun y => fderiv ℝ χ y (e i)) x (e i) with hL
  have cL : ∀ i, Continuous (L i) := fun i =>
    (contDiff_dir (contDiff_dir hχ (e i)) (e i)).continuous
  have hLc : ∀ i, HasCompactSupport (L i) := fun i =>
    (hχc.fderiv_apply ℝ (e i)).fderiv_apply ℝ (e i)
  have hiL : ∀ i, Integrable fun x => w x * L i x := fun i => by
    simpa only [mul_comm] using integrable_slice (cL i) (hLc i) cw
  have hparts : ∀ i, (∫ x, χ x * H i x) + ∫ x, χ x * R i x = ∫ x, w x * L i x := by
    intro i
    rw [← integral_add (hiH i) (hiR i), ← integral_mul_second hχ hχc hw2 (e i)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [hfd2 i x, ← mul_add]
  have hsumR : (∫ x, χ x * (bQa p q d K (u t x) (v t x) * (ddu 0 t x + ddu 1 t x)
      + bQb p q d K (u t x) (v t x) * (ddv 0 t x + ddv 1 t x)))
      = (∫ x, χ x * R 0 x) + ∫ x, χ x * R 1 x := by
    rw [← integral_add (hiR 0) (hiR 1)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hR]
    ring
  -- convexity
  have hconv : 2 * ∫ x, χ x * |du j t x * dv k t x| ≤
      (∫ x, χ x * H 0 x) + ∫ x, χ x * H 1 x := by
    rw [← integral_add (hiH 0) (hiH 1), ← integral_const_mul]
    refine integral_mono
      ((integrable_slice cχ hχc ((cdu j).mul (cdv k)).abs).const_mul 2)
      ((hiH 0).add (hiH 1)) fun x => ?_
    simp only
    have hc := fun i => bellman_convex hd hp hpq (u t x) (v t x) (du i t x) (dv i t x)
    set m := bM p q d (u t x) (v t x) ^ (1 - 2 / p) with hm
    have hm0 : 0 < m := Real.rpow_pos_of_pos (bM_pos hd _ _ _ _) _
    have hsum : m * du j t x ^ 2 + m⁻¹ * dv k t x ^ 2 ≤ H 0 x + H 1 x := by
      have h1 : m * du j t x ^ 2 ≤ m * du 0 t x ^ 2 + m * du 1 t x ^ 2 := by
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ hm0.le
        fin_cases j
        · exact le_add_of_nonneg_right (sq_nonneg _)
        · exact le_add_of_nonneg_left (sq_nonneg _)
      have h2 : m⁻¹ * dv k t x ^ 2 ≤ m⁻¹ * dv 0 t x ^ 2 + m⁻¹ * dv 1 t x ^ 2 := by
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hm0.le)
        fin_cases k
        · exact le_add_of_nonneg_right (sq_nonneg _)
        · exact le_add_of_nonneg_left (sq_nonneg _)
      have h0 := hc 0
      have h1' := hc 1
      simp only [hH]
      linarith
    have hy : 2 * |du j t x * dv k t x| ≤ m * du j t x ^ 2 + m⁻¹ * dv k t x ^ 2 := by
      have h : 0 ≤ (m * |du j t x| - |dv k t x|) ^ 2 * m⁻¹ :=
        mul_nonneg (sq_nonneg _) (inv_nonneg.2 hm0.le)
      have e1 : (m * |du j t x| - |dv k t x|) ^ 2 * m⁻¹
          = m * |du j t x| ^ 2 + m⁻¹ * |dv k t x| ^ 2 - 2 * (|du j t x| * |dv k t x|) := by
        field_simp
        ring
      rw [e1, sq_abs, sq_abs, ← abs_mul] at h
      linarith
    have := mul_le_mul_of_nonneg_left (hy.trans hsum) (hχ0 x)
    linear_combination this
  have hbound : (∫ x, w x * L 0 x) + ∫ x, w x * L 1 x ≤
      (K + 1) * ∫ x, lapAbs χ x * bM p q d (u t x) (v t x) := by
    rw [← integral_add (hiL 0) (hiL 1), ← integral_const_mul]
    refine integral_mono ((hiL 0).add (hiL 1)) ((integrable_slice (continuous_lapAbs hχ)
      (hasCompactSupport_lapAbs hχc) cM).const_mul _) fun x => ?_
    simp only
    have hw0 : 0 ≤ w x := bQ_nonneg hd hK _ _ _ _
    have hwle : w x ≤ (K + 1) * bM p q d (u t x) (v t x) := bQ_le hd (by linarith) _ _ _ _
    calc w x * L 0 x + w x * L 1 x = w x * (L 0 x + L 1 x) := by ring
      _ ≤ w x * lapAbs χ x := by
          refine mul_le_mul_of_nonneg_left ?_ hw0
          rw [lapAbs, Fin.sum_univ_two]
          exact add_le_add (le_abs_self _) (le_abs_self _)
      _ ≤ (K + 1) * bM p q d (u t x) (v t x) * lapAbs χ x :=
          mul_le_mul_of_nonneg_right hwle (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      _ = (K + 1) * (lapAbs χ x * bM p q d (u t x) (v t x)) := by ring
  rw [hsumR]
  linarith [hparts 0, hparts 1]

/-- The energy inequality on a time interval. -/
private lemma energy_le (hpq : p.HolderConjugate q) (hp : 2 ≤ p) (hd : 0 < d)
    (Ju : HeatJet u du ddu) (Jv : HeatJet v dv ddv) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχ0 : ∀ x, 0 ≤ χ x) (j k : Fin 2) {t0 t1 : ℝ} (h0 : 0 < t0)
    (h01 : t0 ≤ t1) :
    2 * ∫ t in t0..t1, ∫ x, χ x * |du j t x * dv k t x| ≤
      (bellmanK p q + 1) * ((∫ x, χ x * bM p q d (u t0 x) (v t0 x))
        + ∫ t in t0..t1, ∫ x, lapAbs χ x * bM p q d (u t x) (v t x)) := by
  set K := bellmanK p q with hKdef
  have hK : 0 ≤ K := bellmanK_nonneg hp hpq.symm.lt
  have h1 : 0 < t1 := h0.trans_le h01
  have cχ := hχ.continuous
  set W : ℝ → Plane → ℝ := fun t x => bQ p q d K (u t x) (v t x) with hW
  set Wt : ℝ → Plane → ℝ := fun t x =>
    bQa p q d K (u t x) (v t x) * (ddu 0 t x + ddu 1 t x)
      + bQb p q d K (u t x) (v t x) * (ddv 0 t x + ddv 1 t x) with hWt
  have cW : ContinuousOn (fun z : ℝ × Plane => W z.1 z.2) (Ioi 0 ×ˢ univ) :=
    cont_bQ hd Ju.cu Jv.cu
  have cWt : ContinuousOn (fun z : ℝ × Plane => Wt z.1 z.2) (Ioi 0 ×ˢ univ) :=
    ((cont_bQa hd Ju.cu Jv.cu).mul ((Ju.cddu 0).add (Ju.cddu 1))).add
      ((cont_bQb hd Ju.cu Jv.cu).mul ((Jv.cddu 0).add (Jv.cddu 1)))
  have cM : ContinuousOn (fun z : ℝ × Plane => bM p q d (u z.1 z.2) (v z.1 z.2))
      (Ioi 0 ×ˢ univ) := cont_bM hd Ju.cu Jv.cu
  have cP : ContinuousOn (fun z : ℝ × Plane => |du j z.1 z.2 * dv k z.1 z.2|) (Ioi 0 ×ˢ univ) :=
    ((Ju.cdu j).mul (Jv.cdu k)).abs
  have hsub : Icc t0 t1 ⊆ Ioi 0 := fun t ht => h0.trans_le ht.1
  have hsubu : uIcc t0 t1 ⊆ Ioi 0 := by rwa [uIcc_of_le h01]
  -- the fundamental theorem of calculus and Fubini
  have hftc : ∀ x, ∫ t in t0..t1, χ x * Wt t x = χ x * W t1 x - χ x * W t0 x := by
    intro x
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => χ x * W t x)
      (fun t ht => ?_) ?_
    · have ht0 : 0 < t := hsubu ht
      exact (hasDerivAt_bQ hd p q K (Ju.hdt t ht0 x) (Jv.hdt t ht0 x)).const_mul _
    · refine (continuousOn_const.mul (cWt.comp (Continuous.prodMk_left x).continuousOn
        fun t ht => ⟨hsubu ht, mem_univ _⟩)).intervalIntegrable
  have hint : Integrable (Function.uncurry fun t x => χ x * Wt t x)
      ((volume.restrict (uIoc t0 t1)).prod volume) := by
    have hcomp : IntegrableOn (fun z : ℝ × Plane => χ z.2 * Wt z.1 z.2)
        (Icc t0 t1 ×ˢ tsupport χ) (volume.prod volume) :=
      (((cχ.comp continuous_snd).continuousOn.mul cWt).mono
        (prod_mono hsub (subset_univ _))).integrableOn_compact (isCompact_Icc.prod hχc)
    have hall : IntegrableOn (fun z : ℝ × Plane => χ z.2 * Wt z.1 z.2)
        (Icc t0 t1 ×ˢ univ) (volume.prod volume) := by
      refine hcomp.of_forall_sdiff_eq_zero (measurableSet_Icc.prod MeasurableSet.univ)
        fun z hz => ?_
      have : z.2 ∉ tsupport χ := fun h => hz.2 ⟨hz.1.1, h⟩
      simp [image_eq_zero_of_notMem_tsupport this]
    have hle : (volume.restrict (uIoc t0 t1)).prod (volume : Measure Plane)
        = (volume.prod volume).restrict (uIoc t0 t1 ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hle]
    exact hall.mono_set (prod_mono (by rw [uIoc_of_le h01]; exact Ioc_subset_Icc_self) subset_rfl)
  have hswap := intervalIntegral_integral_swap (a := t0) (b := t1) (μ := (volume : Measure Plane))
    (f := fun t x => χ x * Wt t x) hint
  have hG : ∫ t in t0..t1, ∫ x, χ x * Wt t x = (∫ x, χ x * W t1 x) - ∫ x, χ x * W t0 x := by
    rw [hswap, ← integral_sub (integrable_slice cχ hχc (cont_slice cW h1))
      (integrable_slice cχ hχc (cont_slice cW h0))]
    exact integral_congr_ae (Eventually.of_forall hftc)
  have iP := intervalIntegrable_integral cχ hχc (F := fun t x => |du j t x * dv k t x|) cP h0 h01
  have iW := intervalIntegrable_integral cχ hχc (F := Wt) cWt h0 h01
  have iM := intervalIntegrable_integral (continuous_lapAbs hχ) (hasCompactSupport_lapAbs hχc)
    (F := fun t x => bM p q d (u t x) (v t x)) cM h0 h01
  have hmono : ∫ t in t0..t1, 2 * ∫ x, χ x * |du j t x * dv k t x| ≤
      ∫ t in t0..t1, (-(∫ x, χ x * Wt t x)
        + (K + 1) * ∫ x, lapAbs χ x * bM p q d (u t x) (v t x)) :=
    intervalIntegral.integral_mono_on h01 (iP.const_mul 2) (iW.neg.add (iM.const_mul _))
      fun t ht => slice_le hpq hp hd Ju Jv hχ hχc hχ0 j k (hsub ht)
  have hsplit : ∫ t in t0..t1, (-(∫ x, χ x * Wt t x)
        + (K + 1) * ∫ x, lapAbs χ x * bM p q d (u t x) (v t x))
      = -(∫ t in t0..t1, ∫ x, χ x * Wt t x)
        + (K + 1) * ∫ t in t0..t1, ∫ x, lapAbs χ x * bM p q d (u t x) (v t x) := by
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_add iW.neg (iM.const_mul _)
  rw [intervalIntegral.integral_const_mul, hsplit, hG] at hmono
  have hend : 0 ≤ ∫ x, χ x * W t1 x :=
    integral_nonneg fun x => mul_nonneg (hχ0 x) (bQ_nonneg hd hK _ _ _ _)
  have hstart : ∫ x, χ x * W t0 x ≤ (K + 1) * ∫ x, χ x * bM p q d (u t0 x) (v t0 x) := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_slice cχ hχc (cont_slice cW h0))
      ((integrable_slice cχ hχc (cont_slice (F := fun t x => bM p q d (u t x) (v t x)) cM
        h0)).const_mul _) fun x => ?_
    have := mul_le_mul_of_nonneg_left
      (bQ_le hd (by linarith : 0 < p) q K (u t0 x) (v t0 x)) (hχ0 x)
    exact this.trans_eq (by ring)
  linear_combination hmono + hend + hstart

/-- The energy inequality with the regularisation `d` removed. -/
lemma energy_zero_le (hpq : p.HolderConjugate q) (hp : 2 ≤ p)
    (Ju : HeatJet u du ddu) (Jv : HeatJet v dv ddv) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχ0 : ∀ x, 0 ≤ χ x) (j k : Fin 2) {t0 t1 : ℝ} (h0 : 0 < t0)
    (h01 : t0 ≤ t1) :
    2 * ∫ t in t0..t1, ∫ x, χ x * |du j t x * dv k t x| ≤
      (bellmanK p q + 1) * ((∫ x, χ x * bM p q 0 (u t0 x) (v t0 x))
        + ∫ t in t0..t1, ∫ x, lapAbs χ x * bM p q 0 (u t x) (v t x)) := by
  have hp0 : 0 ≤ p / 2 := by linarith
  have hq0 : 0 ≤ q / 2 := by linarith [hpq.symm.lt]
  have hM : ∀ {X : Type} [TopologicalSpace X] {S : Set X} {δ a b : X → ℝ}, ContinuousOn δ S →
      ContinuousOn a S → ContinuousOn b S →
      ContinuousOn (fun z => bM p q (δ z) (a z) (b z)) S := by
    intro X _ S δ a b hδ ha hb
    exact (((ha.pow 2).add (hδ.pow 2)).rpow_const fun _ _ => Or.inr hp0).add
      (((hb.pow 2).add (hδ.pow 2)).rpow_const fun _ _ => Or.inr hq0)
  set Φ : ℝ → ℝ := fun δ => ∫ x, χ x * bM p q δ (u t0 x) (v t0 x) with hΦ
  set Ψ : ℝ → ℝ := fun δ => ∫ t in t0..t1,
    ∫ x, lapAbs χ x * bM p q δ (u (max t t0) x) (v (max t t0) x) with hΨ
  have cΦ : Continuous Φ := by
    refine continuousOn_univ.1 (cont_integral hχ.continuous hχc ?_)
    exact hM continuous_fst.continuousOn
      ((cont_slice Ju.cu h0).comp continuous_snd).continuousOn
      ((cont_slice Jv.cu h0).comp continuous_snd).continuousOn
  have cΨ : Continuous Ψ := by
    have hin : Continuous fun z : ℝ × ℝ =>
        ∫ x, lapAbs χ x * bM p q z.1 (u (max z.2 t0) x) (v (max z.2 t0) x) := by
      refine continuousOn_univ.1 (cont_integral (continuous_lapAbs hχ)
        (hasCompactSupport_lapAbs hχc) (X := ℝ × ℝ)
        (F := fun z x => bM p q z.1 (u (max z.2 t0) x) (v (max z.2 t0) x)) ?_)
      have hc : Continuous fun w : (ℝ × ℝ) × Plane => ((max w.1.2 t0, w.2) : ℝ × Plane) := by
        fun_prop
      have hmem : MapsTo (fun w : (ℝ × ℝ) × Plane => ((max w.1.2 t0, w.2) : ℝ × Plane))
          (univ ×ˢ univ) (Ioi 0 ×ˢ univ) := fun w _ =>
        ⟨h0.trans_le (le_max_right _ _), mem_univ _⟩
      exact hM (continuous_fst.comp continuous_fst).continuousOn
        (Ju.cu.comp hc.continuousOn hmem) (Jv.cu.comp hc.continuousOn hmem)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun δ t => ∫ x, lapAbs χ x * bM p q δ (u (max t t0) x) (v (max t t0) x)) hin t0 t1
  have hΨeq : ∀ δ, Ψ δ = ∫ t in t0..t1, ∫ x, lapAbs χ x * bM p q δ (u t x) (v t x) := by
    intro δ
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le h01] at ht
    simp only [max_eq_left ht.1]
  have hlim : Tendsto (fun δ => (bellmanK p q + 1) * (Φ δ + Ψ δ)) (𝓝[>] 0)
      (𝓝 ((bellmanK p q + 1) * (Φ 0 + Ψ 0))) :=
    (((cΦ.add cΨ).const_smul (bellmanK p q + 1)).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [← hΨeq 0]
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ => ?_)
  rw [hΨeq δ]
  exact energy_le hpq hp hδ Ju Jv hχ hχc hχ0 j k h0 h01

end Energy

end Magnetic
