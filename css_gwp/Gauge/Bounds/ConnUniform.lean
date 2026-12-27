module

public import css_gwp.Gauge.Defs
public import css_gwp.Paradifferential.Box.Defs
public import css_gwp.Picard.Defs
public import css_gwp.Caloric.ExtDefs
import css_gwp.Gauge.Bounds.Common
import css_gwp.Gauge.Bounds.AtUniform
import css_gwp.Paradifferential.Box.Slices
import css_gwp.Gauge.Helmholtz.Classes
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Picard.Growth.Terms
import css_gwp.Picard.Background.Jet
import css_gwp.Tension.Main.FieldBounds
import css_gwp.Tension.TimeRegularity.Elec
import css_gwp.Tension.TimeRegularity.Basic
import css_gwp.Gauge.HalfNorm
import css_gwp.Configurations.ConnSmooth.Sobolev
import css_gwp.Magnetic.Helmholtz
import css_gwp.Caloric.ScalarBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import css_gwp.Gauge.Potentials
import css_gwp.Gauge.CaloricBound
import css_gwp.Gauge.Bounds.CfBound
import css_gwp.Gauge.Bounds.DfBound
import css_gwp.Magnetic.Covariant.IterD

/-!
# Proposition 7.4, (7.8): the uniform bound for the magnetic potential

`A_x(t, s) = A_x(t, S) - ∫_s^S ∂^ℓF_{ℓx}`, `A_x(t, S) = ℙ^df A_x(t, S) + ℙ^cf A_x(t, S)`, and
`div A_x = div ℙ^cf A_x`. The curl free part is bounded by (7.6), the divergence free part at
`s = S` by Proposition 7.5 and Sobolev embedding, and the integral by (6.2).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

section ConnUniform

variable {lam T S : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}

/-- `‖∇F₁₂(r)‖_∞ ≤ K (1 + log^{1/2}(S/r)) r^{-1/2}`, integrable in `r`. -/
private theorem coU_mag {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (T : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (t r : ℝ),
      0 < T → IsSmoothDP lam T S A φ X → t ∈ Icc 0 T → r ∈ Ioo 0 S →
      gradNorm 1 ⊤ (A.mag t r) ≤ ENNReal.ofReal (M * r ^ (-(5 / 8) : ℝ)) := by
  obtain ⟨C, hC⟩ := magField_Lp 0
  obtain ⟨C1, hC1⟩ := scalar_Linfty hlam
  set M0 : ℝ := C * (2 * C1 + 1) / S with hM0
  have hM00 : 0 ≤ M0 := by positivity
  refine ⟨3 * M0 * S ^ (1 / 8 : ℝ), by positivity, fun T A φ X t r hT h ht hr => ?_⟩
  have key := hC lam T S A φ X t r ⊤ hlam hT hS h ht (Ioo_subset_Ioc_self hr) le_top
  have hexp : (1 / 2 : ℝ) - ((⊤ : ℝ≥0∞)⁻¹).toReal + ((0 : ℕ) : ℝ) / 2 = 1 / 2 := by
    rw [ENNReal.inv_top, ENNReal.toReal_zero, Nat.cast_zero]
    norm_num
  rw [hexp, zero_add] at key
  obtain ⟨B, ψ, hext, hg, -⟩ := h.exists_sliceGauge hlam hT hS ht
  set a : ℝ := S ^ (-(1 / 2) : ℝ) with ha
  set w : ℝ := 1 + Real.log (S / r) ^ (1 / 2 : ℝ) with hw
  have ha0 : 0 ≤ a := Real.rpow_nonneg hS.le _
  have haa : a * a = S⁻¹ := by
    rw [ha, ← Real.rpow_add hS]
    norm_num [Real.rpow_neg_one]
  have hSr : 1 ≤ S / r := by
    rw [le_div_iff₀ hr.1, one_mul]
    exact hr.2.le
  have hlog : 0 ≤ Real.log (S / r) := Real.log_nonneg hSr
  have hw1 : 1 ≤ w := le_add_of_nonneg_right (Real.rpow_nonneg hlog _)
  have hw0 : 0 ≤ w := zero_le_one.trans hw1
  have hφ : eLpNorm (dslice φ t r) ⊤ volume ≤ ENNReal.ofReal (C1 * (a * w)) := by
    rw [← hg.eLpNorm_eq (Ioo_subset_Ioc_self hr), ENNReal.ofReal_mul C1.coe_nonneg,
      ENNReal.ofReal_coe_nnreal]
    exact hC1 (1 / 2) S (X t 0) B ψ r le_rfl hS hext.mem hext.toFlow hr
  have hD : ∑ j, eLpNorm ((X t 0).Dφ j) 2 volume ≤ ENNReal.ofReal (2 * a) := by
    obtain ⟨-, -, hD, -, -⟩ := MemE.bounds le_rfl hlam hS hext.mem
    rw [Fin.sum_univ_two, two_mul, ENNReal.ofReal_add ha0 ha0]
    exact add_le_add (hD 0) (hD 1)
  have hsum : ENNReal.ofReal (r ^ (1 / 2 : ℝ)) * gradNorm 1 ⊤ (A.mag t r) ≤
      ENNReal.ofReal (M0 * w) := by
    refine key.trans ?_
    refine (mul_le_mul' le_rfl (source_term_le hS ha0 haa hw1 C1.coe_nonneg hφ hD)).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal (p := C), ← ENNReal.ofReal_mul C.coe_nonneg]
    refine le_of_eq (congrArg _ ?_)
    rw [hM0]
    ring
  have hrh : 0 < r ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hr.1 _
  -- the logarithm is absorbed in a small power
  have hw3 : w ≤ 3 * (S / r) ^ (1 / 8 : ℝ) := by
    have h1 : 1 ≤ (S / r) ^ (1 / 8 : ℝ) := Real.one_le_rpow hSr (by norm_num)
    have h2 : Real.log (S / r) ≤ ((S / r) ^ (1 / 8 : ℝ)) ^ 2 * 4 := by
      have h3 := Real.log_le_rpow_div (x := S / r) (ε := 1 / 4) (zero_le_one.trans hSr)
        (by norm_num)
      have h4 : (S / r) ^ (1 / 4 : ℝ) = ((S / r) ^ (1 / 8 : ℝ)) ^ 2 := by
        rw [← Real.rpow_mul_natCast (zero_le_one.trans hSr)]
        norm_num
      rw [h4] at h3
      linarith
    have h5 : Real.log (S / r) ^ (1 / 2 : ℝ) ≤ (S / r) ^ (1 / 8 : ℝ) * 2 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity)]
      linarith [h2]
    rw [hw]
    linarith
  have hfin : ENNReal.ofReal (M0 * w) / ENNReal.ofReal (r ^ (1 / 2 : ℝ)) =
      ENNReal.ofReal (M0 * w / r ^ (1 / 2 : ℝ)) := (ENNReal.ofReal_div_of_pos hrh).symm
  have h6 : gradNorm 1 ⊤ (A.mag t r) ≤ ENNReal.ofReal (M0 * w / r ^ (1 / 2 : ℝ)) := by
    rw [← hfin, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hrh).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hsum
  refine h6.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_iff₀ hrh]
  have h7 : (S / r) ^ (1 / 8 : ℝ) = S ^ (1 / 8 : ℝ) * (r ^ (-(5 / 8) : ℝ) * r ^ (1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hr.1, Real.div_rpow hS.le hr.1.le, div_eq_mul_inv,
      ← Real.rpow_neg hr.1.le]
    norm_num
  calc M0 * w ≤ M0 * (3 * (S / r) ^ (1 / 8 : ℝ)) := mul_le_mul_of_nonneg_left hw3 hM00
    _ = 3 * M0 * S ^ (1 / 8 : ℝ) * r ^ (-(5 / 8) : ℝ) * r ^ (1 / 2 : ℝ) := by
        rw [h7]
        ring

/-- The magnetic field as a slice of derivatives on the closed box. -/
private theorem coU_mag_eq (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S) {t r : ℝ}
    (ht : t ∈ Icc 0 T) (hr : r ∈ Icc 0 S) :
    A.mag t r = fun x => boxX T S [0] (connX A 1) (r, (t, x)) -
      boxX T S [1] (connX A 0) (r, (t, x)) := by
  funext x
  have h0 := congrFun (iterD_slice_eq_boxX hT hS (h.smooth_connX 1) hr ht [0]) x
  have h1 := congrFun (iterD_slice_eq_boxX hT hS (h.smooth_connX 0) hr ht [1]) x
  rw [← h0, ← h1]
  rfl

/-- `|∂_sA_k| ≤ |∇F₁₂|` on the open box. -/
private theorem coU_ds (h : IsSmoothDP lam T S A φ X) (hA : ∀ z ∈ dboxClosed T S, A z ds = 0)
    (hT : 0 < T) (hS : 0 < S) {r t : ℝ} (hr : r ∈ Ioo 0 S) (ht : t ∈ Ioo 0 T) (k : Fin 2)
    (x : Plane) {Q : ℝ} (hQ0 : 0 ≤ Q) (hQ : gradNorm 1 ⊤ (A.mag t r) ≤ ENNReal.ofReal Q) :
    ∃ d : ℝ, HasDerivAt (fun r => A (r, (t, x)) (dx k)) d r ∧ |d| ≤ Q := by
  have hrI : r ∈ Icc 0 S := Ioo_subset_Icc_self hr
  have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hz : (r, (t, x)) ∈ dbox T S := ⟨hr, ht, mem_univ _⟩
  have hopen : IsOpen (dbox T S) := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_univ)
  have hO := hopen.mem_nhds hz
  have hcl : dbox T S ⊆ dboxClosed T S :=
    prod_mono Ioo_subset_Icc_self (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hsm : ∀ v : DSpace, ContDiffOn ℝ ∞ (fun w => A w v) (dbox T S) := fun v =>
    (h.smooth_A.clm_apply contDiffOn_const).mono hcl
  have hd : ∀ v : DSpace, DifferentiableAt ℝ (fun w => A w v) (r, (t, x)) := fun v =>
    ((hsm v).contDiffAt hO).differentiableAt (by simp)
  have h1 := ((hd (dx k)).hasFDerivAt.comp r
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) r ((t, x) : HPlane))).hasDerivAt
  have h2 : HasDerivAt (fun r => A (r, (t, x)) (dx k))
      (fderiv ℝ (fun w => A w (dx k)) (r, (t, x)) ds) r := h1
  refine ⟨_, h2, ?_⟩
  have h0 : fderiv ℝ (fun y => A y ds) (r, (t, x)) = 0 := by
    have : (fun y => A y ds) =ᶠ[𝓝 (r, (t, x))] fun _ => (0 : ℝ) := by
      filter_upwards [hO] with y hy
      exact hA y (hcl hy)
    rw [this.fderiv_eq, fderiv_const_apply]
  have h4 : curv A ds (dtx (some k)) (r, (t, x)) =
      fderiv ℝ (fun w => A w (dx k)) (r, (t, x)) ds := by
    change fderiv ℝ (fun w => A w (dx k)) (r, (t, x)) ds -
      fderiv ℝ (fun y => A y ds) (r, (t, x)) (dx k) = _
    rw [h0]
    simp
  rw [← h4, (h.heat _ hz).gauge (some k)]
  -- the derivatives of the curvature are derivatives of the magnetic field
  have hterm : ∀ l : Fin 2, fderiv ℝ (curv A (dx l) (dtx (some k))) (r, (t, x)) (dx l) =
      fderiv ℝ (fun y => curv (A.slice t r) (e l) (e k) y) x (e l) := by
    intro l
    have hc : ContDiffOn ℝ ∞ (curv A (dx l) (dtx (some k))) (dbox T S) :=
      (((hsm (dx k)).fderiv_of_isOpen hopen (by simp)).clm_apply contDiffOn_const).sub
        (((hsm (dx l)).fderiv_of_isOpen hopen (by simp)).clm_apply contDiffOn_const)
    have hdc := (hc.contDiffAt hO).differentiableAt (by simp)
    have hι : HasFDerivAt (fun y : Plane => ((r, (t, y)) : DSpace))
        ((ContinuousLinearMap.inr ℝ ℝ HPlane).comp (ContinuousLinearMap.inr ℝ ℝ Plane)) x :=
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) r ((t, x) : HPlane)).comp x
        (hasFDerivAt_prodMk_right t x)
    have h5 := hdc.hasFDerivAt.comp x hι
    have h6 : (curv A (dx l) (dtx (some k)) ∘ fun y : Plane => ((r, (t, y)) : DSpace)) =
        fun y => curv (A.slice t r) (e l) (e k) y := by
      funext y
      have key : ∀ i j : Fin 2, fderiv ℝ (fun y => A.slice t r y (e j)) y (e i) =
          fderiv ℝ (fun w => A w (dx j)) (r, (t, y)) (dx i) := by
        intro i j
        have h1 := iterD_slice_eq_boxX hT hS (h.smooth_connX j) hrI htI [i]
        have h2 : boxX T S [i] (connX A j) (r, (t, y)) =
            fderiv ℝ (fun w => A w (dx j)) (r, (t, y)) (dx i) :=
          dBox_eq (some (some i)) ⟨hr, ht, mem_univ y⟩
        rw [← h2]
        exact congrFun h1 y
      change fderiv ℝ (fun w => A w (dx k)) (r, (t, y)) (dx l) -
          fderiv ℝ (fun w => A w (dx l)) (r, (t, y)) (dx k) =
        fderiv ℝ (fun y => A.slice t r y (e k)) y (e l) -
          fderiv ℝ (fun y => A.slice t r y (e l)) y (e k)
      rw [key, key]
    rw [h6] at h5
    exact (congrArg (fun L : Plane →L[ℝ] ℝ => L (e l)) h5.fderiv).symm
  simp only [hterm]
  -- only the other index contributes
  have hmagC : ContDiff ℝ ∞ (A.mag t r) := by
    rw [coU_mag_eq h hT hS htI hrI]
    exact (contDiff_slice_box (contDiffOn_boxX hT hS (h.smooth_connX 1) _) hrI htI).sub
      (contDiff_slice_box (contDiffOn_boxX hT hS (h.smooth_connX 0) _) hrI htI)
  have hpt : ∀ l : Fin 2, |fderiv ℝ (A.mag t r) x (e l)| ≤ Q := by
    intro l
    have hle : eLpNorm (fun y => fderiv ℝ (A.mag t r) y (e l)) ⊤ volume ≤ ENNReal.ofReal Q :=
      le_trans (Finset.single_le_sum
        (f := fun J : Fin 1 → Fin 2 => eLpNorm (iterD e (List.ofFn J) (A.mag t r)) ⊤ volume)
        (a := fun _ => l) (fun _ _ => zero_le) (Finset.mem_univ fun _ => l)) hQ
    have hcont : Continuous fun y => fderiv ℝ (A.mag t r) y (e l) :=
      (hmagC.continuous_fderiv (by simp)).clm_apply continuous_const
    have := norm_le_of_eLpNorm_top_le_toReal hcont ENNReal.ofReal_ne_top hle x
    rwa [ENNReal.toReal_ofReal hQ0] at this
  have hself : ∀ l : Fin 2, (fun y => curv (A.slice t r) (e l) (e l) y) = fun _ => (0 : ℝ) :=
    fun l => funext fun y => sub_self _
  have h01 : (fun y => curv (A.slice t r) (e 0) (e 1) y) = A.mag t r := rfl
  have h10 : (fun y => curv (A.slice t r) (e 1) (e 0) y) = fun y => -A.mag t r y :=
    funext fun y => (neg_sub _ _).symm
  rw [Fin.sum_univ_two]
  fin_cases k
  · change |fderiv ℝ (fun y => curv (A.slice t r) (e 0) (e 0) y) x (e 0) +
      fderiv ℝ (fun y => curv (A.slice t r) (e 1) (e 0) y) x (e 1)| ≤ Q
    rw [hself, h10, fderiv_const_apply, fderiv_fun_neg]
    simpa using hpt 1
  · change |fderiv ℝ (fun y => curv (A.slice t r) (e 0) (e 1) y) x (e 0) +
      fderiv ℝ (fun y => curv (A.slice t r) (e 1) (e 1) y) x (e 1)| ≤ Q
    rw [hself, h01, fderiv_const_apply]
    simpa using hpt 0

/-- `|A_x(t, S) - A_x(t, s)| ≤ K` on the closed box. -/
private theorem coU_sdiff {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) : ∃ Q : ℝ, 0 ≤ Q ∧
    ∀ (T : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig),
      0 < T → IsSmoothDP lam T S A φ X → (∀ z ∈ dboxClosed T S, A z ds = 0) →
      ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 S, ∀ (k : Fin 2) (x : Plane),
      |A (S, (t, x)) (dx k) - A (s, (t, x)) (dx k)| ≤ Q := by
  obtain ⟨M, hM, hmag⟩ := coU_mag hlam hS
  set N : ℝ := M * (8 / 3) with hN
  have hN0 : 0 ≤ N := by positivity
  refine ⟨N * S ^ (3 / 8 : ℝ), by positivity, fun T A φ X hT h hA t ht s hs k x => ?_⟩
  have hcs : ∀ t ∈ Icc 0 T, ContinuousOn (fun r => A (r, (t, x)) (dx k)) (Icc 0 S) :=
    fun t ht => (h.smooth_A.clm_apply contDiffOn_const).continuousOn.comp
      (f := fun r : ℝ => ((r, (t, x)) : DSpace)) (by fun_prop) fun r hr => ⟨hr, ht, mem_univ _⟩
  have hct : ∀ r ∈ Icc 0 S, ContinuousOn (fun t => A (r, (t, x)) (dx k)) (Icc 0 T) :=
    fun r hr => (h.smooth_A.clm_apply contDiffOn_const).continuousOn.comp
      (f := fun t : ℝ => ((r, (t, x)) : DSpace)) (by fun_prop) fun t ht => ⟨hr, ht, mem_univ _⟩
  have hSI : S ∈ Icc 0 S := right_mem_Icc.2 hS.le
  have hint : ∀ t ∈ Ioo 0 T, ∀ s ∈ Ioo 0 S,
      |A (S, (t, x)) (dx k) - A (s, (t, x)) (dx k)| ≤ N * S ^ (3 / 8 : ℝ) := by
    intro t ht s hs
    have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    set f : ℝ → ℝ := fun r => A (r, (t, x)) (dx k) with hf
    have hfc : ContinuousOn f (Icc s S) := (hcs t htI).mono (Icc_subset_Icc_left hs.1.le)
    set G : ℝ → ℝ := fun r => N * r ^ (3 / 8 : ℝ) with hG
    have hGc : ContinuousOn G (Icc s S) :=
      continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ => Or.inr (by norm_num))
    have hGd : ∀ r ∈ Ioo s S, HasDerivAt G (M * r ^ (-(5 / 8) : ℝ)) r := by
      intro r hr
      have h1 := (Real.hasDerivAt_rpow_const (x := r) (p := 3 / 8)
        (Or.inl (hs.1.trans hr.1).ne')).const_mul N
      have e1 : (3 / 8 : ℝ) - 1 = -(5 / 8) := by norm_num
      rw [e1] at h1
      refine h1.congr_deriv ?_
      rw [hN]
      ring
    have hmono : ∀ σ : ℝ, |σ| = 1 → MonotoneOn (fun r => G r + σ * f r) (Icc s S) := by
      intro σ hσ
      have hder : ∀ r ∈ Ioo s S, ∃ d : ℝ, HasDerivAt (fun r => G r + σ * f r) d r ∧ 0 ≤ d := by
        intro r hr
        have hrS : r ∈ Ioo 0 S := ⟨hs.1.trans hr.1, hr.2⟩
        have hQ0 : 0 ≤ M * r ^ (-(5 / 8) : ℝ) := mul_nonneg hM (Real.rpow_nonneg hrS.1.le _)
        obtain ⟨d, hd, hdb⟩ := coU_ds h hA hT hS hrS ht k x hQ0 (hmag T A φ X t r hT h htI hrS)
        refine ⟨_, (hGd r hr).add (hd.const_mul σ), ?_⟩
        have h1 : |σ * d| ≤ M * r ^ (-(5 / 8) : ℝ) := by
          rw [abs_mul, hσ, one_mul]
          exact hdb
        linarith [(abs_le.1 h1).1]
      choose! d hd hd0 using hder
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Icc s S)
        (hGc.add (continuousOn_const.mul hfc)) (fun r hr => ?_) fun r hr => ?_
      · rw [interior_Icc] at hr
        exact (hd r hr).hasDerivWithinAt
      · rw [interior_Icc] at hr
        exact hd0 r hr
    have h1 := hmono 1 abs_one (left_mem_Icc.2 hs.2.le) (right_mem_Icc.2 hs.2.le) hs.2.le
    have h2 := hmono (-1) (by rw [abs_neg, abs_one]) (left_mem_Icc.2 hs.2.le)
      (right_mem_Icc.2 hs.2.le) hs.2.le
    simp only at h1 h2
    have h3 : 0 ≤ G s := mul_nonneg hN0 (Real.rpow_nonneg hs.1.le _)
    change |f S - f s| ≤ G S
    rw [abs_le]
    constructor <;> linarith
  have hcl : closure (Ioo 0 T) = Icc 0 T := closure_Ioo hT.ne
  have hcl' : closure (Ioo 0 S) = Icc 0 S := closure_Ioo hS.ne
  have hint' : ∀ s ∈ Ioo 0 S, ∀ t ∈ Icc 0 T,
      |A (S, (t, x)) (dx k) - A (s, (t, x)) (dx k)| ≤ N * S ^ (3 / 8 : ℝ) := by
    intro s hs t ht
    have hsI : s ∈ Icc 0 S := Ioo_subset_Icc_self hs
    exact le_on_closure (fun t ht => hint t ht s hs)
      (hcl ▸ ((hct S hSI).sub (hct s hsI)).abs) continuousOn_const (hcl ▸ ht)
  exact le_on_closure (fun s hs => hint' s hs t ht)
    (hcl' ▸ (continuousOn_const.sub (hcs t ht)).abs) continuousOn_const (hcl' ▸ hs)

end ConnUniform

/-- `‖∂_j f‖_{H^2} ≤ 7 ‖f‖_{H^3}`. -/
private theorem coU_hNorm_fderiv (f : Plane → ℝ) (j : Fin 2) :
    hNorm 2 (fun x => fderiv ℝ f x (e j)) ≤ 7 * hNorm 3 f := by
  have hcomm : ∀ J : List (Fin 2),
      iterD e J (fun x => fderiv ℝ f x (e j)) = iterD e (J ++ [j]) f := by
    intro J
    induction J with
    | nil => rfl
    | cons i J ih =>
      funext x
      change fderiv ℝ (iterD e J fun x => fderiv ℝ f x (e j)) x (e i) = _
      rw [ih]
      rfl
  have hle : ∀ (J : List (Fin 2)), eLpNorm (iterD e J f) 2 volume ≤ gradNorm J.length 2 f := by
    intro J
    have := Finset.single_le_sum
      (f := fun I : Fin J.length → Fin 2 => eLpNorm (iterD e (List.ofFn I) f) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ J.get)
    rwa [List.ofFn_get] at this
  have hg : ∀ n ∈ Finset.range 4, gradNorm n 2 f ≤ hNorm 3 f := fun n hn =>
    Finset.single_le_sum (f := fun n => gradNorm n 2 f) (fun _ _ => zero_le) hn
  have h1 : ∀ n ∈ Finset.range 3, gradNorm n 2 (fun x => fderiv ℝ f x (e j)) ≤
      2 ^ n * hNorm 3 f := by
    intro n hn
    have h2 : ∀ J : Fin n → Fin 2,
        eLpNorm (iterD e (List.ofFn J) fun x => fderiv ℝ f x (e j)) 2 volume ≤ hNorm 3 f := by
      intro J
      rw [hcomm]
      refine (hle _).trans (hg _ ?_)
      rw [Finset.mem_range] at hn ⊢
      simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil]
      omega
    refine (Finset.sum_le_sum fun J _ => h2 J).trans (le_of_eq ?_)
    simp
  change ∑ n ∈ Finset.range 3, gradNorm n 2 (fun x => fderiv ℝ f x (e j)) ≤ _
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  ring

/-- `B = ℙ^df A_x` is bounded at `s = S`. -/
private theorem coU_df {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) : ∃ K : ℝ≥0, ∀ (T : ℝ)
    (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (B C : Fin 2 → DSpace → ℝ) (t : ℝ),
    0 < T → IsSmoothDP lam T S A φ X → (∀ z ∈ dboxClosed T S, A z ds = 0) →
    IsPotentialDecomp T S A B C → t ∈ Icc 0 T → ∀ k,
    eLpNorm (dslice (B k) t S) ⊤ volume ≤ K := by
  obtain ⟨K, hK⟩ := CaloricExt.df_bound hlam hS 1
  obtain ⟨Cm, hCm⟩ := eLpNorm_top_le_of_weak
  obtain ⟨Cl, hCl⟩ := eLpNorm_four_le_of_weak
  refine ⟨Cm * (K + 2 * (Cl * (K + 2 * K))), fun T A φ X B C t hT h hA hBC ht k => ?_⟩
  have hSI : S ∈ Icc 0 S := right_mem_Icc.2 hS.le
  have hSc : S ∈ Ioc 0 S := ⟨hS, le_rfl⟩
  obtain ⟨E, hE⟩ := h.exists_caloricExt_conn hlam hT hS hA ht
  obtain ⟨Bc, Cc, hdec, -, hbound, -⟩ := hK E
  obtain ⟨hH, hBc⟩ := hdec S hSc
  rw [hE S hSc] at hH
  have hae := (hH.unique (by norm_num) (by norm_num) (hBC.helmholtz t ht S hSI) k).1
  have heq : Bc S k = dslice (B k) t S := ((hBc k).continuous.ae_eq_iff_eq volume
    (contDiff_slice_box (hBC.smooth_df k) hSI ht).continuous).1 hae
  set f := dslice (B k) t S with hf
  have hfs : ContDiff ℝ ∞ f := contDiff_slice_box (hBC.smooth_df k) hSI ht
  have h4 : eLpNorm f 4 volume ≤ K := by
    rw [← heq]
    exact (Finset.single_le_sum (f := fun k => eLpNorm (Bc S k) 4 volume) (fun _ _ => zero_le)
      (Finset.mem_univ k)).trans (le_self_add.trans hbound)
  set g : Fin 2 → Plane → ℝ := fun j x => fderiv ℝ f x (e j) with hg
  have hgs : ∀ j, ContDiff ℝ ∞ (g j) := fun j => contDiff_iterD hfs [j]
  have hH1 : ∀ j, hNorm 1 (g j) ≤ K := by
    intro j
    have h1 : hNorm 1 (fun x => fderiv ℝ (Bc S k) x (e j)) ≤ K :=
      (Finset.single_le_sum
        (f := fun k => hNorm 1 fun x => fderiv ℝ (Bc S k) x (e j)) (fun _ _ => zero_le)
        (Finset.mem_univ k)).trans ((Finset.single_le_sum
          (f := fun j => ∑ k, hNorm 1 fun x => fderiv ℝ (Bc S k) x (e j)) (fun _ _ => zero_le)
          (Finset.mem_univ j)).trans (le_add_self.trans hbound))
    rwa [heq] at h1
  have h0 : ∀ j, eLpNorm (g j) 2 volume ≤ K := by
    intro j
    have h1 : gradNorm 0 2 (g j) ≤ hNorm 1 (g j) :=
      Finset.single_le_sum (f := fun n => gradNorm n 2 (g j)) (fun _ _ => zero_le)
        (Finset.mem_range.2 (by norm_num : 0 < 2))
    have h2 : gradNorm 0 2 (g j) = eLpNorm (g j) 2 volume := by
      simp [gradNorm]
    exact h2 ▸ h1.trans (hH1 j)
  have h2 : ∀ j l, eLpNorm (fun x => fderiv ℝ (g j) x (e l)) 2 volume ≤ K := by
    intro j l
    have h1 : gradNorm 1 2 (g j) ≤ hNorm 1 (g j) :=
      Finset.single_le_sum (f := fun n => gradNorm n 2 (g j)) (fun _ _ => zero_le)
        (Finset.mem_range.2 (by norm_num : 1 < 2))
    refine le_trans ?_ (h1.trans (hH1 j))
    exact Finset.single_le_sum
      (f := fun J : Fin 1 → Fin 2 => eLpNorm (iterD e (List.ofFn J) (g j)) 2 volume)
      (a := fun _ => l) (fun _ _ => zero_le) (Finset.mem_univ fun _ => l)
  have hmem : ∀ (u : Plane → ℝ), ContDiff ℝ ∞ u → ∀ (p : ℝ≥0∞), p ≠ 0 → ∀ M : ℝ≥0,
      eLpNorm u p volume ≤ M → MemLp u p volume := fun u _ p hp M hu =>
    (memLp_iff_eLpNorm_of_ne_zero hp).2 (hu.trans_lt ENNReal.coe_lt_top)
  have hweak : ∀ (u : Plane → ℝ), ContDiff ℝ ∞ u → ∀ j,
      HasWeakDeriv univ (e j) u (fun x => fderiv ℝ u x (e j)) := fun u hu j =>
    hasWeakDeriv_of_contDiffOn (Ω := univ) isOpen_univ
      (hu.of_le (m := 1) (by exact_mod_cast le_top)).contDiffOn (e j)
  have hg4 : ∀ j, eLpNorm (g j) 4 volume ≤ (Cl * (K + 2 * K) : ℝ≥0) := by
    intro j
    have h3 := hCl (g j) (fun l x => fderiv ℝ (g j) x (e l))
      (hmem _ (hgs j) 2 two_ne_zero K (h0 j))
      (fun l => hmem _ (contDiff_iterD (hgs j) [l]) 2 two_ne_zero K (h2 j l))
      (fun l => hweak _ (hgs j) l)
    refine h3.2.trans ?_
    rw [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_mul]
    refine mul_le_mul' le_rfl (add_le_add (h0 j) ?_)
    rw [Fin.sum_univ_two, ENNReal.coe_ofNat, two_mul]
    exact add_le_add (h2 j 0) (h2 j 1)
  have h5 := hCm f g (hmem _ hfs 4 (by norm_num) K h4)
    (fun j => hmem _ (hgs j) 4 (by norm_num) _ (hg4 j)) (fun j => hweak _ hfs j)
  refine h5.trans ?_
  rw [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_mul 2]
  refine mul_le_mul' le_rfl (add_le_add h4 ?_)
  rw [Fin.sum_univ_two, ENNReal.coe_ofNat, two_mul]
  exact add_le_add (hg4 0) (hg4 1)

/-- **Proposition 7.4, (7.8)** (`eq:Ax-ctc`). -/
theorem conn_uniform {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) : ∃ K : ℝ≥0, ∀ (T : ℝ)
    (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (t s : ℝ),
    0 < T → IsSmoothDP lam T S A φ X → IsCaloricTemporal T S A → (∀ x, A.divX 0 S x = 0) →
    t ∈ Icc 0 T → s ∈ Icc 0 S →
    ∑ k, eLpNorm (A.pot t s k) ⊤ volume + eLpNorm (A.divX t s) ⊤ volume ≤
      K * ENNReal.ofReal (1 + T) := by
  obtain ⟨K1, hK1⟩ := cf_bound hlam hS 3
  obtain ⟨Kb, hKb⟩ := coU_df hlam hS
  obtain ⟨Q, hQ0, hQ⟩ := coU_sdiff hlam hS
  obtain ⟨Ct, hCt⟩ := Growth.eLpNorm_top_le
  refine ⟨2 * (Kb + Ct * K1 + Q.toNNReal) + 2 * (Ct * (7 * K1)),
    fun T A φ X t s hT h hA hdiv ht hs => ?_⟩
  obtain ⟨B, C, hBC⟩ := h.exists_potentialDecomp hT hS hA.caloric
  have hSI : S ∈ Icc 0 S := right_mem_Icc.2 hS.le
  set τ : ℝ≥0∞ := ENNReal.ofReal (1 + T) with hτ
  have hτ1 : 1 ≤ τ := ENNReal.one_le_ofReal.2 (by linarith)
  have hTτ : ENNReal.ofReal T ≤ τ := ENNReal.ofReal_le_ofReal (by linarith)
  have hBs : ∀ r ∈ Icc 0 S, ∀ k, ContDiff ℝ ∞ (dslice (B k) t r) := fun r hr k =>
    contDiff_slice_box (hBC.smooth_df k) hr ht
  have hCs : ∀ r ∈ Icc 0 S, ∀ k, ContDiff ℝ ∞ (dslice (C k) t r) := fun r hr k =>
    contDiff_slice_box (hBC.smooth_cf k) hr ht
  have hAs : ∀ r ∈ Icc 0 S, ∀ k, ContDiff ℝ ∞ (A.pot t r k) := fun r hr k =>
    contDiff_slice_box (h.smooth_A.clm_apply (contDiffOn_const (c := dx k))) hr ht
  have hsum : ∀ r ∈ Icc 0 S, ∀ k, A.pot t r k =
      fun x => dslice (B k) t r x + dslice (C k) t r x := fun r hr k =>
    ((hAs r hr k).continuous.ae_eq_iff_eq volume
      ((hBs r hr k).continuous.add (hCs r hr k).continuous)).1 ((hBC.helmholtz t ht r hr).add k)
  have hC3 : ∀ r ∈ Icc 0 S, ∀ k, hNorm 3 (dslice (C k) t r) ≤ K1 * τ := by
    intro r hr k
    exact (Finset.single_le_sum (f := fun k => hNorm 3 (dslice (C k) t r)) (fun _ _ => zero_le)
      (Finset.mem_univ k)).trans ((hK1 T A φ X B C t r hT h hA hdiv hBC ht hr).trans
        (mul_le_mul' le_rfl hTτ))
  have hfin : (K1 : ℝ≥0∞) * τ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  have htop : ∀ (u : Plane → ℝ), ContDiff ℝ ∞ u → ∀ M : ℝ≥0∞, M < ⊤ → hNorm 2 u ≤ M →
      eLpNorm u ⊤ volume ≤ Ct * M := by
    intro u hu M hM huM
    have h1 : hNorm 2 u = gradNorm 0 2 u + gradNorm 1 2 u + gradNorm 2 2 u := by
      simp [hNorm, Finset.sum_range_succ]
    refine (hCt u hu (huM.trans_lt hM)).trans (mul_le_mul' le_rfl ?_)
    rw [← h1]
    exact huM
  have hCtop : ∀ r ∈ Icc 0 S, ∀ k, eLpNorm (dslice (C k) t r) ⊤ volume ≤ Ct * (K1 * τ) := by
    intro r hr k
    refine htop _ (hCs r hr k) _ hfin (le_trans ?_ (hC3 r hr k))
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by norm_num))
  have hdC : ∀ k j, eLpNorm (fun x => fderiv ℝ (dslice (C k) t s) x (e j)) ⊤ volume ≤
      Ct * (7 * (K1 * τ)) := by
    intro k j
    refine htop _ (contDiff_iterD (hCs s hs k) [j]) _
      (ENNReal.mul_lt_top (by norm_num) hfin) ?_
    exact (coU_hNorm_fderiv _ j).trans (mul_le_mul' le_rfl (hC3 s hs k))
  -- the potential
  have hA1 : ∀ k, eLpNorm (A.pot t s k) ⊤ volume ≤ (Kb + Ct * K1 + Q.toNNReal : ℝ≥0) * τ := by
    intro k
    set D : Plane → ℝ := fun x => A.pot t S k x - A.pot t s k x with hD
    have hDc : Continuous D := (hAs S hSI k).continuous.sub (hAs s hs k).continuous
    have hDb : eLpNorm D ⊤ volume ≤ ENNReal.ofReal Q := by
      rw [eLpNorm_exponent_top hDc.aestronglyMeasurable]
      refine eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]
      exact hQ T A φ X hT h hA.caloric t ht s hs k x
    have e1 : A.pot t s k = (dslice (B k) t S + dslice (C k) t S) - D := by
      funext x
      have := congrFun (hsum S hSI k) x
      simp only [hD, Pi.sub_apply, Pi.add_apply]
      linarith
    rw [e1]
    refine (eLpNorm_sub_le le_top).trans ?_
    refine (add_le_add ((eLpNorm_add_le le_top).trans
      (add_le_add (hKb T A φ X B C t hT h hA.caloric hBC ht k) (hCtop S hSI k))) hDb).trans ?_
    have e2 : ((Kb + Ct * K1 + Q.toNNReal : ℝ≥0) : ℝ≥0∞) * τ =
        Kb * τ + Ct * (K1 * τ) + ENNReal.ofReal Q * τ := by
      have e3 : (Q.toNNReal : ℝ≥0∞) = ENNReal.ofReal Q := rfl
      rw [ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_mul, e3]
      ring
    rw [e2]
    exact add_le_add (add_le_add (le_mul_of_one_le_right zero_le hτ1) le_rfl)
      (le_mul_of_one_le_right zero_le hτ1)
  -- the divergence
  have hdivB : ∀ x, fderiv ℝ (dslice (B 0) t s) x (e 0) +
      fderiv ℝ (dslice (B 1) t s) x (e 1) = 0 := by
    have hB1 : ∀ k, ContDiff ℝ 1 (dslice (B k) t s) := fun k =>
      (hBs s hs k).of_le (by exact_mod_cast le_top)
    refine eq_zero_of_integral_mul_test
      (g := fun x => fderiv ℝ (dslice (B 0) t s) x (e 0) + fderiv ℝ (dslice (B 1) t s) x (e 1))
      ?_ fun η hη hc => ?_
    · exact (((hB1 0).continuous_fderiv one_ne_zero).clm_apply continuous_const).add
        (((hB1 1).continuous_fderiv one_ne_zero).clm_apply continuous_const)
    · have h1 := (hBC.helmholtz t ht s hs).div_free η hη hc
      rw [integral_div_of_contDiff (a := fun k => dslice (B k) t s) hB1 hη hc, neg_eq_zero] at h1
      exact h1
  have hdivX : A.divX t s = fun x => fderiv ℝ (dslice (C 0) t s) x (e 0) +
      fderiv ℝ (dslice (C 1) t s) x (e 1) := by
    funext x
    have h1 : ∀ k, fderiv ℝ (A.pot t s k) x (e k) =
        fderiv ℝ (dslice (B k) t s) x (e k) + fderiv ℝ (dslice (C k) t s) x (e k) := by
      intro k
      rw [hsum s hs k, fderiv_fun_add ((hBs s hs k).differentiable (by simp) x)
        ((hCs s hs k).differentiable (by simp) x)]
      rfl
    unfold DConn.divX
    rw [Fin.sum_univ_two, h1, h1]
    linear_combination hdivB x
  have hA2 : eLpNorm (A.divX t s) ⊤ volume ≤ (2 * (Ct * (7 * K1)) : ℝ≥0) * τ := by
    rw [hdivX]
    refine (eLpNorm_add_le le_top).trans
      ((add_le_add (hdC 0 0) (hdC 1 1)).trans (le_of_eq ?_))
    push_cast
    ring
  have e4 : ((2 * (Kb + Ct * K1 + Q.toNNReal) + 2 * (Ct * (7 * K1)) : ℝ≥0) : ℝ≥0∞) * τ =
      (∑ _k : Fin 2, ((Kb + Ct * K1 + Q.toNNReal : ℝ≥0) : ℝ≥0∞) * τ) +
        (2 * (Ct * (7 * K1)) : ℝ≥0) * τ := by
    rw [Fin.sum_univ_two]
    push_cast
    ring
  rw [e4]
  exact add_le_add (Finset.sum_le_sum fun k _ => hA1 k) hA2

end Magnetic
