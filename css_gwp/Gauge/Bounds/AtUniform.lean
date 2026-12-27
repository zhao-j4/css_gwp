module

public import css_gwp.Gauge.Defs
public import css_gwp.Paradifferential.Box.Defs
import css_gwp.Tension.Main.FieldBounds
import css_gwp.Tension.TimeRegularity.Basic
import css_gwp.Caloric.ScalarBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Proposition 7.4, (7.9): the bound for `A_t` in caloric-temporal gauge

`∂_sA_t = ∂^ℓF_{ℓt}` and `A_t = 0` at `s = S`, and `‖∇F_{tx}(r)‖_∞ ≲ r⁻¹(1 + log^{1/2}(S/r))` by
(6.3) and the Brezis-Gallouet bound.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

section AtUniform

variable {lam T S : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}

private theorem atU_mem_dbox {r t : ℝ} (hr : r ∈ Ioo 0 S) (ht : t ∈ Ioo 0 T) (x : Plane) :
    (r, (t, x)) ∈ dbox T S :=
  ⟨hr, ht, mem_univ _⟩

private theorem atU_isOpen : IsOpen (dbox T S) :=
  isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_univ)

private theorem atU_contDiffOn_comp (hsm : ContDiffOn ℝ ∞ A (dboxClosed T S)) (v : DSpace) :
    ContDiffOn ℝ ∞ (fun w => A w v) (dbox T S) :=
  (hsm.clm_apply contDiffOn_const).mono
    (prod_mono Ioo_subset_Icc_self (prod_mono Ioo_subset_Icc_self Subset.rfl))

private theorem atU_contDiffOn_fderiv (hsm : ContDiffOn ℝ ∞ A (dboxClosed T S)) (v w : DSpace) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ (fun y => A y v) z w) (dbox T S) :=
  ((atU_contDiffOn_comp hsm v).fderiv_of_isOpen atU_isOpen (by simp)).clm_apply
    contDiffOn_const

private theorem atU_differentiableAt (hsm : ContDiffOn ℝ ∞ A (dboxClosed T S)) (v : DSpace)
    {z : DSpace} (hz : z ∈ dbox T S) : DifferentiableAt ℝ (fun w => A w v) z :=
  ((atU_contDiffOn_comp hsm v).contDiffAt (atU_isOpen.mem_nhds hz)).differentiableAt (by simp)

/-- The source term `‖φ‖_∞ ∑_j ‖D_jφ‖₂ + S⁻¹` of the elliptic equations, when
`‖φ‖_∞ ≤ C₁ a w` and `∑_j ‖D_jφ‖₂ ≤ 2a` with `a² = S⁻¹` and `w ≥ 1`. -/
theorem source_term_le {S a w C1 : ℝ} (hS : 0 < S) (ha : 0 ≤ a) (haa : a * a = S⁻¹)
    (hw : 1 ≤ w) (hC1 : 0 ≤ C1) {X Y : ℝ≥0∞} (hX : X ≤ ENNReal.ofReal (C1 * (a * w)))
    (hY : Y ≤ ENNReal.ofReal (2 * a)) :
    X * Y + ENNReal.ofReal S⁻¹ ≤ ENNReal.ofReal ((2 * C1 + 1) * S⁻¹ * w) := by
  have hw0 : 0 ≤ w := zero_le_one.trans hw
  have h1 : X * Y + ENNReal.ofReal S⁻¹ ≤ ENNReal.ofReal (C1 * (a * w) * (2 * a) + S⁻¹) := by
    rw [ENNReal.ofReal_add (by positivity) (inv_nonneg.2 hS.le),
      ENNReal.ofReal_mul (p := C1 * (a * w)) (by positivity)]
    gcongr
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have h3 : C1 * (a * w) * (2 * a) = 2 * C1 * S⁻¹ * w := by
    rw [← haa]
    ring
  have h4 : S⁻¹ ≤ S⁻¹ * w := le_mul_of_one_le_right (inv_nonneg.2 hS.le) hw
  rw [h3]
  linarith

/-- `F_{tj}` on a slice is the curvature of the connection on the box. -/
private theorem atU_elec_eq (hsm : ContDiffOn ℝ ∞ A (dboxClosed T S)) {r t : ℝ}
    (hr : r ∈ Ioo 0 S) (ht : t ∈ Ioo 0 T) (j : Fin 2) (x : Plane) :
    A.elec t r j x = fderiv ℝ (fun w => A w (dx j)) (r, (t, x)) dt -
      fderiv ℝ (fun w => A w dt) (r, (t, x)) (dx j) := by
  have key : ∀ (v : DSpace) (w : HPlane),
      fderiv ℝ (fun y : HPlane => A (r, y) v) (t, x) w =
        fderiv ℝ (fun z => A z v) (r, (t, x)) (0, w) := by
    intro v w
    have h1 := (atU_differentiableAt hsm v (atU_mem_dbox hr ht x)).hasFDerivAt.comp (t, x)
      (hasFDerivAt_prodMk_right r (t, x))
    have h2 : HasFDerivAt (fun y : HPlane => A (r, y) v)
        ((fderiv ℝ (fun z => A z v) (r, (t, x))).comp (ContinuousLinearMap.inr ℝ ℝ HPlane))
        (t, x) := h1
    rw [h2.fderiv]
    rfl
  have e1 : (fun y : HPlane => A.atS r y (ex j)) = fun y => A (r, y) (dx j) := rfl
  have e2 : (fun y : HPlane => A.atS r y es) = fun y => A (r, y) dt := rfl
  unfold DConn.elec curv
  rw [e1, e2, key, key]
  rfl

private theorem atU_contDiff_elec (hsm : ContDiffOn ℝ ∞ A (dboxClosed T S)) {r t : ℝ}
    (hr : r ∈ Ioo 0 S) (ht : t ∈ Ioo 0 T) (j : Fin 2) : ContDiff ℝ ∞ (A.elec t r j) := by
  have e : A.elec t r j = (fun z => fderiv ℝ (fun w => A w (dx j)) z dt -
      fderiv ℝ (fun w => A w dt) z (dx j)) ∘ fun y : Plane => (r, (t, y)) :=
    funext fun x => atU_elec_eq hsm hr ht j x
  rw [e]
  exact ((atU_contDiffOn_fderiv hsm (dx j) dt).sub
    (atU_contDiffOn_fderiv hsm dt (dx j))).comp_contDiff
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
      fun y => atU_mem_dbox hr ht y

/-- `∂_sA_t = -∂^ℓF_{tℓ}` on the open box, in caloric gauge. -/
private theorem atU_hasDerivAt (h : IsSmoothDP lam T S A φ X)
    (hA : ∀ z ∈ dboxClosed T S, A z ds = 0) {r t : ℝ} (hr : r ∈ Ioo 0 S) (ht : t ∈ Ioo 0 T)
    (x : Plane) : HasDerivAt (fun r => A (r, (t, x)) dt)
      (-∑ l, fderiv ℝ (A.elec t r l) x (e l)) r := by
  have hz := atU_mem_dbox hr ht x
  have hO := (atU_isOpen (T := T) (S := S)).mem_nhds hz
  have hd := (atU_differentiableAt h.smooth_A dt hz).hasFDerivAt
  have h1 := (hd.comp r (hasFDerivAt_prodMk_left (𝕜 := ℝ) r ((t, x) : HPlane))).hasDerivAt
  have h2 : HasDerivAt (fun r => A (r, (t, x)) dt)
      (fderiv ℝ (fun w => A w dt) (r, (t, x)) ds) r := h1
  refine h2.congr_deriv ?_
  have h3 := (h.heat _ hz).gauge none
  have h0 : fderiv ℝ (fun y => A y ds) (r, (t, x)) = 0 := by
    have : (fun y => A y ds) =ᶠ[𝓝 (r, (t, x))] fun _ => (0 : ℝ) := by
      filter_upwards [hO] with y hy
      exact hA y ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2.1, mem_univ _⟩
    rw [this.fderiv_eq, fderiv_const_apply]
  have h4 : curv A ds (dtx none) (r, (t, x)) = fderiv ℝ (fun w => A w dt) (r, (t, x)) ds := by
    change fderiv ℝ (fun w => A w dt) (r, (t, x)) ds -
      fderiv ℝ (fun y => A y ds) (r, (t, x)) dt = _
    rw [h0]
    simp
  rw [← h4, h3, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hdiff : DifferentiableAt ℝ (curv A (dx l) (dtx none)) (r, (t, x)) := by
    have hc : ContDiffOn ℝ ∞ (curv A (dx l) (dtx none)) (dbox T S) :=
      (atU_contDiffOn_fderiv h.smooth_A dt (dx l)).sub
        (atU_contDiffOn_fderiv h.smooth_A (dx l) dt)
    exact (hc.contDiffAt hO).differentiableAt (by simp)
  have hι : HasFDerivAt (fun y : Plane => ((r, (t, y)) : DSpace))
      ((ContinuousLinearMap.inr ℝ ℝ HPlane).comp (ContinuousLinearMap.inr ℝ ℝ Plane)) x :=
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) r ((t, x) : HPlane)).comp x
      (hasFDerivAt_prodMk_right t x)
  have h5 := hdiff.hasFDerivAt.comp x hι
  have h6 : (curv A (dx l) (dtx none) ∘ fun y : Plane => ((r, (t, y)) : DSpace)) =
      fun y => -A.elec t r l y := by
    funext y
    rw [atU_elec_eq h.smooth_A hr ht, neg_sub]
    rfl
  rw [h6] at h5
  have h7 := h5.fderiv
  rw [fderiv_fun_neg] at h7
  have h8 := congrArg (fun L : Plane →L[ℝ] ℝ => L (e l)) h7
  exact h8.symm

/-- The bound for `∂^ℓF_{ℓt}(r)` from (6.3) and the bound for `φ`. -/
private theorem atU_source {lam : ℝ} (hlam : 0 < lam) (hS : 0 < S) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (T : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (t r : ℝ),
      IsSmoothDP lam T S A φ X → t ∈ Ioo 0 T → r ∈ Ioo 0 S → ∀ x : Plane,
      |∑ l, fderiv ℝ (A.elec t r l) x (e l)| ≤
        K * (1 + Real.log (S / r) ^ (1 / 2 : ℝ)) / r := by
  obtain ⟨C, hC⟩ := elec_Lp hlam 1
  obtain ⟨C1, hC1⟩ := scalar_Linfty hlam
  refine ⟨C * (2 * C1 + 1) / S, by positivity, fun T A φ X t r h ht hr x => ?_⟩
  have hT : 0 < T := ht.1.trans ht.2
  have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have key := hC T S A φ X t r ⊤ hS h ht (Ioo_subset_Ioc_self hr) le_top
  have hexp : (1 / 2 : ℝ) - ((⊤ : ℝ≥0∞)⁻¹).toReal + ((1 : ℕ) : ℝ) / 2 = 1 := by
    rw [ENNReal.inv_top, ENNReal.toReal_zero, Nat.cast_one]
    norm_num
  rw [hexp, Real.rpow_one] at key
  obtain ⟨B, ψ, hext, hg, -⟩ := h.exists_sliceGauge hlam hT hS htI
  set a : ℝ := S ^ (-(1 / 2) : ℝ) with ha
  set w : ℝ := 1 + Real.log (S / r) ^ (1 / 2 : ℝ) with hw
  have ha0 : 0 ≤ a := Real.rpow_nonneg hS.le _
  have haa : a * a = S⁻¹ := by
    rw [ha, ← Real.rpow_add hS]
    norm_num [Real.rpow_neg_one]
  have hlog : 0 ≤ Real.log (S / r) := Real.log_nonneg <| by
    rw [le_div_iff₀ hr.1, one_mul]
    exact hr.2.le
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
  have hsum : ENNReal.ofReal r * ∑ j, gradNorm 1 ⊤ (A.elec t r j) ≤
      ENNReal.ofReal (C * (2 * C1 + 1) / S * w) := by
    refine key.trans ?_
    refine (mul_le_mul' le_rfl (source_term_le hS ha0 haa hw1 C1.coe_nonneg hφ hD)).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal (p := C), ← ENNReal.ofReal_mul C.coe_nonneg]
    exact le_of_eq (congrArg _ (by ring))
  set G := ∑ j, gradNorm 1 ⊤ (A.elec t r j) with hG
  have hGtop : G ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hr.1).ne'] at hsum
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hsum)
  have hGr : r * G.toReal ≤ C * (2 * C1 + 1) / S * w := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.1.le,
      ENNReal.toReal_ofReal (by positivity)] at this
  have hpt : ∀ l, |fderiv ℝ (A.elec t r l) x (e l)| ≤
      (gradNorm 1 ⊤ (A.elec t r l)).toReal := by
    intro l
    have hle : eLpNorm (fun y => fderiv ℝ (A.elec t r l) y (e l)) ⊤ volume ≤
        gradNorm 1 ⊤ (A.elec t r l) :=
      Finset.single_le_sum
        (f := fun J : Fin 1 → Fin 2 => eLpNorm (iterD e (List.ofFn J) (A.elec t r l)) ⊤ volume)
        (a := fun _ => l) (fun _ _ => zero_le) (Finset.mem_univ fun _ => l)
    have hfin : gradNorm 1 ⊤ (A.elec t r l) ≠ ⊤ :=
      ne_top_of_le_ne_top hGtop (Finset.single_le_sum
        (f := fun j => gradNorm 1 ⊤ (A.elec t r j)) (fun _ _ => zero_le) (Finset.mem_univ l))
    have hcont : Continuous fun y => fderiv ℝ (A.elec t r l) y (e l) :=
      ((atU_contDiff_elec h.smooth_A hr ht l).continuous_fderiv (by simp)).clm_apply
        continuous_const
    exact norm_le_of_eLpNorm_top_le_toReal hcont hfin hle x
  have hsumG : ∑ l, (gradNorm 1 ⊤ (A.elec t r l)).toReal = G.toReal :=
    (ENNReal.toReal_sum fun l _ => ne_top_of_le_ne_top hGtop (Finset.single_le_sum
      (f := fun j => gradNorm 1 ⊤ (A.elec t r j)) (fun _ _ => zero_le) (Finset.mem_univ l))).symm
  rw [le_div_iff₀ hr.1, mul_comm _ r]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hr.1.le) hGr
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => hpt l).trans_eq hsumG)

/-- Integration of `|f'| ≤ K (1 + log^{1/2}(S/r)) / r` from `s` to `S`, with `f(S) = 0`. -/
private theorem atU_integrate {S s K : ℝ} (hs : 0 < s) (hsS : s ≤ S) (hK : 0 ≤ K) {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Icc s S)) (hd : ∀ r ∈ Ioo s S, HasDerivAt f (f' r) r)
    (hb : ∀ r ∈ Ioo s S, |f' r| ≤ K * (1 + Real.log (S / r) ^ (1 / 2 : ℝ)) / r) (h0 : f S = 0) :
    |f s| ≤ 2 * K * (1 + Real.log (S / s) ^ 2) := by
  have hS : 0 < S := hs.trans_le hsS
  set L := Real.log (S / s) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg <| by rwa [le_div_iff₀ hs, one_mul]
  set M := K * (1 + L ^ (1 / 2 : ℝ)) with hM
  have hlogc : ContinuousOn (fun r => M * Real.log r) (Icc s S) :=
    continuousOn_const.mul (Real.continuousOn_log.mono fun r hr => (hs.trans_le hr.1).ne')
  have hM' : ∀ r ∈ Ioo s S, |f' r| ≤ M * r⁻¹ := by
    intro r hr
    have hr0 : 0 < r := hs.trans hr.1
    refine (hb r hr).trans ?_
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK) (inv_nonneg.2 hr0.le)
    have h1 : 0 ≤ Real.log (S / r) := Real.log_nonneg <| by
      rw [le_div_iff₀ hr0, one_mul]
      exact hr.2.le
    have h2 : Real.log (S / r) ≤ L :=
      Real.log_le_log (div_pos hS hr0) (div_le_div_of_nonneg_left hS.le hs hr.1.le)
    exact add_le_add le_rfl (Real.rpow_le_rpow h1 h2 (by norm_num))
  have hmono : ∀ σ : ℝ, |σ| = 1 → MonotoneOn (fun r => M * Real.log r + σ * f r) (Icc s S) := by
    intro σ hσ
    have hder : ∀ r ∈ Ioo s S,
        HasDerivAt (fun r => M * Real.log r + σ * f r) (M * r⁻¹ + σ * f' r) r := fun r hr =>
      ((Real.hasDerivAt_log (hs.trans hr.1).ne').const_mul M).add ((hd r hr).const_mul σ)
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun r => M * r⁻¹ + σ * f' r)
      (convex_Icc s S) (hlogc.add (continuousOn_const.mul hf)) (fun r hr => ?_) fun r hr => ?_
    · rw [interior_Icc] at hr
      exact (hder r hr).hasDerivWithinAt
    · rw [interior_Icc] at hr
      have h1 : |σ * f' r| ≤ M * r⁻¹ := by
        rw [abs_mul, hσ, one_mul]
        exact hM' r hr
      linarith [(abs_le.1 h1).1]
  have h1 := hmono 1 abs_one (left_mem_Icc.2 hsS) (right_mem_Icc.2 hsS) hsS
  have h2 := hmono (-1) (by rw [abs_neg, abs_one]) (left_mem_Icc.2 hsS) (right_mem_Icc.2 hsS) hsS
  simp only [h0, mul_zero, add_zero] at h1 h2
  have hlog : Real.log S - Real.log s = L := by rw [hL, Real.log_div hS.ne' hs.ne']
  have h3 : |f s| ≤ M * L := by
    rw [← hlog, abs_le]
    constructor <;> linarith
  refine h3.trans ?_
  have h4 : L ^ (1 / 2 : ℝ) ≤ 1 + L := by
    rw [← Real.sqrt_eq_rpow]
    nlinarith only [Real.sq_sqrt hL0, Real.sqrt_nonneg L, sq_nonneg (Real.sqrt L - 1)]
  have h5 : L ^ (1 / 2 : ℝ) * L ≤ 1 + L ^ 2 := by
    rw [← Real.sqrt_eq_rpow]
    nlinarith only [Real.sq_sqrt hL0, Real.sqrt_nonneg L, sq_nonneg (Real.sqrt L - L),
      sq_nonneg (L - 1)]
  have h6 : L ≤ 1 + L ^ 2 := by nlinarith only [sq_nonneg (L - 1), hL0]
  rw [hM, mul_assoc, mul_comm 2 K, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK
  nlinarith only [h5, h6]

end AtUniform

/-- **Proposition 7.4, (7.9)** (`eq:At-ctc`). -/
theorem at_uniform {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) : ∃ K : ℝ≥0, ∀ (T : ℝ)
    (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (t s : ℝ),
    0 < T → IsSmoothDP lam T S A φ X → IsCaloricTemporal T S A →
    t ∈ Icc 0 T → s ∈ Ioc 0 S →
    eLpNorm (dslice (fun z => A z dt) t s) ⊤ volume ≤
      K * ENNReal.ofReal (1 + Real.log (S / s) ^ 2) := by
  obtain ⟨K, hK, hsrc⟩ := atU_source hlam hS
  refine ⟨(2 * K).toNNReal, fun T A φ X t s hT h hA ht hs => ?_⟩
  set R := 2 * K * (1 + Real.log (S / s) ^ 2) with hR
  have hsI : s ∈ Icc 0 S := Ioc_subset_Icc_self hs
  have hpt : ∀ x : Plane, |A (s, (t, x)) dt| ≤ R := by
    intro x
    have hcont : ∀ r ∈ Icc (0 : ℝ) S, ContinuousOn (fun t => A (r, (t, x)) dt) (Icc 0 T) := by
      intro r hr
      refine (h.smooth_A.clm_apply contDiffOn_const).continuousOn.comp
        (f := fun t : ℝ => ((r, (t, x)) : DSpace)) (by fun_prop) fun t ht => ?_
      exact ⟨hr, ht, mem_univ _⟩
    have hint : ∀ t ∈ Ioo 0 T, |A (s, (t, x)) dt| ≤ R := by
      intro t ht
      have hc : ContinuousOn (fun r => A (r, (t, x)) dt) (Icc s S) := by
        refine (h.smooth_A.clm_apply contDiffOn_const).continuousOn.comp
          (f := fun r : ℝ => ((r, (t, x)) : DSpace)) (by fun_prop) fun r hr => ?_
        exact ⟨⟨hs.1.le.trans hr.1, hr.2⟩, Ioo_subset_Icc_self ht, mem_univ _⟩
      refine atU_integrate (f' := fun r => -∑ l, fderiv ℝ (A.elec t r l) x (e l)) hs.1 hs.2 hK hc
        (fun r hr => atU_hasDerivAt h hA.caloric ⟨hs.1.trans hr.1, hr.2⟩ ht x) (fun r hr => ?_)
        (hA.temporal t (Ioo_subset_Icc_self ht) x)
      rw [abs_neg]
      exact hsrc T A φ X t r h ht ⟨hs.1.trans hr.1, hr.2⟩ x
    have hcl : closure (Ioo 0 T) = Icc 0 T := closure_Ioo hT.ne
    exact le_on_closure hint (hcl ▸ (hcont s hsI).abs) continuousOn_const (hcl ▸ ht)
  have hb : eLpNorm (dslice (fun z => A z dt) t s) ⊤ volume ≤ ENNReal.ofReal R := by
    rw [eLpNorm_exponent_top]
    · exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact hpt x)
    · refine Continuous.aestronglyMeasurable ?_
      refine (h.smooth_A.clm_apply contDiffOn_const).continuousOn.comp_continuous
        (f := fun x : Plane => ((s, (t, x)) : DSpace)) (by fun_prop) fun x => ?_
      exact ⟨hsI, ht, mem_univ _⟩
  refine hb.trans_eq ?_
  change ENNReal.ofReal R = ENNReal.ofReal (2 * K) * _
  rw [hR, ENNReal.ofReal_mul (by positivity)]

end Magnetic
