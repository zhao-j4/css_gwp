module

public import css_gwp.Continuation.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import css_gwp.Continuation.AbstractEnergy.Flux
import css_gwp.Continuation.L2Lipschitz
import css_gwp.Continuation.L2Lipschitz.Classes
import css_gwp.Conservation.Transport
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Proposition 4.8: the estimate for the charge density

`∂_t (1 - |φ|²)² = ∂^j (4 (1 - |φ|²) Im(φ̄ 𝐃_j φ)) + 8 ∑_j Re(φ̄ 𝐃_j φ) Im(φ̄ 𝐃_j φ)`, hence
`d/dt ‖1 - |φ|²‖²_{L²} = 8 ∫ ∑_j Re(φ̄ 𝐃_j φ) Im(φ̄ 𝐃_j φ) dx`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- `‖Re a Im a - Re b Im b‖ ≤ ‖a - b‖ (‖a‖ + ‖b‖)`. -/
private theorem norm_re_mul_im_sub_le (a b : ℂ) :
    ‖a.re * a.im - b.re * b.im‖ ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by
  have h : a.re * a.im - b.re * b.im = (a - b).re * a.im + b.re * (a - b).im := by
    rw [Complex.sub_re, Complex.sub_im]
    ring
  rw [h, mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _) (norm_nonneg _)
      (norm_nonneg _)
  · rw [norm_mul, mul_comm ‖a - b‖]
    exact mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _) (norm_nonneg _)
      (norm_nonneg _)

/-- Proposition 4.8: the estimate for the charge density. -/
theorem charge_estimate {lam T : ℝ} {A : HConn} {φ : HPlane → ℂ} {X : ℝ → FEConfig}
    (h : IsSmoothSolution lam T A φ X) :
    ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s => chargeSq (sl φ s)) t ∧
      |deriv (fun s => chargeSq (sl φ s)) t| ≤
        4 * (eLpNorm (sl φ t) ⊤ volume).toReal ^ 2 * covSq 1 (sliceA A t) (sl φ t) := by
  intro t₀ ht₀
  have hT : 0 < T := ht₀.1.trans ht₀.2
  have hopen : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hK : slab T ⊆ Icc 0 T ×ˢ univ := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hA := h.smooth_A.mono hK
  have hφ := h.smooth_φ.mono hK
  have hz : ∀ z ∈ slab T, slab T ∈ 𝓝 z := fun z hz => hopen.mem_nhds hz
  -- the density, the flux and the source
  set q : HPlane → ℝ := fun z => 1 - ‖φ z‖ ^ 2 with hq
  set ρ : HPlane → ℝ := fun z => q z ^ 2 with hρ
  set g : Fin 2 → HPlane → ℝ := fun j z => 4 * (q z * current A φ (ex j) z) with hg
  set w : Fin 2 → ℝ → Plane → ℂ := fun j s x =>
    conj (sl φ s x) * iterCovD (sliceA A s) e [j] (sl φ s) x with hw
  set σ : HPlane → ℝ := fun z => 8 * ∑ j, (w j z.1 z.2).re * (w j z.1 z.2).im with hσ
  have hqc : ContDiffOn ℝ ∞ q (slab T) := contDiffOn_const.sub (hφ.norm_sq ℝ)
  have hρc : ContDiffOn ℝ 1 ρ (slab T) :=
    (hqc.pow 2).of_le (WithTop.coe_le_coe.2 le_top)
  have hwz : ∀ j, ∀ z ∈ slab T, w j z.1 z.2 = conj (φ z) * covD A (ex j) φ z := by
    rintro j ⟨s, x⟩ ⟨hs, -⟩
    change conj (φ (s, x)) * iterCovD (sliceA A s) e [j] (fun y => φ (s, y)) x =
      conj (φ (s, x)) * covD A (ex j) φ (s, x)
    rw [← iterCovD_slice (U := φ) hA hφ hs [j] x]
    rfl
  have hDc : ∀ j, ContDiffOn ℝ 1 (covD A (ex j) φ) (slab T) := fun j =>
    (contDiffOn_covD hopen hA hφ (ex j)).of_le (WithTop.coe_le_coe.2 le_top)
  have hcur : ∀ j, ContDiffOn ℝ 1 (current A φ (ex j)) (slab T) := by
    intro j
    have h1 : ContDiffOn ℝ 1 (fun z => conj (φ z) * covD A (ex j) φ z) (slab T) :=
      (Complex.conjCLE.contDiff.comp_contDiffOn
        (hφ.of_le (WithTop.coe_le_coe.2 le_top))).mul (hDc j)
    exact Complex.imCLM.contDiff.comp_contDiffOn h1
  have hgc : ∀ j, ContDiffOn ℝ 1 (g j) (slab T) := fun j =>
    contDiffOn_const.mul ((hqc.of_le (WithTop.coe_le_coe.2 le_top)).mul (hcur j))
  have heq : ∀ z ∈ slab T, fderiv ℝ ρ z es = (∑ j, fderiv ℝ (g j) z (ex j)) + σ z := by
    intro z hz'
    have hφd : DifferentiableAt ℝ φ z := (hφ.contDiffAt (hz z hz')).differentiableAt (by simp)
    have hqd : DifferentiableAt ℝ q z := (hqc.contDiffAt (hz z hz')).differentiableAt (by simp)
    have hcd : ∀ j, DifferentiableAt ℝ (current A φ (ex j)) z := fun j =>
      ((hcur j).contDiffAt (hz z hz')).differentiableAt one_ne_zero
    have hhalf := differentiableAt_half_one_sub_normSq hφd
    have hq2 : q = fun y => 2 * ((1 - ‖φ y‖ ^ 2) / 2) := by
      funext y
      rw [hq]
      ring
    have hdq : ∀ v, fderiv ℝ q z v = 2 * fderiv ℝ (fun y => (1 - ‖φ y‖ ^ 2) / 2) z v := by
      intro v
      rw [hq2, fderiv_const_mul hhalf, smul_apply, smul_eq_mul]
    have hdqx : ∀ j, fderiv ℝ q z (ex j) = -2 * (conj (φ z) * covD A (ex j) φ z).re := by
      intro j
      rw [hdq, fderiv_half_one_sub_normSq A hφd]
      ring
    have hdqt : fderiv ℝ q z es = 2 * ∑ j, fderiv ℝ (current A φ (ex j)) z (ex j) := by
      rw [hdq]
      exact congrArg (2 * ·) (transport_charge hopen (hA.of_le (WithTop.coe_le_coe.2 le_top))
        (hφ.of_le (WithTop.coe_le_coe.2 le_top))
        (fun y hy => (h.eq y hy).schrodinger) z hz')
    have h1 : fderiv ℝ ρ z es = 2 * q z * fderiv ℝ q z es := by
      have h2 : ρ = fun y => q y * q y := by
        funext y
        rw [hρ]
        ring
      rw [h2, fderiv_fun_mul hqd hqd, add_apply, smul_apply, smul_eq_mul]
      ring
    have h3 : ∀ j, fderiv ℝ (g j) z (ex j) =
        4 * (q z * fderiv ℝ (current A φ (ex j)) z (ex j) +
          current A φ (ex j) z * fderiv ℝ q z (ex j)) := by
      intro j
      have h4 : fderiv ℝ (g j) z = (4 : ℝ) • (q z • fderiv ℝ (current A φ (ex j)) z +
          current A φ (ex j) z • fderiv ℝ q z) := by
        rw [hg]
        simp only
        rw [fderiv_const_mul (hqd.fun_mul (hcd j)), fderiv_fun_mul hqd (hcd j)]
      rw [h4]
      simp only [smul_apply, add_apply, smul_eq_mul]
    have h5 : σ z = 8 * ∑ j, (conj (φ z) * covD A (ex j) φ z).re *
        current A φ (ex j) z := by
      rw [hσ]
      simp only [hwz _ z hz', current]
    rw [h1, hdqt, h5, Finset.sum_congr rfl fun j _ => h3 j]
    simp only [hdqx, Fin.sum_univ_two]
    ring
  -- bounds
  have hslG : ∀ s ∈ Ioo 0 T, MemLp (fun x => 1 - ‖sl φ s x‖ ^ 2) 2 volume := fun s hs =>
    h.memLp_charge (Ioo_subset_Icc_self hs)
  obtain ⟨MQ, hMQ⟩ := h.exists_slice_bounds 1
  have hlip : ∀ K : List (Fin 2),
      TimeLip T fun s x => iterCovD (sliceA A s) e K (sl φ s) x := by
    intro K
    obtain ⟨B, hB0, hB⟩ := h.exists_norm_iterCovD_le K
    obtain ⟨M, hM, hb⟩ := h.exists_lipschitz_iterCovD hT K
    exact ⟨⟨fun s hs => (h.contDiff_iterCovD_sl (Ioo_subset_Icc_self hs) K).continuous,
      B, hB0, fun s hs x => hB s (Ioo_subset_Icc_self hs) x⟩, M, hM, fun a ha b hb' =>
      hb a (Ioo_subset_Icc_self ha) b (Ioo_subset_Icc_self hb')⟩
  have hwlip : ∀ j, TimeLip T (w j) := fun j => (hlip []).conj.mul (hlip [j])
  have hwL2 : ∀ j, TimeL2Bdd T (w j) := fun j =>
    TimeL2Bdd.mul_left (hlip []).toTimeBdd.conj (hlip [j]).toTimeBdd
      ⟨MQ, ENNReal.coe_ne_top, fun s hs =>
        (hMQ s (Ioo_subset_Icc_self hs)).2.2 [j] (by simp) (by simp)⟩
  choose N hN hNb using hwL2
  have hwm : ∀ j, ∀ s ∈ Ioo 0 T, AEStronglyMeasurable (w j s) volume := fun j s hs =>
    ((hwlip j).cont s hs).aestronglyMeasurable
  have hwLp : ∀ j, ∀ s ∈ Ioo 0 T, MemLp (w j s) 2 volume := fun j s hs =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ((hNb j s hs).trans_lt (hN j).lt_top)
  have hρi : ∀ s ∈ Ioo 0 T, Integrable (fun x : Plane => ρ (s, x)) := fun s hs =>
    (memLp_two_iff_integrable_sq (hslG s hs).aestronglyMeasurable).1 (hslG s hs)
  have hσi : ∀ s ∈ Ioo 0 T, Integrable (fun x : Plane => σ (s, x)) := by
    intro s hs
    refine (integrable_finsetSum _ fun j _ => ?_).const_mul 8
    have h1 : Integrable fun x => ‖w j s x‖ ^ 2 :=
      (memLp_two_iff_integrable_sq_norm (hwm j s hs)).1 (hwLp j s hs)
    refine h1.mono' ((Complex.continuous_re.comp_aestronglyMeasurable (hwm j s hs)).mul
      (Complex.continuous_im.comp_aestronglyMeasurable (hwm j s hs)))
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, sq]
    exact mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _) (norm_nonneg _)
      (norm_nonneg _)
  have hgL : ∀ s ∈ Ioo 0 T, ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ᶠ r in 𝓝 s, ∀ j,
      eLpNorm (fun x : Plane => g j (r, x)) 1 volume ≤ M := by
    intro s hs
    refine ⟨4 * ((MQ : ℝ≥0∞) * (N 0 + N 1)), ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2 ⟨hN 0, hN 1⟩)), ?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr j
    have hcg : Continuous fun x : Plane => g j (r, x) :=
      (hgc j).continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        fun x => ⟨hr, mem_univ x⟩
    have hQm := (hslG r hr).aestronglyMeasurable
    have h1 := eLpNorm_one_le_of_norm_le_mul (u := fun x : Plane => g j (r, x))
      (f := (4 : ℝ) • fun x => 1 - ‖sl φ r x‖ ^ 2) (g := w j r) hcg.aestronglyMeasurable
      (hQm.const_smul _) (hwm j r hr) fun x => by
        have hx : current A φ (ex j) (r, x) = (w j r x).im := by
          rw [current, ← hwz j (r, x) ⟨hr, mem_univ x⟩]
        rw [hg]
        simp only [hx]
        rw [Pi.smul_apply, norm_smul, norm_mul, norm_mul, mul_assoc]
        gcongr
        · exact le_rfl
        · exact Complex.abs_im_le_norm _
    rw [eLpNorm_const_smul, show ‖(4 : ℝ)‖ₑ = 4 by
      rw [← ofReal_norm, Real.norm_ofNat, ENNReal.ofReal_ofNat], mul_assoc] at h1
    refine h1.trans (mul_le_mul_right (mul_le_mul' (hMQ r (Ioo_subset_Icc_self hr)).1
      ((hNb j r hr).trans ?_)) _)
    fin_cases j
    exacts [le_self_add, le_add_self]
  have hσc : ∀ s ∈ Ioo 0 T,
      Tendsto (fun r => eLpNorm (fun x : Plane => σ (r, x) - σ (s, x)) 1 volume) (𝓝 s) (𝓝 0) := by
    intro s hs
    choose L hL hLb using fun j => (hwlip j).lip
    have hlim : Tendsto (fun r : ℝ => 8 * ∑ j, ENNReal.ofReal |r - s| * L j * (N j + N j))
        (𝓝 s) (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ => ENNReal.ofReal |r - s|) (𝓝 s) (𝓝 0) := by
        have h2 := ENNReal.tendsto_ofReal ((tendsto_id (x := 𝓝 s)).sub_const s).abs
        simpa using h2
      have h3 : ∀ j ∈ Finset.univ, Tendsto
          (fun r : ℝ => ENNReal.ofReal |r - s| * L j * (N j + N j)) (𝓝 s) (𝓝 0) := by
        intro j _
        have h4 := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.mul_const h1 (Or.inr (hL j)))
          (b := N j + N j) (Or.inr (ENNReal.add_ne_top.2 ⟨hN j, hN j⟩))
        simpa using h4
      have h5 := ENNReal.Tendsto.const_mul (tendsto_finsetSum _ h3) (a := 8)
        (Or.inr ENNReal.ofNat_ne_top)
      simpa using h5
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
    set d : Fin 2 → Plane → ℝ := fun j x =>
      (w j r x).re * (w j r x).im - (w j s x).re * (w j s x).im with hd
    have hdm : ∀ j, AEStronglyMeasurable (d j) volume := fun j =>
      ((Complex.continuous_re.comp_aestronglyMeasurable (hwm j r hr)).mul
        (Complex.continuous_im.comp_aestronglyMeasurable (hwm j r hr))).sub
      ((Complex.continuous_re.comp_aestronglyMeasurable (hwm j s hs)).mul
        (Complex.continuous_im.comp_aestronglyMeasurable (hwm j s hs)))
    have hsplit : (fun x : Plane => σ (r, x) - σ (s, x)) = (8 : ℝ) • ∑ j, d j := by
      funext x
      simp only [hσ, hd, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.sum_sub_distrib]
      ring
    rw [hsplit, eLpNorm_const_smul, show ‖(8 : ℝ)‖ₑ = 8 by
      rw [← ofReal_norm, Real.norm_ofNat, ENNReal.ofReal_ofNat]]
    refine mul_le_mul_right ((eLpNorm_sum_le le_rfl).trans
      (Finset.sum_le_sum fun j _ => ?_)) _
    have hsub := (hwm j r hr).sub (hwm j s hs)
    have h1 := eLpNorm_one_le_of_norm_le_mul (u := d j) (f := w j r - w j s)
      (g := (fun x => ‖w j r x‖) + fun x => ‖w j s x‖) (hdm j) hsub
      ((hwm j r hr).norm.add (hwm j s hs).norm) fun x => by
        rw [Pi.add_apply, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact norm_re_mul_im_sub_le _ _
    refine h1.trans (mul_le_mul' (hLb j r hr s hs) ?_)
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
    · rw [eLpNorm_norm _ (hwm j r hr)]
      exact hNb j r hr
    · rw [eLpNorm_norm _ (hwm j s hs)]
      exact hNb j s hs
  -- conclusion
  have hder : HasDerivAt (fun s => chargeSq (sl φ s)) (∫ x : Plane, σ (t₀, x)) t₀ :=
    hasDerivAt_integral_slice_of_flux hρc hgc heq hρi hgL hσi hσc t₀ ht₀
  refine ⟨hder.differentiableAt, ?_⟩
  rw [hder.deriv, ← Real.norm_eq_abs]
  -- the sup norm of `φ`
  have htc : t₀ ∈ Icc 0 T := Ioo_subset_Icc_self ht₀
  have hcφ := (h.contDiff_sl htc).continuous
  obtain ⟨B, hB0, hB⟩ := h.exists_norm_iterCovD_le []
  set P : ℝ≥0∞ := eLpNorm (sl φ t₀) ⊤ volume with hPdef
  have hP : P ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B)) ?_
    rw [hPdef, eLpNorm_exponent_top hcφ.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (hB t₀ htc))
  have hsup : ∀ x, ‖sl φ t₀ x‖ ≤ P.toReal := by
    have hae : ∀ᵐ x : Plane, ‖sl φ t₀ x‖ ≤ P.toReal := by
      rw [hPdef, eLpNorm_exponent_top hcφ.aestronglyMeasurable]
      filter_upwards [eNorm_ae_le_eLpNormEssSup (sl φ t₀) volume] with x hx
      have h1 : eLpNormEssSup (sl φ t₀) volume ≠ ⊤ := by
        rwa [← eLpNorm_exponent_top hcφ.aestronglyMeasurable]
      have := ENNReal.toReal_mono h1 hx
      rwa [toReal_eNorm] at this
    have hcl : IsClosed {x : Plane | ‖sl φ t₀ x‖ ≤ P.toReal} :=
      isClosed_le hcφ.norm continuous_const
    intro x
    have := hcl.closure_eq ▸ (Measure.dense_of_ae hae) x
    exact this
  set D : Fin 2 → Plane → ℂ := fun j => iterCovD (sliceA A t₀) e [j] (sl φ t₀) with hD
  have hDi : ∀ j, Integrable fun x => ‖D j x‖ ^ 2 := fun j => by
    have hm := h.memLp_iterCovD_sl htc (J := [j]) (List.cons_ne_nil _ _)
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
  have hcov : covSq 1 (sliceA A t₀) (sl φ t₀) = ∑ j, ∫ x, ‖D j x‖ ^ 2 := by
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ fun J => ?_
    simp [hD]
  have hpt : ∀ x : Plane, ‖σ (t₀, x)‖ ≤ 4 * P.toReal ^ 2 * ∑ j, ‖D j x‖ ^ 2 := by
    intro x
    have h1 : ∀ j, ‖(w j t₀ x).re * (w j t₀ x).im‖ ≤ P.toReal ^ 2 * ‖D j x‖ ^ 2 / 2 := by
      intro j
      have h2 : ‖w j t₀ x‖ ≤ P.toReal * ‖D j x‖ := by
        simp only [hw, hD]
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul_of_nonneg_right (hsup x) (norm_nonneg _)
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      rw [mul_pow, Complex.sq_norm, Complex.normSq_apply] at h3
      rw [Real.norm_eq_abs, abs_le]
      constructor <;>
        nlinarith only [h3, sq_nonneg ((w j t₀ x).re - (w j t₀ x).im),
          sq_nonneg ((w j t₀ x).re + (w j t₀ x).im)]
    rw [hσ]
    simp only
    rw [norm_mul, Real.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ => h1 j)) (by norm_num)).trans_eq ?_
    simp only [Fin.sum_univ_two]
    ring
  rw [hcov]
  refine (norm_integral_le_of_norm_le ((integrable_finsetSum _ fun j _ => hDi j).const_mul _)
    (Eventually.of_forall hpt)).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum _ fun j _ => hDi j]

end Magnetic
