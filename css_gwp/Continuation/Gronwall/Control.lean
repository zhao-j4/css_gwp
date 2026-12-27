module

public import css_gwp.Continuation.Comparable
import css_gwp.Continuation.HigherEnergy
import css_gwp.Continuation.L2Lipschitz
import css_gwp.Continuation.Gronwall.Continuity
import css_gwp.Conservation.Conservation
import css_gwp.Conservation.Conservation.Bounds
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Time regularity of the energy and of the control parameter

For a smooth solution, the Gauss tension field of the slices does not depend on `t`, the energy
`t ↦ 𝓔^N(t)` is continuous on `[0, T]`, and the control parameter `t ↦ 𝓒(t)` is bounded and
continuous on `(0, T)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {lam T : ℝ} {A : HConn} {φ : HPlane → ℂ} {X : ℝ → FEConfig}

/-- The Gauss tension field of the time slices of a smooth solution does not depend on `t`. -/
theorem IsSmoothSolution.slG_eq_slG (h : IsSmoothSolution lam T A φ X) {s t : ℝ}
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) : slG A φ s = slG A φ t := by
  have h1A : ContDiffOn ℝ 1 A (Icc 0 T ×ˢ univ) := h.smooth_A.of_le (WithTop.coe_le_coe.2 le_top)
  have hae : ∀ r ∈ Icc 0 T, (X r).G =ᵐ[volume] slG A φ r := by
    intro r hr
    filter_upwards [FEConfig.ae_eq_F_slice h1A hr (h.slice_a r hr)] with x hx
    rw [FEConfig.G, slG, gaussTension, gaussTension, hx, h.slice_φ r hr]
    rfl
  have he : slG A φ s =ᵐ[volume] slG A φ t :=
    (hae s hs).symm.trans ((h.gauss_eq s hs).trans ((h.gauss_eq t ht).symm.trans (hae t ht)))
  exact (Continuous.ae_eq_iff_eq volume (h.contDiff_slG hs).continuous
    (h.contDiff_slG ht).continuous).1 he

/-- `t ↦ ‖1 - |φ(t)|²‖²_{L²}` is continuous on `[0, T]`. -/
theorem IsSmoothSolution.continuousOn_chargeSq (h : IsSmoothSolution lam T A φ X) (hT : 0 < T) :
    ContinuousOn (fun s => chargeSq (sl φ s)) (Icc 0 T) := by
  obtain ⟨B, hB0, hB⟩ := h.exists_norm_iterCovD_le []
  obtain ⟨M, hM, hlip⟩ := h.exists_lipschitz_iterCovD hT []
  set v : ℝ → Plane → ℂ := fun s x => ((1 - ‖sl φ s x‖ ^ 2 : ℝ) : ℂ) with hv
  have hm : ∀ t ∈ Icc 0 T, MemLp (v t) 2 volume := fun t ht => (h.memLp_charge ht).ofReal
  have hb : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      eLpNorm (fun x => v s x - v t x) 2 volume ≤
        ENNReal.ofReal |s - t| * (ENNReal.ofReal (2 * B) * M) := by
    intro s hs t ht
    have h1 : eLpNorm (fun x => v s x - v t x) 2 volume ≤
        ENNReal.ofReal (2 * B) * eLpNorm (fun x => sl φ s x - sl φ t x) 2 volume := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((hm s hs).sub (hm t ht)).aestronglyMeasurable (Eventually.of_forall fun x => ?_) 2
      have a1 : ‖sl φ s x‖ ≤ B := hB s hs x
      have a2 : ‖sl φ t x‖ ≤ B := hB t ht x
      have a3 := abs_norm_sub_norm_le (sl φ s x) (sl φ t x)
      rw [hv]
      change ‖((1 - ‖sl φ s x‖ ^ 2 : ℝ) : ℂ) - ((1 - ‖sl φ t x‖ ^ 2 : ℝ) : ℂ)‖ ≤ _
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show 1 - ‖sl φ s x‖ ^ 2 - (1 - ‖sl φ t x‖ ^ 2) =
          -((‖sl φ s x‖ - ‖sl φ t x‖) * (‖sl φ s x‖ + ‖sl φ t x‖)) by ring,
        abs_neg, abs_mul, mul_comm (2 * B),
        abs_of_nonneg (add_nonneg (norm_nonneg (sl φ s x)) (norm_nonneg (sl φ t x)))]
      exact mul_le_mul a3 (by linarith)
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    refine (h1.trans (mul_le_mul_right (hlip s hs t ht) _)).trans_eq ?_
    ring
  refine (continuousOn_integral_normSq hm (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM) hb).congr
    fun s _ => ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [hv, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- `t ↦ ∫ |𝐃_J φ(t)|²` is continuous on `[0, T]`, for `J ≠ []`. -/
theorem IsSmoothSolution.continuousOn_integral_iterCovD (h : IsSmoothSolution lam T A φ X)
    (hT : 0 < T) {J : List (Fin 2)} (hJ : J ≠ []) :
    ContinuousOn (fun s => ∫ x, ‖iterCovD (sliceA A s) e J (sl φ s) x‖ ^ 2) (Icc 0 T) := by
  obtain ⟨M, hM, hlip⟩ := h.exists_lipschitz_iterCovD hT J
  exact continuousOn_integral_normSq (fun t ht => h.memLp_iterCovD_sl ht hJ) hM hlip

/-- The covariant energy `t ↦ 𝓔^N(t)` of a smooth solution is continuous on `[0, T]`. -/
theorem IsSmoothSolution.continuousOn_energyAt (h : IsSmoothSolution lam T A φ X) (hT : 0 < T)
    (N : ℕ) : ContinuousOn (energyAt N A φ) (Icc 0 T) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  have hc : ContinuousOn (fun s => chargeSq (sl φ s) +
      (∑ n ∈ Finset.range (N + 1), gradSq n (slG A φ 0)) +
      ∑ n ∈ Finset.Icc 1 N, covSq n (sliceA A s) (sl φ s)) (Icc 0 T) := by
    refine ((h.continuousOn_chargeSq hT).add continuousOn_const).add
      (continuousOn_finsetSum _ fun n hn => continuousOn_finsetSum _ fun J _ => ?_)
    refine h.continuousOn_integral_iterCovD hT ?_
    rw [← List.length_pos_iff_ne_nil, List.length_ofFn]
    exact (Finset.mem_Icc.1 hn).1
  refine hc.congr fun s hs => ?_
  change _ = _ + (∑ n ∈ Finset.range (N + 1), gradSq n (slG A φ 0)) + _
  rw [h.slG_eq_slG h0 hs]
  rfl

/-- `|φ(t, x)|²` is Lipschitz in `t ∈ (0, T)`, uniformly in `x`. -/
theorem IsSmoothSolution.exists_normSq_lipschitz (h : IsSmoothSolution lam T A φ X) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Ioo 0 T, ∀ t ∈ Ioo 0 T, ∀ x,
      ‖φ (s, x)‖ ^ 2 ≤ ‖φ (t, x)‖ ^ 2 + M * |s - t| := by
  obtain ⟨B, hB0, hB⟩ := h.exists_norm_iterCovD_le []
  obtain ⟨B₀, hB₀0, hB₀⟩ := h.exists_norm_iterCovD_le [0, 0]
  obtain ⟨B₁, hB₁0, hB₁⟩ := h.exists_norm_iterCovD_le [1, 1]
  refine ⟨2 * B * (B₀ + B₁), by positivity, fun s hs t ht x => ?_⟩
  have hopen : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hK : slab T ⊆ Icc 0 T ×ˢ univ := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hA := h.smooth_A.mono hK
  have hφ := h.smooth_φ.mono hK
  have hd : ∀ r ∈ Ioo 0 T, HasDerivAt (fun r => ‖φ (r, x)‖ ^ 2)
      (2 * (conj (φ (r, x)) * covD A es φ (r, x)).re) r := by
    intro r hr
    have hz : slab T ∈ 𝓝 ((r, x) : HPlane) := hopen.mem_nhds ⟨hr, mem_univ x⟩
    have h2 : HasDerivAt (fun r : ℝ => ((r, x) : HPlane)) es r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r x)
    have h3 := (((hφ.contDiffAt hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      r h2).norm_sq
    refine h3.congr_deriv ?_
    rw [Complex.inner, covD_apply, Function.comp_apply]
    congr 1
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hbound : ∀ r ∈ Ioo 0 T,
      ‖2 * (conj (φ (r, x)) * covD A es φ (r, x)).re‖ ≤ 2 * B * (B₀ + B₁) := by
    intro r hr
    have hr' := Ioo_subset_Icc_self hr
    have hD : ∀ j : Fin 2, covD A (ex j) (covD A (ex j) φ) (r, x) =
        iterCovD (sliceA A r) e [j, j] (sl φ r) x := fun j =>
      iterCovD_slice hA hφ hr [j, j] x
    have heq := (h.eq (r, x) ⟨hr, mem_univ x⟩).schrodinger
    have hsum : covLap A ex φ (r, x) = iterCovD (sliceA A r) e [0, 0] (sl φ r) x +
        iterCovD (sliceA A r) e [1, 1] (sl φ r) x := by
      rw [← hD, ← hD, covLap, Fin.sum_univ_two]
    set W : ℂ := covLap A ex φ (r, x) with hW
    set V : ℝ := lam / 2 * (1 - ‖φ (r, x)‖ ^ 2) with hV
    have hDt : covD A es φ (r, x) = Complex.I * (W + (V : ℂ) * φ (r, x)) := by
      linear_combination (-Complex.I) * heq +
        (covD A es φ (r, x)) * Complex.I_mul_I
    have hre : (conj (φ (r, x)) * covD A es φ (r, x)).re = -(conj (φ (r, x)) * W).im := by
      rw [hDt]
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re,
        Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hφB : ‖φ (r, x)‖ ≤ B := hB r hr' x
    have hWB : ‖W‖ ≤ B₀ + B₁ := by
      rw [hsum]
      exact (norm_add_le _ _).trans (add_le_add (hB₀ r hr' x) (hB₁ r hr' x))
    rw [hre, Real.norm_eq_abs, abs_mul, abs_neg, abs_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans ?_) zero_le_two
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul hφB hWB (norm_nonneg _) hB0
  have hmv := (convex_Ioo (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => (hd r hr).hasDerivWithinAt) hbound ht hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  have := (le_abs_self _).trans hmv
  linarith

/-- `t ↦ ‖φ(t)‖²_{L^∞}` is continuous on `(0, T)`. -/
theorem IsSmoothSolution.continuousOn_sup_normSq (h : IsSmoothSolution lam T A φ X) :
    ContinuousOn (fun s => (eLpNorm (sl φ s) ⊤ volume).toReal ^ 2) (Ioo 0 T) := by
  obtain ⟨M, hM0, hM⟩ := h.exists_normSq_lipschitz
  obtain ⟨B, _, hB⟩ := h.exists_norm_iterCovD_le []
  set a : ℝ → ℝ := fun s => (eLpNorm (sl φ s) ⊤ volume).toReal with ha
  have hm : ∀ s ∈ Ioo 0 T, AEStronglyMeasurable (sl φ s) volume := fun s hs =>
    (h.contDiff_sl (Ioo_subset_Icc_self hs)).continuous.aestronglyMeasurable
  have htop : ∀ s ∈ Ioo 0 T, eLpNorm (sl φ s) ⊤ volume ≠ ⊤ := fun s hs =>
    (memLp_top_of_bound (hm s hs) B
      (Eventually.of_forall fun x => hB s (Ioo_subset_Icc_self hs) x)).eLpNorm_lt_top.ne
  have key : ∀ s ∈ Ioo 0 T, ∀ t ∈ Ioo 0 T, a s ^ 2 ≤ a t ^ 2 + M * |s - t| := by
    intro s hs t ht
    have hR : 0 ≤ a t ^ 2 + M * |s - t| := add_nonneg (sq_nonneg _) (by positivity)
    have hae : ∀ᵐ x : Plane, ‖sl φ s x‖ ≤ Real.sqrt (a t ^ 2 + M * |s - t|) := by
      have h1 := ae_le_eLpNormEssSup (f := sl φ t) (μ := volume)
      rw [← eLpNorm_exponent_top (hm t ht)] at h1
      filter_upwards [h1] with x hx
      have h2 : ‖sl φ t x‖ ≤ a t := by
        rw [ha, ← toReal_eNorm]
        exact ENNReal.toReal_mono (htop t ht) hx
      refine Real.le_sqrt_of_sq_le ((hM s hs t ht x).trans (add_le_add_left ?_ _))
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h3 : eLpNorm (sl φ s) ⊤ volume ≤
        ENNReal.ofReal (Real.sqrt (a t ^ 2 + M * |s - t|)) := by
      rw [eLpNorm_exponent_top (hm s hs)]
      exact eLpNormEssSup_le_of_ae_bound hae
    have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
    rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h4
    exact (pow_le_pow_left₀ ENNReal.toReal_nonneg h4 2).trans_eq (Real.sq_sqrt hR)
  refine (LipschitzOnWith.of_dist_le_mul (K := M.toNNReal) fun s hs t ht => ?_).continuousOn
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hM0]
  refine abs_sub_le_iff.2 ⟨by linarith [key s hs t ht], ?_⟩
  have := key t ht s hs
  rw [abs_sub_comm] at this
  linarith

/-- The control parameter `t ↦ 𝓒(t)` is continuous on `(0, T)`. -/
theorem IsSmoothSolution.continuousOn_controlAt (h : IsSmoothSolution lam T A φ X) :
    ContinuousOn (fun s => (controlAt A φ s).toReal) (Ioo 0 T) := by
  intro t ht
  have hT : 0 < T := ht.1.trans ht.2
  have htI := Ioo_subset_Icc_self ht
  have hsub : Ioo (0 : ℝ) T ⊆ Icc 0 T := Ioo_subset_Icc_self
  have hne : ∀ j : Fin 2, [j] ≠ [] := fun j => List.cons_ne_nil _ _
  have hc : ContinuousOn (fun s => 1 + (eLpNorm (slG A φ t) ⊤ volume).toReal +
      (∑ j : Fin 2, ∫ x, ‖iterCovD (sliceA A s) e [j] (sl φ s) x‖ ^ 2) +
      (eLpNorm (sl φ s) ⊤ volume).toReal ^ 2) (Ioo 0 T) :=
    ((continuousOn_const.add (continuousOn_finsetSum _ fun j _ =>
      (h.continuousOn_integral_iterCovD hT (hne j)).mono hsub)).add h.continuousOn_sup_normSq)
  refine (hc.congr fun s hs => ?_) t ht
  have hsI := hsub hs
  have hfin : 1 + eLpNorm (slG A φ s) ⊤ volume +
      ∑ j, eLpNorm (covD (sliceA A s) (e j) (sl φ s)) 2 volume ^ 2 +
      eLpNorm (sl φ s) ⊤ volume ^ 2 ≠ ⊤ := (h.controlAt_lt_top hsI).ne
  obtain ⟨h12, h4⟩ := ENNReal.add_ne_top.1 hfin
  obtain ⟨h1, h3⟩ := ENNReal.add_ne_top.1 h12
  obtain ⟨h0, h2⟩ := ENNReal.add_ne_top.1 h1
  have hD : ∀ j : Fin 2, (eLpNorm (covD (sliceA A s) (e j) (sl φ s)) 2 volume ^ 2).toReal =
      ∫ x, ‖iterCovD (sliceA A s) e [j] (sl φ s) x‖ ^ 2 := by
    intro j
    have hm := h.memLp_iterCovD_sl hsI (hne j)
    change (eLpNorm (iterCovD (sliceA A s) e [j] (sl φ s)) 2 volume ^ 2).toReal = _
    rw [eLpNorm_two_sq_eq_ofReal_integral hm,
      ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  change (1 + eLpNorm (slG A φ s) ⊤ volume +
    ∑ j, eLpNorm (covD (sliceA A s) (e j) (sl φ s)) 2 volume ^ 2 +
    eLpNorm (sl φ s) ⊤ volume ^ 2).toReal = _
  rw [ENNReal.toReal_add h12 h4, ENNReal.toReal_add h1 h3, ENNReal.toReal_add h0 h2,
    ENNReal.toReal_sum fun j _ => ENNReal.sum_ne_top.1 h3 j (Finset.mem_univ j),
    ENNReal.toReal_one, ENNReal.toReal_pow, h.slG_eq_slG hsI htI]
  simp only [hD]

/-- The control parameter is bounded on `[0, T]`. -/
theorem IsSmoothSolution.exists_controlAt_le (h : IsSmoothSolution lam T A φ X) (hT : 0 ≤ T) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ t ∈ Icc 0 T, controlAt A φ t ≤ K := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT
  obtain ⟨B, _, hB⟩ := h.exists_norm_iterCovD_le []
  obtain ⟨M, hM⟩ := h.exists_slice_bounds 1
  have hG : eLpNorm (slG A φ 0) ⊤ volume ≠ ⊤ :=
    ne_top_of_le_ne_top (h.controlAt_lt_top h0).ne
      (le_add_self.trans (le_self_add.trans le_self_add))
  refine ⟨1 + eLpNorm (slG A φ 0) ⊤ volume + ∑ _j : Fin 2, (M : ℝ≥0∞) ^ 2 +
    ENNReal.ofReal B ^ 2, ?_, fun t ht => ?_⟩
  · exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
      ⟨ENNReal.one_ne_top, hG⟩, ENNReal.sum_ne_top.2 fun _ _ =>
        ENNReal.pow_ne_top ENNReal.coe_ne_top⟩, ENNReal.pow_ne_top ENNReal.ofReal_ne_top⟩
  change 1 + eLpNorm (slG A φ t) ⊤ volume +
    ∑ j, eLpNorm (covD (sliceA A t) (e j) (sl φ t)) 2 volume ^ 2 +
    eLpNorm (sl φ t) ⊤ volume ^ 2 ≤ _
  rw [h.slG_eq_slG ht h0]
  refine add_le_add (add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)) ?_
  · exact pow_le_pow_left' ((hM t ht).2.2 [j] (List.cons_ne_nil _ _) (by simp)) 2
  refine pow_le_pow_left' ?_ 2
  rw [eLpNorm_exponent_top (h.contDiff_sl ht).continuous.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x => hB t ht x)

end Magnetic
