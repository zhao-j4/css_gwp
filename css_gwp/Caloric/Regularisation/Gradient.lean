module

public import css_gwp.Caloric.Regularisation.Tools
import css_gwp.Caloric.Regularisation.Fields
import css_gwp.Caloric.Evolution
import css_gwp.Caloric.SmoothExt
import css_gwp.Caloric.Energy
import css_gwp.Caloric.GradientSmoothing
import css_gwp.Caloric.Orthogonality
import css_gwp.Caloric.GaussTension.Basic
import css_gwp.Caloric.TraceMap.Basic
import css_gwp.Caloric.TraceMap.Tools
import css_gwp.Caloric.TraceMap.Square
import css_gwp.Caloric.TraceMap.PairingMeasurable
import css_gwp.Magnetic.MagneticFieldSmoothing
import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Caloric.HigherEnergy.Slices

/-!
# Continuity of the covariant heat flow: the covariant gradient

`s ↦ 𝐃_j φ(s)` is uniformly continuous in `L²` on `(0, S]` and tends to the data. The top order
term of `∂_s 𝐃_j φ` is treated by almost orthogonality.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- A finite `L²_{ds/s}(0, S)` norm is small on short intervals. -/
theorem exists_scaleNorm_Ioo_le {S : ℝ} {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioo 0 S))) (hfin : scaleNorm (Ioo 0 S) 2 f ≠ ⊤)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ δ > (0 : ℝ), ∀ s₁ s₂, 0 ≤ s₁ → s₂ ≤ S → s₂ - s₁ < δ →
      scaleNorm (Ioo s₁ s₂) 2 f ≤ ε := by
  have hsq : ∫⁻ r in Ioo 0 S, f r ^ 2 * ENNReal.ofReal r⁻¹ ≠ ⊤ := by
    have h1 := scaleNorm_two_eq (I := Ioo 0 S) hf
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at h1
    exact hfin h1
  have hε2 : 0 < ε ^ 2 := ENNReal.pow_pos hε 2
  obtain ⟨δ, hδ, h⟩ := exists_setLIntegral_Ioo_le hsq hε2
  refine ⟨δ, hδ, fun s₁ s₂ h₁ h₂ hlt => ?_⟩
  rw [scaleNorm_two_eq (hf.mono_set (Ioo_subset_Ioo h₁ h₂))]
  refine (ENNReal.rpow_le_rpow (h s₁ s₂ h₁ h₂ hlt) (by norm_num)).trans_eq ?_
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

section Flow

variable {S T : ℝ} {X : FEConfig} {A : HConn} {φ : HPlane → ℂ}

/-! ### The almost orthogonality argument for `𝐃^ℓ𝐃_ℓ 𝐃_j φ`

`W = 𝐃^ℓ𝐃_ℓ 𝐃_j φ = Σ_l 𝐃_l Y_l`, `Y_l = 𝐃_l 𝐃_j φ`, `U = t W`, `Ṽ_l = t^{1/2} Y_l`. -/

/-- The words of a flow are smooth. -/
private theorem contDiffOn_word (h : IsCaloricFlow T X A φ) (L : List (Fin 2)) :
    ContDiffOn ℝ ∞ (iterCovD A ex L φ) (slab T) :=
  contDiffOn_iterCovD (isOpen_slab T) h.ym.smooth h.smooth ex L

/-- `W` is smooth. -/
private theorem contDiffOn_covLap_covD (h : IsCaloricFlow T X A φ) (j : Fin 2) :
    ContDiffOn ℝ ∞ (covLap A ex (covD A (ex j) φ)) (slab T) :=
  contDiffOn_covLap (isOpen_slab T) h.ym.smooth (contDiffOn_word h [j]) ex

/-- Differentiability at points of the slab. -/
private theorem differentiableAt_of_contDiffOn_slab {G : HPlane → ℂ}
    (hG : ContDiffOn ℝ ∞ G (slab T)) {z : HPlane} (hz : z ∈ slab T) :
    DifferentiableAt ℝ G z :=
  (hG.contDiffAt ((isOpen_slab T).mem_nhds hz)).differentiableAt (by simp)

/-- `parNorm` of order `k` with weight `s^{-1/2}`, with the exponent evaluated. -/
private theorem parNorm_half_eq (A : HConn) (φ : HPlane → ℂ) {k : ℕ} {e r : ℝ}
    (he : -(1 / 2 : ℝ) + (k : ℝ) / 2 = e) :
    parNorm A (-((2 : ℝ≥0∞)⁻¹).toReal) k 2 φ r = ENNReal.ofReal (r ^ e) *
      ∑ J : Fin k → Fin 2,
        eLpNorm (fun x : Plane => iterCovD A ex (List.ofFn J) φ (r, x)) 2 volume := by
  have h2 : -((2 : ℝ≥0∞)⁻¹).toReal = -(1 / 2 : ℝ) := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  simp only [parNorm, h2, he]

/-- `‖W(t)‖₂ ≤ Σ_{|J| = 3} ‖𝐃_J φ(t)‖₂`. -/
private theorem eLpNorm_covLap_covD_le (A : HConn) (φ : HPlane → ℂ) (j : Fin 2) (t : ℝ) :
    eLpNorm (fun x : Plane => covLap A ex (covD A (ex j) φ) (t, x)) 2 volume ≤
      ∑ J : Fin 3 → Fin 2,
        eLpNorm (fun x : Plane => iterCovD A ex (List.ofFn J) φ (t, x)) 2 volume := by
  have he : (fun x : Plane => covLap A ex (covD A (ex j) φ) (t, x)) =
      ∑ l : Fin 2, fun x : Plane => iterCovD A ex [l, l, j] φ (t, x) := by
    funext x
    simp only [covLap, Finset.sum_apply, iterCovD]
  rw [he]
  refine (eLpNorm_sum_le one_le_two).trans ?_
  exact sum_words_three_le j (fun L =>
    eLpNorm (fun x : Plane => iterCovD A ex L φ (t, x)) 2 volume)

/-- `‖𝐃U‖ ≤ Σ_{|J| = 4} ‖𝐃_J φ‖` at one time: the first order norm of `U = t W`. -/
private theorem parNorm_one_timeW_le (h : IsCaloricFlow T X A φ) (j : Fin 2) {t : ℝ}
    (ht : t ∈ Ioo 0 T) :
    parNorm A 0 1 2 (fun z => ((z.1 : ℝ) : ℂ) * covLap A ex (covD A (ex j) φ) z) t ≤
      parNorm A (-((2 : ℝ≥0∞)⁻¹).toReal) 4 2 φ t := by
  have ht0 : 0 < t := ht.1
  set W : HPlane → ℂ := covLap A ex (covD A (ex j) φ) with hWdef
  set U : HPlane → ℂ := fun z => ((z.1 : ℝ) : ℂ) * W z with hU
  set w : List (Fin 2) → ℝ≥0∞ := fun L =>
    eLpNorm (fun x : Plane => iterCovD A ex L φ (t, x)) 2 volume with hw
  have hWs : ContDiffOn ℝ ∞ W (slab T) := contDiffOn_covLap_covD h j
  have hYs : ∀ l : Fin 2, ContDiffOn ℝ ∞ (iterCovD A ex [l, l, j] φ) (slab T) := fun l =>
    contDiffOn_word h _
  have hWsum : W = fun z => ∑ l, iterCovD A ex [l, l, j] φ z := rfl
  have htT : ∀ x : Plane, ((t, x) : HPlane) ∈ slab T := fun x => mem_slab.2 ht
  have hm : ∀ m : Fin 2, eLpNorm (fun x : Plane => covD A (ex m) U (t, x)) 2 volume ≤
      ENNReal.ofReal t * ∑ l : Fin 2, w [m, l, l, j] := by
    intro m
    have hDU : (fun x : Plane => covD A (ex m) U (t, x)) =
        (t : ℂ) • ∑ l : Fin 2, fun x : Plane => iterCovD A ex [m, l, l, j] φ (t, x) := by
      funext x
      have h1 := covD_ofReal_time_mul A (V := W) (g := fun s => s) (z := (t, x))
        differentiableAt_fun_id (differentiableAt_of_contDiffOn_slab hWs (htT x)) m
      have h2 : covD A (ex m) W (t, x) = ∑ l : Fin 2, iterCovD A ex [m, l, l, j] φ (t, x) := by
        have hf : fderiv ℝ W (t, x) = ∑ l, fderiv ℝ (iterCovD A ex [l, l, j] φ) (t, x) := by
          rw [hWsum]
          exact fderiv_fun_sum fun l _ => differentiableAt_of_contDiffOn_slab (hYs l) (htT x)
        change fderiv ℝ W (t, x) (ex m) - Complex.I * (A (t, x) (ex m) : ℂ) * W (t, x) =
          ∑ l : Fin 2, (fderiv ℝ (iterCovD A ex [l, l, j] φ) (t, x) (ex m) -
            Complex.I * (A (t, x) (ex m) : ℂ) * iterCovD A ex [l, l, j] φ (t, x))
        rw [hf, congrFun hWsum (t, x), sum_apply, Finset.mul_sum, Finset.sum_sub_distrib]
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rw [hU]
      rw [h1, h2]
    rw [hDU, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg ht0.le]
    exact mul_le_mul_right (eLpNorm_sum_le one_le_two) _
  have h1 : parNorm A 0 1 2 U t = ENNReal.ofReal (t ^ (1 / 2 : ℝ)) *
      ∑ m : Fin 2, eLpNorm (fun x : Plane => covD A (ex m) U (t, x)) 2 volume := by
    unfold parNorm
    rw [sum_word_cons 0 (fun L => eLpNorm (fun x : Plane => iterCovD A ex L U (t, x)) 2 volume)]
    norm_num [iterCovD]
  have h32 : ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * ENNReal.ofReal t =
      ENNReal.ofReal (t ^ (3 / 2 : ℝ)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _), ← Real.rpow_add_one ht0.ne']
    norm_num
  rw [h1, parNorm_half_eq A φ (k := 4) (e := 3 / 2) (by norm_num), ← h32, mul_assoc]
  refine mul_le_mul_right ((Finset.sum_le_sum fun m _ => hm m).trans ?_) _
  rw [← Finset.mul_sum]
  exact mul_le_mul_right (sum_words_four_le j w) _

/-- `‖Ṽ_l(t)‖₂ ≤` the second order norm at time `t`. -/
private theorem parNorm_zero_sqrtY_le (A : HConn) (φ : HPlane → ℂ) (j l : Fin 2) {t : ℝ}
    (ht0 : 0 < t) :
    parNorm A 0 0 2 (fun z => ((z.1 ^ (1 / 2 : ℝ) : ℝ) : ℂ) * iterCovD A ex [l, j] φ z) t ≤
      parNorm A (-((2 : ℝ≥0∞)⁻¹).toReal) 2 2 φ t := by
  set Vt : HPlane → ℂ := fun z => ((z.1 ^ (1 / 2 : ℝ) : ℝ) : ℂ) * iterCovD A ex [l, j] φ z with hVt
  have h3 : parNorm A 0 0 2 Vt t = eLpNorm (fun x : Plane => Vt (t, x)) 2 volume := by
    simp [parNorm]
  have h4 : eLpNorm (fun x : Plane => Vt (t, x)) 2 volume = ENNReal.ofReal (t ^ (1 / 2 : ℝ)) *
      eLpNorm (fun x : Plane => iterCovD A ex [l, j] φ (t, x)) 2 volume := by
    rw [show (fun x : Plane => Vt (t, x)) = ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
        fun x : Plane => iterCovD A ex [l, j] φ (t, x) from rfl,
      eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
  rw [h3, h4, parNorm_half_eq A φ (k := 2) (e := 1 / 2) (by norm_num)]
  refine mul_le_mul_right ?_ _
  exact HigherEnergyAux.le_sum_word (L := [l, j]) (fun L =>
    eLpNorm (fun x : Plane => iterCovD A ex L φ (t, x)) 2 volume) rfl

/-- Removing the weights: `r⁻¹ t⁻¹ |⟨U(t), r^{1/2} 𝐃_l Ṽ_l(r)⟩| = |⟨W(t), 𝐃_l Y_l(r)⟩|`. -/
private theorem lintegral_weights_eq {W Y : HPlane → ℂ} (hYs : ContDiffOn ℝ ∞ Y (slab T))
    (A : HConn) (l : Fin 2) {σ τ : ℝ} (hσ0 : 0 < σ) (hτT : τ < T) :
    ∫⁻ r in Ioo σ τ, ∫⁻ t in Ioo r τ, ‖∫ x : Plane, conj (W (t, x)) * covD A (ex l) Y (r, x)‖ₑ =
      ∫⁻ r in Ioo σ τ, ENNReal.ofReal r⁻¹ * ∫⁻ s in Ioo r τ, ENNReal.ofReal s⁻¹ *
        ‖∫ x : Plane, conj (((s : ℝ) : ℂ) * W (s, x)) * ((r ^ (1 / 2 : ℝ) : ℝ) *
          covD A (ex l) (fun z => ((z.1 ^ (1 / 2 : ℝ) : ℝ) : ℂ) * Y z) (r, x))‖ₑ := by
  set U : HPlane → ℂ := fun z => ((z.1 : ℝ) : ℂ) * W z with hU
  set Vt : HPlane → ℂ := fun z => ((z.1 ^ (1 / 2 : ℝ) : ℝ) : ℂ) * Y z with hVt
  change _ = ∫⁻ r in Ioo σ τ, ENNReal.ofReal r⁻¹ * ∫⁻ s in Ioo r τ, ENNReal.ofReal s⁻¹ *
    ‖∫ x : Plane, conj (U (s, x)) * ((r ^ (1 / 2 : ℝ) : ℝ) * covD A (ex l) Vt (r, x))‖ₑ
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hr0 : 0 < r := hσ0.trans hr.1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have ht0 : 0 < t := hr0.trans ht.1
  have he : ∫ x : Plane, conj (U (t, x)) *
        (((r ^ (1 / 2 : ℝ) : ℝ) : ℂ) * covD A (ex l) Vt (r, x)) =
      ((t * r : ℝ) : ℂ) * ∫ x : Plane, conj (W (t, x)) * covD A (ex l) Y (r, x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h2 := covD_ofReal_time_mul A (V := Y) (g := fun s => s ^ (1 / 2 : ℝ)) (z := (r, x))
      (Real.differentiableAt_rpow_const_of_ne _ hr0.ne')
      (differentiableAt_of_contDiffOn_slab hYs
        (mem_slab.2 ⟨hr0, hr.2.trans hτT⟩)) l
    have h3 : (r ^ (1 / 2 : ℝ)) * (r ^ (1 / 2 : ℝ)) = r := by
      rw [← Real.rpow_add hr0]
      norm_num
    have h4 : ((r ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((r ^ (1 / 2 : ℝ) : ℝ) : ℂ) = (r : ℂ) := by
      rw [← Complex.ofReal_mul, h3]
    simp only [hU, hVt]
    rw [h2, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    linear_combination ((t : ℂ) * conj (W (t, x)) * covD A (ex l) Y (r, x)) * h4
  symm
  rw [he, eNorm_mul, ← ofReal_norm (((t * r : ℝ)) : ℂ), Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg ht0.le hr0.le), ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hr0.le), ← ENNReal.ofReal_mul (by positivity),
    show r⁻¹ * t⁻¹ * (t * r) = 1 by field_simp, ENNReal.ofReal_one, one_mul]

/-- `‖∫_r^τ W‖₂` is finite, `W` being bounded on `[r, τ)`. -/
private theorem eLpNorm_integral_ne_top_of_bound {W : HPlane → ℂ} (hWs : ContinuousOn W (slab T))
    {r τ : ℝ} (hr0 : 0 < r) (hrτ : r ≤ τ) (hτT : τ < T) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hwb : ∀ t ∈ Ioo r τ, eLpNorm (fun x : Plane => W (t, x)) 2 volume ≤ M) :
    eLpNorm (fun x : Plane => ∫ t in r..τ, W (t, x)) 2 volume ≠ ⊤ := by
  have hZc : Continuous fun x : Plane => ∫ t in r..τ, W (t, x) :=
    continuous_intervalIntegral_slab hWs hr0 hrτ hτT
  have h1 : eLpNorm (fun x : Plane => ∫ t in r..τ, W (t, x)) 2 volume ≤
      ∫⁻ t in Ioo r τ, eLpNorm (fun x : Plane => W (t, x)) 2 volume := by
    refine eLpNorm_two_le_lintegral_slices hWs hr0.le hτT.le hZc fun x => ?_
    rw [intervalIntegral.integral_of_le hrτ, integral_Ioc_eq_integral_Ioo]
    exact eNorm_integral_le_lintegral_eNorm _
  refine ne_top_of_le_ne_top ?_ (h1.trans (setLIntegral_mono' (g := fun _ => M)
    measurableSet_Ioo hwb))
  rw [setLIntegral_const, Real.volume_Ioo]
  exact ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top

/-- `⟨Z, Σ_l f_l⟩` is bounded by `Σ_l |⟨Z, f_l⟩|`, for `L²` functions. -/
private theorem eNorm_integral_conj_mul_sum_le {Z : Plane → ℂ} {f : Fin 2 → Plane → ℂ}
    (hZc : Continuous Z) (hZ : eLpNorm Z 2 volume ≠ ⊤) (hf : ∀ l, MemLp (f l) 2 volume) :
    ‖∫ x, conj (Z x) * ∑ l, f l x‖ₑ ≤ ∑ l, ‖∫ x, conj (Z x) * f l x‖ₑ := by
  have hZ2 : MemLp Z 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_top_iff_ne_top.2 hZ)
  have hZs : MemLp (fun x => conj (Z x)) 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (by
      rw [eLpNorm_congr_norm_ae (f := fun x => conj (Z x)) (g := Z)
        (Complex.continuous_conj.comp hZc).aestronglyMeasurable hZc.aestronglyMeasurable
        (Eventually.of_forall fun x => RCLike.norm_conj _)]
      exact hZ2.eLpNorm_lt_top)
  have hi : ∀ l, Integrable (fun x => conj (Z x) * f l x) volume :=
    fun l => hZs.integrable_mul (hf l)
  have he : ∫ x, conj (Z x) * ∑ l, f l x = ∑ l, ∫ x, conj (Z x) * f l x := by
    rw [← integral_finsetSum _ fun l _ => hi l]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [Finset.mul_sum])
  rw [he]
  exact eNorm_sum_le _ _

/-- Almost orthogonality for the top order term: with `Y_l = 𝐃_l 𝐃_j φ`,
`∫_σ^τ ∫_r^τ |⟨W(t), 𝐃_l Y_l(r)⟩| dt dr ≤ Co (‖·‖₃ + ‖·‖₄) ‖·‖_{2, (σ, τ)}`. -/
private theorem exists_lintegral_pairing_le : ∃ Co : ℝ≥0, ∀ (S T : ℝ) (X : FEConfig) (A : HConn)
    (φ : HPlane → ℂ), 0 < S → S < T → IsCaloricFlow T X A φ →
    eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) → ∀ (j l : Fin 2) (σ τ : ℝ),
    0 < σ → τ < S →
    ∫⁻ r in Ioo σ τ, ∫⁻ t in Ioo r τ,
        ‖∫ x : Plane, conj (covLap A ex (covD A (ex j) φ) (t, x)) *
          covD A (ex l) (iterCovD A ex [l, j] φ) (r, x)‖ₑ ≤
      Co * (scaleNorm (Ioo 0 S) 2 (parNorm A (-((2 : ℝ≥0∞)⁻¹).toReal) 3 2 φ) +
          scaleNorm (Ioo 0 S) 2 (parNorm A (-((2 : ℝ≥0∞)⁻¹).toReal) 4 2 φ)) *
        scaleNorm (Ioo σ τ) 2 (parNorm A (-((2 : ℝ≥0∞)⁻¹).toReal) 2 2 φ) := by
  obtain ⟨Co, hCo⟩ := almost_orthogonality
  refine ⟨Co, fun S T X A φ hS hST h hF j l σ τ hσ0 hτS => ?_⟩
  have hS' := h.mono hST.le
  have hτT : τ < T := hτS.trans hST
  have hsub : Ioo σ τ ⊆ Ioo 0 S := Ioo_subset_Ioo hσ0.le hτS.le
  have hsubT : Ioo 0 S ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl hST.le
  have hslabS : slab S ⊆ slab T := prod_mono hsubT Subset.rfl
  have hA := h.ym.smooth
  set Y : Fin 2 → HPlane → ℂ := fun l => iterCovD A ex [l, j] φ with hY
  set W : HPlane → ℂ := covLap A ex (covD A (ex j) φ) with hWdef
  have hYs : ∀ l, ContDiffOn ℝ ∞ (Y l) (slab T) := fun l => contDiffOn_word h _
  have hWs : ContDiffOn ℝ ∞ W (slab T) := contDiffOn_covLap_covD h j
  set n : ℕ → ℝ → ℝ≥0∞ := fun k r => parNorm A (-((2 : ℝ≥0∞)⁻¹).toReal) k 2 φ r with hn
  change ∫⁻ r in Ioo σ τ, ∫⁻ t in Ioo r τ,
      ‖∫ x : Plane, conj (W (t, x)) * covD A (ex l) (Y l) (r, x)‖ₑ ≤
    Co * (scaleNorm (Ioo 0 S) 2 (n 3) + scaleNorm (Ioo 0 S) 2 (n 4)) *
      scaleNorm (Ioo σ τ) 2 (n 2)
  set U : HPlane → ℂ := fun z => ((z.1 : ℝ) : ℂ) * W z with hU
  set Vt : Fin 2 → HPlane → ℂ := fun l z => ((z.1 ^ (1 / 2 : ℝ) : ℝ) : ℂ) * Y l z with hVt
  have hUs : ContDiffOn ℝ ∞ U (slab S) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn contDiffOn_fst).mul (hWs.mono hslabS)
  have hVts : ∀ l, ContDiffOn ℝ ∞ (Vt l) (slab S) := fun l =>
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_fst.rpow_const_of_ne
      fun z hz => (mem_slab.1 hz).1.ne')).mul ((hYs l).mono hslabS)
  have hU00 : scaleNorm (Ioo σ τ) 2 (parNorm A 0 0 2 U) ≤
      scaleNorm (Ioo 0 S) 2 (n 3) := by
    refine (scaleNorm_mono measurableSet_Ioo
      ((aemeasurable_parNorm (hA.mono hslabS) (hUs) _ _ _).mono_set hsub) fun t ht => ?_).trans
      (scaleNorm_mono_set hsub _ _)
    have ht0 : 0 < t := hσ0.trans ht.1
    have h1 : eLpNorm (fun x : Plane => U (t, x)) 2 volume =
        ENNReal.ofReal t * eLpNorm (fun x : Plane => W (t, x)) 2 volume := by
      rw [show (fun x : Plane => U (t, x)) = (t : ℂ) • fun x : Plane => W (t, x) from rfl,
        eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have h3 : parNorm A 0 0 2 U t = eLpNorm (fun x : Plane => U (t, x)) 2 volume := by
      simp [parNorm]
    simp only [hn]
    rw [h3, h1, parNorm_half_eq A φ (k := 3) (e := 1) (by norm_num), Real.rpow_one]
    exact mul_le_mul_right (eLpNorm_covLap_covD_le A φ j t) _
  have hU01 : scaleNorm (Ioo σ τ) 2 (parNorm A 0 1 2 U) ≤
      scaleNorm (Ioo 0 S) 2 (n 4) :=
    (scaleNorm_mono measurableSet_Ioo
      ((aemeasurable_parNorm (hA.mono hslabS) hUs _ _ _).mono_set hsub)
      fun t ht => parNorm_one_timeW_le h j (hsubT (hsub ht))).trans
      (scaleNorm_mono_set hsub _ _)
  have hVle : ∀ l, scaleNorm (Ioo σ τ) 2 (parNorm A 0 0 2 (Vt l)) ≤
      scaleNorm (Ioo σ τ) 2 (n 2) := fun l =>
    scaleNorm_mono measurableSet_Ioo
      ((aemeasurable_parNorm (hA.mono hslabS) (hVts l) _ _ _).mono_set hsub) fun t ht =>
      parNorm_zero_sqrtY_le A φ j l (hσ0.trans ht.1)
  have h1 := hCo S σ τ A X.F U (Vt l) l hS hS'.ym hS'.caloric hS'.mag hF
    (hUs.of_le (by exact_mod_cast le_top)) ((hVts l).of_le (by exact_mod_cast le_top))
    hσ0.le hτS.le
  exact (lintegral_weights_eq (W := W) (hYs l) A l hσ0 hτT).trans_le
    (h1.trans (mul_le_mul' (mul_le_mul_right (add_le_add hU00 hU01) _) (hVle l)))

/-- `‖∫_{s₁}^{s₂} 𝐃^ℓ𝐃_ℓ 𝐃_j φ‖₂ → 0` as `s₂ - s₁ → 0`. -/
theorem small_integral_covLap (hS : 0 < S) (hST : S < T) (h : IsCaloricFlow T X A φ)
    (hF : eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) (j : Fin 2) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ δ > (0 : ℝ), ∀ s₁ s₂, 0 < s₁ → s₁ ≤ s₂ → s₂ < S → s₂ - s₁ < δ →
      eLpNorm (fun x : Plane => ∫ r in s₁..s₂, covLap A ex (covD A (ex j) φ) (r, x)) 2 volume
        ≤ ε := by
  obtain ⟨Co, hCo⟩ := exists_lintegral_pairing_le
  obtain ⟨C1, hC1⟩ := covD_smoothing 0
  obtain ⟨C2, hC2⟩ := covD_smoothing 1
  obtain ⟨C3, hC3⟩ := covD_smoothing 2
  have hS' := h.mono hST.le
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD
  have hDt : D ≠ ⊤ := X.dNorm_ne_top
  have hsubT : Ioo 0 S ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl hST.le
  set Y : Fin 2 → HPlane → ℂ := fun l => iterCovD A ex [l, j] φ with hY
  set W : HPlane → ℂ := covLap A ex (covD A (ex j) φ) with hWdef
  have hYs : ∀ l, ContDiffOn ℝ ∞ (Y l) (slab T) := fun l => contDiffOn_word h _
  have hWs : ContDiffOn ℝ ∞ W (slab T) := contDiffOn_covLap_covD h j
  have hWsum : ∀ z, W z = ∑ l, covD A (ex l) (Y l) z := fun z => rfl
  have hA := h.ym.smooth
  set w : List (Fin 2) → ℝ → ℝ≥0∞ := fun L r =>
    eLpNorm (fun x : Plane => iterCovD A ex L φ (r, x)) 2 volume with hw
  set n : ℕ → ℝ → ℝ≥0∞ := fun k r => parNorm A (-((2 : ℝ≥0∞)⁻¹).toReal) k 2 φ r with hn
  -- Step 1: the norms of order `2, 3, 4` are bounded by the data
  have hnm : ∀ k, AEMeasurable (n k) (volume.restrict (Ioo 0 S)) := fun k =>
    (aemeasurable_parNorm hA h.smooth _ _ _).mono_set hsubT
  have hn2 : scaleNorm (Ioo 0 S) 2 (n 2) ≤ C1 * D :=
    le_add_self.trans (hC1 S X A φ 2 hS hS' hF le_rfl)
  have hn3 : scaleNorm (Ioo 0 S) 2 (n 3) ≤ C2 * D :=
    le_add_self.trans (hC2 S X A φ 2 hS hS' hF le_rfl)
  have hn4 : scaleNorm (Ioo 0 S) 2 (n 4) ≤ C3 * D :=
    le_add_self.trans (hC3 S X A φ 2 hS hS' hF le_rfl)
  have hfin : ∀ (C : ℝ≥0), (C : ℝ≥0∞) * D ≠ ⊤ := fun C =>
    ENNReal.mul_ne_top ENNReal.coe_ne_top hDt
  -- Step 2: choose `δ` such that the second order norm is small on short intervals
  set M : ℝ≥0∞ := 4 * (Co * (C2 * D + C3 * D)) with hM
  have hMt : M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2 ⟨hfin _, hfin _⟩))
  have hM1 : M + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hMt, ENNReal.one_ne_top⟩
  have hε' : 0 < ε ^ 2 / (M + 1) := ENNReal.div_pos (ENNReal.pow_pos hε 2).ne' hM1
  obtain ⟨δ, hδ, hsmall⟩ := exists_scaleNorm_Ioo_le (hnm 2)
    (ne_top_of_le_ne_top (hfin _) hn2) hε'
  refine ⟨δ, hδ, fun σ τ hσ0 hστ hτS hlt => ?_⟩
  have hτT : τ < T := hτS.trans hST
  have hsub : Ioo σ τ ⊆ Ioo 0 S := Ioo_subset_Ioo hσ0.le hτS.le
  -- Step 3: the order `3` norms bound `W` and each `𝐃_l Y_l` in `L²`
  have hb3 : ∀ t ∈ Ioo 0 S, ∑ J : Fin 3 → Fin 2, w (List.ofFn J) t ≤
      ENNReal.ofReal (t ^ (-1 : ℝ)) * (C3 * D) := by
    intro t ht
    have h1 := (le_supNorm (g := parNorm A (-((2 : ℝ≥0∞)⁻¹).toReal) 3 2 φ) ht).trans
      (le_self_add.trans (hC3 S X A φ 2 hS hS' hF le_rfl))
    rw [parNorm_half_eq A φ (k := 3) (e := 1) (by norm_num), Real.rpow_one] at h1
    have h2 : ENNReal.ofReal (t ^ (-1 : ℝ)) * ENNReal.ofReal t = 1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), Real.rpow_neg_one,
        inv_mul_cancel₀ ht.1.ne', ENNReal.ofReal_one]
    have h3 := mul_le_mul_right h1 (ENNReal.ofReal (t ^ (-1 : ℝ)))
    rwa [← mul_assoc, h2, one_mul] at h3
  have hWle : ∀ t ∈ Ioo 0 S, eLpNorm (fun x : Plane => W (t, x)) 2 volume ≤
      ∑ J : Fin 3 → Fin 2, w (List.ofFn J) t := fun t _ =>
    eLpNorm_covLap_covD_le A φ j t
  have hYle : ∀ l, ∀ t ∈ Ioo 0 S, eLpNorm (fun x : Plane => covD A (ex l) (Y l) (t, x)) 2 volume ≤
      ∑ J : Fin 3 → Fin 2, w (List.ofFn J) t := fun l t _ =>
    HigherEnergyAux.le_sum_word (L := [l, l, j]) (fun L => w L t) rfl
  have hfin3 : ∀ t ∈ Ioo 0 S, ENNReal.ofReal (t ^ (-1 : ℝ)) * (C3 * D) ≠ ⊤ := fun t _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _)
  set Mσ : ℝ≥0∞ := ENNReal.ofReal (σ ^ (-1 : ℝ)) * (C3 * D) with hMσ
  have hMσt : Mσ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _)
  have hwb : ∀ t ∈ Ico σ τ, eLpNorm (fun x : Plane => W (t, x)) 2 volume ≤ Mσ := by
    intro t ht
    have ht0 : t ∈ Ioo 0 S := ⟨hσ0.trans_le ht.1, ht.2.trans hτS⟩
    refine (hWle t ht0).trans ((hb3 t ht0).trans (mul_le_mul_left ?_ _))
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hσ0 ht.1 (by norm_num))
  obtain ⟨hsq, hpair⟩ := sq_eLpNorm_intervalIntegral_le hWs.continuousOn hσ0 hστ hτT hMσt hwb
  have hsl : ∀ {G : HPlane → ℂ}, ContinuousOn G (slab T) → ∀ r ∈ Ioo 0 S,
      Continuous fun x : Plane => G (r, x) := fun hG r hr =>
    continuous_slice_of_continuousOn_slab hG (hsubT hr)
  have hDYc : ∀ l, ContinuousOn (covD A (ex l) (Y l)) (slab T) := fun l =>
    (contDiffOn_covD (isOpen_slab T) h.ym.smooth (hYs l) _).continuousOn
  have hDV2 : ∀ l, ∀ r ∈ Ioo σ τ,
      eLpNorm (fun x : Plane => covD A (ex l) (Y l) (r, x)) 2 volume ≠ ⊤ := fun l r hr =>
    ne_top_of_le_ne_top (hfin3 r (hsub hr)) ((hYle l r (hsub hr)).trans (hb3 r (hsub hr)))
  -- Step 4: almost orthogonality
  set P : Fin 2 → ℝ → ℝ≥0∞ := fun l r => ∫⁻ t in Ioo r τ,
    ‖∫ x : Plane, conj (W (t, x)) * covD A (ex l) (Y l) (r, x)‖ₑ with hP
  have hortho : ∀ l, ∫⁻ r in Ioo σ τ, P l r ≤
      Co * (C2 * D + C3 * D) * scaleNorm (Ioo σ τ) 2 (n 2) := fun l =>
    (hCo S T X A φ hS hST h hF j l σ τ hσ0 hτS).trans
      (mul_le_mul_left (mul_le_mul_right (add_le_add hn3 hn4) _) _)
  have hPm : ∀ l, AEMeasurable (P l) (volume.restrict (Ioo σ τ)) := fun l =>
    aemeasurable_lintegral_eNorm_pairing hWs.continuousOn (hDYc l) hσ0 hτT.le
  -- Step 5: the pointwise bound of the pairing by `Σ_l P_l`
  have hpt : ∀ r ∈ Ioo σ τ,
      ‖∫ x : Plane, conj (∫ t in r..τ, W (t, x)) * W (r, x)‖ₑ ≤ ∑ l, P l r := by
    intro r hr
    have hr0 : 0 < r := hσ0.trans hr.1
    have hrS : r ∈ Ioo 0 S := hsub hr
    have hZ := eLpNorm_integral_ne_top_of_bound hWs.continuousOn hr0 hr.2.le hτT hMσt
      fun t ht => hwb t ⟨hr.1.le.trans ht.1.le, ht.2⟩
    simp only [hWsum (r, _)] at hZ ⊢
    refine (eNorm_integral_conj_mul_sum_le
      (continuous_intervalIntegral_slab (W := W) hWs.continuousOn hr0 hr.2.le hτT) ?_ fun l =>
        (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_top_iff_ne_top.2 (hDV2 l r hr))).trans
      (Finset.sum_le_sum fun l _ => ?_)
    · exact hZ
    · have := hpair r hr _ (hsl (hDYc l) r hrS) (hDV2 l r hr)
      exact this
  -- Step 6: assembly
  have hfinal : eLpNorm (fun x : Plane => ∫ t in σ..τ, W (t, x)) 2 volume ^ 2 ≤ ε ^ 2 := by
    have h1 : ∫⁻ r in Ioo σ τ, ‖∫ x : Plane, conj (∫ t in r..τ, W (t, x)) * W (r, x)‖ₑ ≤
        ∑ l : Fin 2, ∫⁻ r in Ioo σ τ, P l r := by
      rw [← lintegral_finsetSum' _ fun l _ => hPm l]
      exact setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall hpt)
    refine hsq.trans ((mul_le_mul_right (h1.trans (Finset.sum_le_sum fun l _ => hortho l)) _).trans
      ?_)
    have h2 : 2 * ∑ _l : Fin 2, (Co : ℝ≥0∞) * (C2 * D + C3 * D) * scaleNorm (Ioo σ τ) 2 (n 2) =
        M * scaleNorm (Ioo σ τ) 2 (n 2) := by
      rw [Fin.sum_univ_two, hM]
      ring
    rw [h2]
    refine (mul_le_mul' (le_self_add : M ≤ M + 1) (hsmall σ τ hσ0.le hτS.le hlt)).trans ?_
    exact ENNReal.mul_div_le
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 hfinal

/-- Continuity of `s ↦ 𝐃_j φ(s)` in `L²`. -/
theorem small_covD (hS : 0 < S) (hST : S < T) (h : IsCaloricFlow T X A φ)
    (hF : eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) (j : Fin 2) :
    Small S
      (fun s₁ s₂ => eLpNorm (fun x : Plane => covD A (ex j) φ (s₁, x) - covD A (ex j) φ (s₂, x))
        2 volume)
      (fun s => eLpNorm (fun x : Plane => covD A (ex j) φ (s, x) - X.Dφ j x) 2 volume) := by
  have hS' := h.mono hST.le
  have hA := h.ym.smooth
  obtain ⟨C, hC⟩ := magField_smoothing 0
  obtain ⟨Md, hMd, hMb⟩ := h.bound_Dφ
  set M := eLpNorm X.F 2 volume with hM
  have hMt : M ≠ ⊤ := X.memLp_F_two.eLpNorm_ne_top
  have hDc : ContinuousOn (covD A (ex j) φ) (slab T) := (contDiffOn_covD_flow h j).continuousOn
  refine SliceCont.small (q := 2) ?_ hS hST hDc (X.memLp_Dφ j).aestronglyMeasurable one_le_two
    (h.trace_Dφ j)
  set W : HPlane → ℂ := covLap A ex (covD A (ex j) φ) with hW
  set Z : HPlane → ℂ := fun z => 2 * Complex.I *
    ∑ l, (curv A (ex j) (ex l) z : ℂ) * covD A (ex l) φ z with hZ
  have hWc : ContinuousOn W (slab T) := (contDiffOn_covLap (isOpen_slab T) hA
    (contDiffOn_covD_flow h j) ex).continuousOn
  have hterm : ∀ l : Fin 2, ContinuousOn
      (fun z => (curv A (ex j) (ex l) z : ℂ) * covD A (ex l) φ z) (slab T) := fun l =>
    (Complex.continuous_ofReal.comp_continuousOn
      (contDiffOn_curv (isOpen_slab T) hA _ _).continuousOn).mul
      (contDiffOn_covD_flow h l).continuousOn
  have hZc : ContinuousOn Z (slab T) :=
    continuousOn_const.mul (continuousOn_finsetSum _ fun l _ => hterm l)
  set K : ℝ≥0∞ := 4 * (C * M * Md) with hK
  have hKt : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hMt) hMd)
  set g : ℝ → ℝ≥0∞ := fun r => K * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) with hg
  have hgint : ∫⁻ r in Ioo 0 S, g r ≠ ⊤ :=
    lintegral_const_mul_rpow_ne_top hS.le (by norm_num) hKt
  -- the lower order term
  have hZb : ∀ r ∈ Ioo 0 S, eLpNorm (fun x : Plane => Z (r, x)) 2 volume ≤ g r := by
    intro r hr
    have hrT : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans hST⟩
    have h2 := sum_words_le_of_supNorm (A := 0)
      (α := 1 / 2 - ((⊤ : ℝ≥0∞)⁻¹).toReal) (n := 0) (U := fun z => (magField A z : ℂ)) (p := ⊤)
      (e := 1 / 2) hr (by simp) (hC ⊤ S A X.F le_top hS'.ym hS'.mag)
    have hmag : ContinuousOn (magField A) (slab T) :=
      (contDiffOn_magField (isOpen_slab T) hA).continuousOn
    have hmsl : Continuous fun x : Plane => magField A (r, x) :=
      continuous_slice_of_continuousOn_slab hmag hrT
    have hmC : Continuous fun x : Plane => (magField A (r, x) : ℂ) :=
      Complex.continuous_ofReal.comp hmsl
    have hFtop : eLpNorm (fun x : Plane => (magField A (r, x) : ℂ)) ⊤ volume ≤
        C * M * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) := by
      simpa [iterCovD] using h2
    have hb : ∀ l : Fin 2, eLpNorm (fun x : Plane =>
        (curv A (ex j) (ex l) (r, x) : ℂ) * covD A (ex l) φ (r, x)) 2 volume ≤
        C * M * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * Md := by
      intro l
      have hpt : ∀ x : Plane, ‖(magField A (r, x) : ℂ)‖ₑ ≤
          C * M * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) := fun x =>
        (eNorm_le_eLpNorm_top_of_continuous hmC x).trans hFtop
      have hcur : ∀ x : Plane, ‖(curv A (ex j) (ex l) (r, x) : ℂ)‖ₑ ≤
          ‖(magField A (r, x) : ℂ)‖ₑ := by
        intro x
        have hself : ∀ v : HPlane, curv A v v (r, x) = 0 := fun v => by simp [curv]
        have hanti : curv A (ex 1) (ex 0) (r, x) = -magField A (r, x) := by
          simp [magField, curv]
        have h01 : curv A (ex 0) (ex 1) (r, x) = magField A (r, x) := rfl
        fin_cases j <;> fin_cases l <;> simp [hself, hanti, h01]
      have hm : AEStronglyMeasurable (fun x : Plane =>
          (curv A (ex j) (ex l) (r, x) : ℂ) * covD A (ex l) φ (r, x)) volume :=
        (continuous_slice_of_continuousOn_slab (hterm l) hrT).aestronglyMeasurable
      refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 hm
        (Eventually.of_forall fun x => ?_))
        (mul_le_mul_right (hMb r hrT l) _)
      rw [eNorm_mul]
      exact mul_le_mul_left ((hcur x).trans (hpt x)) _
    have e : (fun x : Plane => Z (r, x)) = (2 * Complex.I) • ∑ l : Fin 2, fun x : Plane =>
        (curv A (ex j) (ex l) (r, x) : ℂ) * covD A (ex l) φ (r, x) := by
      funext x
      simp only [hZ, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [e, eLpNorm_const_smul]
    have h2I : ‖(2 * Complex.I : ℂ)‖ₑ = 2 := by
      rw [← ofReal_norm]
      simp
    rw [h2I]
    refine (mul_le_mul_right ((eLpNorm_sum_le one_le_two).trans
      (Finset.sum_le_sum fun l _ => hb l)) _).trans (le_of_eq ?_)
    rw [Fin.sum_univ_two]
    simp only [hg, hK]
    ring
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨δ1, hδ1, h1⟩ := small_integral_covLap hS hST h hF j hε2
  obtain ⟨δ2, hδ2, h2⟩ := exists_setLIntegral_Ioo_le hgint hε2
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun s₁ s₂ hs₁ h12 hs₂ hlt => ?_⟩
  have hsT : s₂ < T := hs₂.trans hST
  have hIW : Continuous fun x : Plane => ∫ r in s₁..s₂, W (r, x) :=
    continuous_intervalIntegral_slab hWc hs₁ h12 hsT
  have hIZ : Continuous fun x : Plane => ∫ r in s₁..s₂, Z (r, x) :=
    continuous_intervalIntegral_slab hZc hs₁ h12 hsT
  have e : (fun x : Plane => covD A (ex j) φ (s₂, x) - covD A (ex j) φ (s₁, x)) =
      (fun x => ∫ r in s₁..s₂, W (r, x)) - fun x => ∫ r in s₁..s₂, Z (r, x) := by
    funext x
    have hint : ∀ G : HPlane → ℂ, ContinuousOn G (slab T) →
        IntervalIntegrable (fun r => G (r, x)) volume s₁ s₂ := fun G hG =>
      (continuousOn_line_slab hG hs₁ h12 hsT).intervalIntegrable
    rw [Pi.sub_apply, ← intervalIntegral.integral_sub (hint W hWc) (hint Z hZc)]
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r => covD A (ex j) φ (r, x)) (fun r hr => ?_)
      ((hint W hWc).sub (hint Z hZc))).symm
    rw [uIcc_of_le h12] at hr
    exact h.hasDerivAt_covD ⟨hs₁.trans_le hr.1, hr.2.trans_lt hsT⟩ x j
  rw [e]
  refine (eLpNorm_sub_le one_le_two).trans ?_
  refine (add_le_add (h1 s₁ s₂ hs₁ h12 hs₂ (hlt.trans_le (min_le_left _ _))) ?_).trans_eq
    (ENNReal.add_halves ε)
  refine (eLpNorm_two_le_lintegral_slices hZc hs₁.le hsT.le hIZ fun x => ?_).trans ?_
  · rw [intervalIntegral.integral_of_le h12, integral_Ioc_eq_integral_Ioo]
    exact eNorm_integral_le_lintegral_eNorm _
  refine (setLIntegral_mono' measurableSet_Ioo fun r hr => hZb r
    ⟨hs₁.trans hr.1, hr.2.trans hs₂⟩).trans
    (h2 s₁ s₂ hs₁.le hs₂.le (hlt.trans_le (min_le_right _ _)))

end Flow

end Magnetic
