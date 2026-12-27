module

public import css_gwp.Tension.HighDiff.Slice
public import css_gwp.Tension.MagneticField.Basic
public import css_gwp.Tension.Defs

/-!
# The heat propagator applied to the difference of the higher order sources

Bounds for one solution on a time slice, and the far (`e^{σΔ}` after integration by parts) and
near (plain `L²`) estimates of `e^{σΔ}δ(highSource)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.HighDiffAux

variable {T r σ : ℝ} {A A' : HConn} {φ φ' : HPlane → ℂ}

/-! ### One solution -/

theorem d1_eq (A : HConn) (φ : HPlane → ℂ) (k : Fin 2) :
    d1 A φ k = iterCovD A ex (List.ofFn ![k]) φ := by
  simp [d1, iterCovD_cons, List.ofFn_succ]

theorem d2_eq (A : HConn) (φ : HPlane → ℂ) (l k : Fin 2) :
    d2 A φ l k = iterCovD A ex (List.ofFn ![l, k]) φ := by
  simp [d2, d1, iterCovD_cons, List.ofFn_succ]

theorem ofReal_mul_sn_d1_le (α : ℝ) (p : ℝ≥0∞) (k : Fin 2) :
    ENNReal.ofReal (r ^ (α + 1 / 2)) * sn r p (d1 A φ k) ≤ parNorm A α 1 p φ r := by
  rw [parNorm, Nat.cast_one, d1_eq]
  refine mul_le_mul_right ?_ _
  exact Finset.single_le_sum (f := fun J : Fin 1 → Fin 2 =>
    eLpNorm (fun x : Plane => iterCovD A ex (List.ofFn J) φ (r, x)) p volume)
    (a := ![k]) (fun _ _ => zero_le) (Finset.mem_univ ![k])

theorem ofReal_mul_sn_d2_le (α : ℝ) (p : ℝ≥0∞) (l k : Fin 2) :
    ENNReal.ofReal (r ^ (α + 1)) * sn r p (d2 A φ l k) ≤ parNorm A α 2 p φ r := by
  rw [parNorm, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, d2_eq]
  refine mul_le_mul_right ?_ _
  exact Finset.single_le_sum (f := fun J : Fin 2 → Fin 2 =>
    eLpNorm (fun x : Plane => iterCovD A ex (List.ofFn J) φ (r, x)) p volume)
    (a := ![l, k]) (fun _ _ => zero_le) (Finset.mem_univ ![l, k])

/-- The bounds of `𝐃φ` and `𝐃²φ` on a time slice. -/
theorem slice_bounds : ∃ C : ℝ≥0, ∀ (lam S : ℝ) (X : FEConfig) (A : HConn)
    (φ : HPlane → ℂ) (r : ℝ), 0 < lam → IsSmoothExt lam S X A φ → r ∈ Ioc 0 S →
    ∀ D : ℝ≥0∞, ∑ j, eLpNorm (X.Dφ j) 2 volume ≤ D → D ≠ ⊤ →
    (∀ k, sn r 2 (d1 A φ k) ≤ C * D) ∧
    (∀ k, sn r 4 (d1 A φ k) ≤ ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) * (C * D)) ∧
    (∀ l k, sn r 2 (d2 A φ l k) ≤ ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * (C * D)) ∧
    (∀ k, sn r ⊤ (d1 A φ k) ≠ ⊤) ∧ (∀ l k, sn r ⊤ (d2 A φ l k) ≠ ⊤) := by
  obtain ⟨C0, h0⟩ := IsSmoothExt.parNorm_scalar_le 0
  obtain ⟨C1, h1⟩ := IsSmoothExt.parNorm_scalar_le 1
  refine ⟨C0 + C1, fun lam S X A φ r hlam h hr D hD hDt => ?_⟩
  have hr0 := hr.1
  have key1 : ∀ (p : ℝ≥0∞) (k : Fin 2), 2 ≤ p →
      ENNReal.ofReal (r ^ (-(p⁻¹).toReal + 1 / 2)) * sn r p (d1 A φ k) ≤ (C0 + C1 : ℝ≥0) * D := by
    intro p k hp
    refine (ofReal_mul_sn_d1_le _ p k).trans ((h0 lam S X A φ p r hlam h hp hr).trans ?_)
    exact mul_le_mul' (ENNReal.coe_le_coe.2 le_self_add) hD
  have key2 : ∀ (p : ℝ≥0∞) (l k : Fin 2), 2 ≤ p →
      ENNReal.ofReal (r ^ (-(p⁻¹).toReal + 1)) * sn r p (d2 A φ l k) ≤ (C0 + C1 : ℝ≥0) * D := by
    intro p l k hp
    refine (ofReal_mul_sn_d2_le _ p l k).trans ((h1 lam S X A φ p r hlam h hp hr).trans ?_)
    exact mul_le_mul' (ENNReal.coe_le_coe.2 le_add_self) hD
  have hB : ((C0 + C1 : ℝ≥0) : ℝ≥0∞) * D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hDt
  have h24 : (2 : ℝ≥0∞) ≤ 4 := by norm_num
  refine ⟨fun k => ?_, fun k => ?_, fun l k => ?_, fun k => ?_, fun l k => ?_⟩
  · have h := key1 2 k le_rfl
    rwa [show -((2 : ℝ≥0∞)⁻¹).toReal + 1 / 2 = (0 : ℝ) by norm_num, Real.rpow_zero,
      ENNReal.ofReal_one, one_mul] at h
  · have h := key1 4 k h24
    rw [show -((4 : ℝ≥0∞)⁻¹).toReal + 1 / 2 = (1 / 4 : ℝ) by
      rw [ENNReal.toReal_inv]; norm_num] at h
    exact le_ofReal_rpow_mul hr0 h
  · have h := key2 2 l k le_rfl
    rw [show -((2 : ℝ≥0∞)⁻¹).toReal + 1 = (1 / 2 : ℝ) by norm_num] at h
    exact le_ofReal_rpow_mul hr0 h
  · intro htop
    have h := key1 ⊤ k le_top
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hr0 _)).ne'] at h
    exact hB (top_le_iff.1 h)
  · intro htop
    have h := key2 ⊤ l k le_top
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hr0 _)).ne'] at h
    exact hB (top_le_iff.1 h)

/-! ### The heat propagator -/

theorem memLp_of_ne_top {f : Plane → ℂ} {p : ℝ≥0∞} (hp : p ≠ 0) (h : eLpNorm f p volume ≠ ⊤) :
    MemLp f p volume :=
  (memLp_iff_eLpNorm_of_ne_zero hp).2 h.lt_top

theorem integrable_heatKernel_smul (hσ : 0 < σ) {f : Plane → ℂ} (hf : MemLp f 1 volume)
    (x : Plane) : Integrable (fun y => heatKernel σ (x - y) • f y) :=
  Heat.integrable_heatKernel_smul (Heat.heatAdm_of_memLp le_rfl hf) hσ x

theorem aesm_heat_of_memLp {f : Plane → ℂ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (heat σ f) volume := by
  have hk : Continuous fun p : Plane × Plane => heatKernel σ (p.1 - p.2) := by
    unfold heatKernel
    fun_prop
  exact AEStronglyMeasurable.integral_prod_right' (ν := (volume : Measure Plane))
    (f := fun p : Plane × Plane => heatKernel σ (p.1 - p.2) • f p.2)
    (hk.aestronglyMeasurable.smul hf.comp_snd)

theorem heat_add' (hσ : 0 < σ) {f g : Plane → ℂ} (hf : MemLp f 1 volume) (hg : MemLp g 1 volume) :
    heat σ (fun y => f y + g y) = fun x => heat σ f x + heat σ g x := by
  funext x
  unfold heat
  simp only [smul_add]
  exact integral_add (integrable_heatKernel_smul hσ hf x) (integrable_heatKernel_smul hσ hg x)

theorem abs_eps_le (j k : Fin 2) : |eps j k| ≤ 1 := by
  unfold eps
  split_ifs <;> norm_num

theorem highSource_eq (A : HConn) (φ : HPlane → ℂ) (j : Fin 2) (z : HPlane) :
    highSource A φ j z = -2 * ∑ k, eps j k * (srcP A φ k z).im := by
  unfold highSource srcP
  simp only [Complex.im_sum]
  rfl

/-- `e^{σΔ}` of the difference of the sources is controlled by `e^{σΔ}δP_k`. -/
theorem eLpNorm_heat_source_le (hσ : 0 < σ) (j : Fin 2)
    (h : ∀ k, MemLp (fun x : Plane => srcP A φ k (r, x)) 1 volume)
    (h' : ∀ k, MemLp (fun x : Plane => srcP A' φ' k (r, x)) 1 volume) :
    eLpNorm (heat σ fun x : Plane =>
        (highSource A φ j (r, x) : ℂ) - (highSource A' φ' j (r, x) : ℂ)) 2 volume ≤
      ∑ k, 2 * eLpNorm (heat σ fun x : Plane => srcP A φ k (r, x) - srcP A' φ' k (r, x)) 2
        volume := by
  set g : Fin 2 → Plane → ℂ := fun k x => srcP A φ k (r, x) - srcP A' φ' k (r, x) with hg
  have hgm : ∀ k, MemLp (g k) 1 volume := fun k => (h k).sub (h' k)
  set c : Fin 2 → ℝ := fun k => -2 * eps j k with hc
  have he : (heat σ fun x : Plane =>
      (highSource A φ j (r, x) : ℂ) - (highSource A' φ' j (r, x) : ℂ)) =
      ∑ k, fun x => (c k : ℂ) * ((heat σ (g k) x).im : ℂ) := by
    funext x
    rw [Finset.sum_apply]
    have hi : ∀ k, Integrable fun y => heatKernel σ (x - y) * (g k y).im := fun k => by
      refine (integrable_heatKernel_smul hσ (hgm k) x).im.congr (Eventually.of_forall fun y => ?_)
      simp [Complex.real_smul]
    have him : ∀ k, (heat σ (g k) x).im = ∫ y, heatKernel σ (x - y) * (g k y).im := by
      intro k
      refine (integral_im (integrable_heatKernel_smul hσ (hgm k) x)).symm.trans ?_
      exact integral_congr_ae (Eventually.of_forall fun y => by simp [Complex.real_smul])
    have h1 : ∀ y : Plane, heatKernel σ (x - y) •
        ((highSource A φ j (r, y) : ℂ) - (highSource A' φ' j (r, y) : ℂ)) =
        ((∑ k, c k * (heatKernel σ (x - y) * (g k y).im) : ℝ) : ℂ) := by
      intro y
      rw [Complex.real_smul, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
      congr 1
      simp only [highSource_eq, hg, hc, Complex.sub_im, Fin.sum_univ_two]
      ring
    unfold heat
    simp only [h1]
    rw [integral_complex_ofReal, integral_finsetSum _ fun k _ => (hi k).const_mul (c k)]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
    push_cast
    congr 2
    exact (him k).symm
  rw [he]
  refine (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun k _ => ?_)
  have hm := aesm_heat_of_memLp (σ := σ) (hgm k).aestronglyMeasurable
  have hm' : AEStronglyMeasurable (fun x => (c k : ℂ) * ((heat σ (g k) x).im : ℂ)) volume :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Complex.continuous_im.comp_aestronglyMeasurable hm)).const_mul _
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 2) (g := heat σ (g k)) hm'
    (Eventually.of_forall fun x => ?_) 2).trans_eq (by rw [ENNReal.ofReal_ofNat])
  · rw [norm_mul, Complex.norm_real, Complex.norm_real]
    refine mul_le_mul ?_ (Complex.abs_im_le_norm _) (norm_nonneg _) zero_le_two
    rw [hc, Real.norm_eq_abs, abs_mul, abs_neg, abs_two]
    linarith [abs_eps_le j k]

/-- The far estimate: `δP_k` is a divergence plus a remainder. -/
theorem heat_far : ∃ C : ℝ≥0, ∀ (T r σ : ℝ) (A A' : HConn) (φ φ' : HPlane → ℂ) (k : Fin 2),
    ContDiffOn ℝ ∞ A (slab T) → ContDiffOn ℝ ∞ A' (slab T) → ContDiffOn ℝ ∞ φ (slab T) →
    ContDiffOn ℝ ∞ φ' (slab T) → r ∈ Ioo 0 T → 0 < σ →
    (∀ l, sn r 1 (fluxQ A A' φ φ' l k) ≠ ⊤) →
    (∀ l, sn r 1 (fun z => fderiv ℝ (fluxQ A A' φ φ' l k) z (ex l)) ≠ ⊤) →
    sn r 1 (remR A A' φ φ' k) ≠ ⊤ →
    eLpNorm (heat σ fun x : Plane => srcP A φ k (r, x) - srcP A' φ' k (r, x)) 2 volume ≤
      C * (ENNReal.ofReal σ⁻¹ * ∑ l, sn r 1 (fluxQ A A' φ φ' l k) +
        ENNReal.ofReal (σ ^ (-(1 / 2) : ℝ)) * sn r 1 (remR A A' φ φ' k)) := by
  obtain ⟨Cq, hq⟩ := eLpNorm_heat_fderiv_le
  obtain ⟨Cr, hr'⟩ := heat_smoothing 0
  refine ⟨Cq + Cr, fun T r σ A A' φ φ' k hA hA' hφ hφ' hr hσ hQ hdQ hR => ?_⟩
  have hn := (isOpen_slab T)
  have hQs := fun l => contDiffOn_fluxQ hA hA' hφ hφ' l k
  set q : Fin 2 → Plane → ℂ := fun l x => fluxQ A A' φ φ' l k (r, x) with hqdef
  set dq : Fin 2 → Plane → ℂ := fun l x => fderiv ℝ (q l) x (e l) with hdq
  set R : Plane → ℂ := fun x => remR A A' φ φ' k (r, x) with hRdef
  have hder : ∀ l x, HasFDerivAt (q l)
      ((fderiv ℝ (fluxQ A A' φ φ' l k) (r, x)).comp (ContinuousLinearMap.inr ℝ ℝ Plane)) x := by
    intro l x
    have h := ((hQs l).contDiffAt (hn.mem_nhds (show (r, x) ∈ slab T from
      ⟨hr, mem_univ _⟩))).differentiableAt (by simp)
    exact h.hasFDerivAt.comp x (hasFDerivAt_prodMk_right r x)
  have hdqeq : ∀ l, dq l = fun x => fderiv ℝ (fluxQ A A' φ φ' l k) (r, x) (ex l) := by
    intro l
    funext x
    simp only [hdq, (hder l x).fderiv]
    rfl
  have hqc : ∀ l, ContDiff ℝ 1 (q l) := by
    intro l
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    have h := (hQs l).contDiffAt (hn.mem_nhds (show (r, x) ∈ slab T from ⟨hr, mem_univ _⟩))
    exact (h.of_le (by norm_cast)).comp x (contDiff_prodMk_right r).contDiffAt
  have hqm : ∀ l, MemLp (q l) 1 volume := fun l => memLp_of_ne_top one_ne_zero (hQ l)
  have hdqm : ∀ l, MemLp (dq l) 1 volume := fun l => by
    rw [hdqeq l]
    exact memLp_of_ne_top one_ne_zero (hdQ l)
  have hRm : MemLp R 1 volume := memLp_of_ne_top one_ne_zero hR
  have heq : (fun x : Plane => srcP A φ k (r, x) - srcP A' φ' k (r, x)) =
      fun x => (dq 0 x + dq 1 x) + R x := by
    funext x
    rw [srcP_sub hA hA' hφ hφ' k (show (r, x) ∈ slab T from ⟨hr, mem_univ _⟩), Fin.sum_univ_two,
      hdqeq 0, hdqeq 1]
  have h01 : MemLp (fun y => dq 0 y + dq 1 y) 1 volume := (hdqm 0).add (hdqm 1)
  rw [heq, heat_add' hσ h01 hRm, heat_add' hσ (hdqm 0) (hdqm 1)]
  have hm : ∀ {f : Plane → ℂ}, MemLp f 1 volume → AEStronglyMeasurable (heat σ f) volume :=
    fun hf => aesm_heat_of_memLp hf.aestronglyMeasurable
  have hqb : ∀ l, eLpNorm (heat σ (dq l)) 2 volume ≤
      (Cq + Cr : ℝ≥0) * ENNReal.ofReal σ⁻¹ * sn r 1 (fluxQ A A' φ φ' l k) := by
    intro l
    refine (hq σ (q l) l hσ (hqc l) (hqm l) (hdqm l)).trans ?_
    exact mul_le_mul_left (mul_le_mul_left (ENNReal.coe_le_coe.2 le_self_add) _) _
  have hRb : eLpNorm (heat σ R) 2 volume ≤
      (Cq + Cr : ℝ≥0) * ENNReal.ofReal (σ ^ (-(1 / 2) : ℝ)) * sn r 1 (remR A A' φ φ' k) := by
    have h := hr' 2 1 R σ le_rfl one_le_two hRm hσ
    have h1 : ((1 : ℝ≥0∞)⁻¹).toReal - ((2 : ℝ≥0∞)⁻¹).toReal + ((0 : ℕ) : ℝ) / 2 = 1 / 2 := by
      norm_num
    have h2 : gradNorm 0 2 (heat σ R) = eLpNorm (heat σ R) 2 volume := by simp [gradNorm]
    rw [h1, h2] at h
    refine (le_ofReal_rpow_mul hσ h).trans ?_
    rw [← mul_assoc, mul_comm _ (Cr : ℝ≥0∞)]
    exact mul_le_mul_left (mul_le_mul_left (ENNReal.coe_le_coe.2 le_add_self) _) _
  refine (eLpNorm_add_le one_le_two).trans ?_
  refine (add_le_add ((eLpNorm_add_le one_le_two).trans (add_le_add (hqb 0) (hqb 1))) hRb).trans
    (le_of_eq ?_)
  rw [Fin.sum_univ_two]
  ring

/-- The near estimate: `e^{σΔ}` is bounded on `L²`. -/
theorem heat_near : ∃ C : ℝ≥0, ∀ (σ : ℝ) (f : Plane → ℂ), 0 < σ → MemLp f 2 volume →
    eLpNorm (heat σ f) 2 volume ≤ C * eLpNorm f 2 volume := by
  obtain ⟨C, hC⟩ := heat_smoothing 0
  refine ⟨C, fun σ f hσ hf => ?_⟩
  have h := hC 2 2 f σ one_le_two le_rfl hf hσ
  have h1 : ((2 : ℝ≥0∞)⁻¹).toReal - ((2 : ℝ≥0∞)⁻¹).toReal + ((0 : ℕ) : ℝ) / 2 = 0 := by norm_num
  have h2 : gradNorm 0 2 (heat σ f) = eLpNorm (heat σ f) 2 volume := by simp [gradNorm]
  rwa [h1, h2, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at h

end Magnetic.HighDiffAux
