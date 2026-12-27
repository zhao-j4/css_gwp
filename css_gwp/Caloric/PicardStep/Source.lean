module

public import css_gwp.Caloric.PicardStep.Duhamel
public import css_gwp.Caloric.ExtDefs
import css_gwp.Caloric.PicardStep.Sup
import css_gwp.Magnetic.Heat.Smoothing
import css_gwp.Magnetic.Heat.HeatBounds
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import css_gwp.Magnetic.Covariant.IterD

/-!
# The lower order terms of the covariant heat operator with connection `e^{sΔ} a`

`L^p` bounds for all spatial derivatives of `picardSource (heatConn a) U`, written in divergence
form `-2i ∂_j (B_j U) - B_j² U`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

open Heat

/-! ### Calculus of words -/

/-! ### Coefficients with scaling bounds -/

/-- `‖∂_K B(r)‖_∞ ≤ C r^{-β - |K|/2}` for all words `K`. -/
structure CoefB (β : ℝ) (B : ℝ → Plane → ℂ) : Prop where
  smooth : ∀ r, 0 < r → ContDiff ℝ ∞ (B r)
  bound : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r → ∀ K : List (Fin 2), K.length ≤ n → ∀ x,
    ‖iterD e K (B r) x‖ ≤ C * r ^ (-β - (K.length : ℝ) / 2)

private lemma CoefB.deriv {β : ℝ} {B : ℝ → Plane → ℂ} (hB : CoefB β B) (j : Fin 2) :
    CoefB (β + 1 / 2) fun r => iterD e [j] (B r) := by
  refine ⟨fun r hr => contDiff_iterD (hB.smooth r hr) _, fun n => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hB.bound (n + 1)
  refine ⟨C, hC0, fun r hr K hK x => ?_⟩
  have h := hC r hr (K ++ [j]) (by simpa using hK) x
  rw [iterD_append] at h
  refine h.trans_eq ?_
  congr 2
  simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
  ring

/-- The product rule in `L^p`: a coefficient of scaling `β` times a function with
`‖∂_K u‖_p ≤ M r^{-|K|/2}`. -/
theorem eLpNorm_iterD_coef_mul_le {p : ℝ≥0∞} (hp : 1 ≤ p) (I : List (Fin 2)) :
    ∀ {β : ℝ} {B : ℝ → Plane → ℂ}, CoefB β B → ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r →
      ∀ (u : Plane → ℂ) (M : ℝ), 0 ≤ M → ContDiff ℝ ∞ u →
      (∀ K : List (Fin 2), K.length ≤ I.length →
        eLpNorm (iterD e K u) p volume ≤ ENNReal.ofReal (M * r ^ (-(K.length : ℝ) / 2))) →
      eLpNorm (iterD e I fun y => B r y * u y) p volume ≤
        ENNReal.ofReal (C * M * r ^ (-β - (I.length : ℝ) / 2)) := by
  induction I using List.reverseRecOn with
  | nil =>
    intro β B hB
    obtain ⟨C, hC0, hC⟩ := hB.bound 0
    refine ⟨C, hC0, fun r hr u M hM hu h => ?_⟩
    have h0 := h [] le_rfl
    simp only [List.length_nil, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one,
      sub_zero] at h0 ⊢
    have hCr : 0 ≤ C * r ^ (-β) := mul_nonneg hC0 (Real.rpow_nonneg hr.le _)
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := C * r ^ (-β)) (g := u)
      ((hB.smooth r hr).continuous.mul hu.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_) p).trans ?_
    · change ‖B r x * u x‖ ≤ C * r ^ (-β) * ‖u x‖
      rw [norm_mul]
      have h1 := hC r hr [] le_rfl x
      simp only [List.length_nil, Nat.cast_zero, zero_div, sub_zero] at h1
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    · change eLpNorm u p volume ≤ ENNReal.ofReal M at h0
      refine (mul_le_mul_right h0 _).trans_eq ?_
      rw [← ENNReal.ofReal_mul hCr]
      congr 1
      ring
  | append_singleton I j ih =>
    intro β B hB
    obtain ⟨C1, h10, h1⟩ := ih (hB.deriv j)
    obtain ⟨C2, h20, h2⟩ := ih hB
    refine ⟨C1 + C2, add_nonneg h10 h20, fun r hr u M hM hu h => ?_⟩
    have hlen : ((I ++ [j]).length : ℝ) = I.length + 1 := by simp
    have hBs := hB.smooth r hr
    have hdu : ContDiff ℝ ∞ (iterD e [j] u) := contDiff_iterD hu _
    have hdB : ContDiff ℝ ∞ (iterD e [j] (B r)) := contDiff_iterD hBs _
    have hprod : iterD e [j] (fun y => B r y * u y) =
        fun y => iterD e [j] (B r) y * u y + B r y * iterD e [j] u y := by
      funext x
      change fderiv ℝ (fun y => B r y * u y) x (e j) =
        fderiv ℝ (B r) x (e j) * u x + B r x * fderiv ℝ u x (e j)
      rw [fderiv_fun_mul (hBs.differentiable (by simp) x) (hu.differentiable (by simp) x)]
      simp [mul_comm, add_comm]
    rw [iterD_append, hprod, iterD_fun_add (f := fun y => iterD e [j] (B r) y * u y)
      (g := fun y => B r y * iterD e [j] u y) (hdB.mul hu) (hBs.mul hdu)]
    have e1 := h1 r hr u M hM hu fun K hK => h K (by simp; omega)
    have e2 := h2 r hr (iterD e [j] u) (M * r ^ (-(1 / 2) : ℝ))
      (mul_nonneg hM (Real.rpow_nonneg hr.le _)) hdu fun K hK => by
        have := h (K ++ [j]) (by simpa using hK)
        rw [iterD_append] at this
        refine this.trans_eq ?_
        rw [mul_assoc, ← Real.rpow_add hr]
        congr 3
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
        ring
    refine (eLpNorm_add_le hp).trans ((add_le_add e1 e2).trans_eq ?_)
    have hx : (0 : ℝ) ≤ r ^ (-β - ((I ++ [j]).length : ℝ) / 2) := Real.rpow_nonneg hr.le _
    have a1 : r ^ (-(β + 1 / 2) - (I.length : ℝ) / 2) =
        r ^ (-β - ((I ++ [j]).length : ℝ) / 2) := by
      rw [hlen]; congr 1; ring
    have a2 : r ^ (-(1 / 2) : ℝ) * r ^ (-β - (I.length : ℝ) / 2) =
        r ^ (-β - ((I ++ [j]).length : ℝ) / 2) := by
      rw [← Real.rpow_add hr, hlen]; congr 1; ring
    have a3 : C2 * (M * r ^ (-(1 / 2) : ℝ)) * r ^ (-β - (I.length : ℝ) / 2) =
        C2 * M * r ^ (-β - ((I ++ [j]).length : ℝ) / 2) := by
      rw [← a2]; ring
    rw [a1, a3, ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg h10 hM) hx)
      (mul_nonneg (mul_nonneg h20 hM) hx)]
    congr 1
    ring

/-! ### The heat flow of the data -/

/-- The complex-valued heat flow `B_j(r) = e^{rΔ} a_j`. -/
@[expose] noncomputable def bheat (a : Fin 2 → Plane → ℝ) (j : Fin 2) (r : ℝ) : Plane → ℂ :=
  heat r fun y => (a j y : ℂ)

variable {a : Fin 2 → Plane → ℝ}

private lemma memLp_data (ha : ∀ k, MemLp (a k) 4 volume) (j : Fin 2) :
    MemLp (fun y => (a j y : ℂ)) 4 volume := (ha j).ofReal

private lemma four_ge : (1 : ℝ≥0∞) ≤ 4 := by norm_num

theorem bheat_eq (ha : ∀ k, MemLp (a k) 4 volume) (j : Fin 2) {r : ℝ} (hr : 0 < r)
    (x : Plane) : bheat a j r x = ((heat r (a j) x : ℝ) : ℂ) :=
  heat_clm (heatAdm_of_memLp four_ge (ha j)) Complex.ofRealCLM hr x

theorem coefB_bheat (ha : ∀ k, MemLp (a k) 4 volume) (j : Fin 2) :
    CoefB (1 / 4) (bheat a j) := by
  have hm := memLp_data ha j
  have hadm := heatAdm_of_memLp four_ge hm
  refine ⟨fun r hr => contDiff_heat hadm hr, fun n => ?_⟩
  have key : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r → ∀ K : List (Fin 2), K.length = k → ∀ x,
      ‖iterD e K (bheat a j r) x‖ ≤ C * r ^ (-(1 / 4) - (K.length : ℝ) / 2) := by
    intro k
    obtain ⟨C, hC⟩ := eLpNorm_iterD_heat_le (F := ℂ) k
    set N := eLpNorm (fun y => (a j y : ℂ)) 4 volume with hN
    refine ⟨C * N.toReal, mul_nonneg C.coe_nonneg ENNReal.toReal_nonneg, fun r hr K hK x => ?_⟩
    have h := hC K hK ⊤ 4 _ r four_ge le_top hm hr
    have hexp : -(((4 : ℝ≥0∞)⁻¹).toReal - ((⊤ : ℝ≥0∞)⁻¹).toReal) - (k : ℝ) / 2 =
        -(1 / 4) - (K.length : ℝ) / 2 := by
      rw [hK]
      simp
    rw [hexp, ← hN] at h
    have h2 := (eNorm_le_eLpNorm_top (contDiff_iterD_heat hadm K hr).continuous x).trans h
    have hR : 0 ≤ r ^ (-(1 / 4) - (K.length : ℝ) / 2) := Real.rpow_nonneg hr.le _
    have hNt : N ≠ ⊤ := hm.eLpNorm_ne_top
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal hNt,
      show (C : ℝ≥0∞) = ENNReal.ofReal (C : ℝ) by rw [ENNReal.ofReal_coe_nnreal],
      ← ENNReal.ofReal_mul C.coe_nonneg,
      ← ENNReal.ofReal_mul (mul_nonneg C.coe_nonneg hR)] at h2
    refine ((ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mul_nonneg C.coe_nonneg hR) ENNReal.toReal_nonneg)).1 h2).trans_eq ?_
    ring
  choose C hC0 hC using key
  refine ⟨∑ k ∈ Finset.range (n + 1), C k, Finset.sum_nonneg fun k _ => hC0 k,
    fun r hr K hK x => ?_⟩
  refine (hC _ r hr K rfl x).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr.le _))
  exact Finset.single_le_sum (f := C) (fun k _ => hC0 k) (Finset.mem_range.2 (by omega))

/-- `B_j²` has scaling `1/2`. -/
theorem coefB_bheat_sq (ha : ∀ k, MemLp (a k) 4 volume) (j : Fin 2) :
    CoefB (1 / 2) fun r y => bheat a j r y * bheat a j r y := by
  have hB := coefB_bheat ha j
  refine ⟨fun r hr => (hB.smooth r hr).mul (hB.smooth r hr), fun n => ?_⟩
  have key : ∀ I : List (Fin 2), ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 0 < r → ∀ x,
      ‖iterD e I (fun y => bheat a j r y * bheat a j r y) x‖ ≤
        C * r ^ (-(1 / 2) - (I.length : ℝ) / 2) := by
    intro I
    obtain ⟨C, hC0, hC⟩ := eLpNorm_iterD_coef_mul_le (p := ⊤) le_top I hB
    obtain ⟨D, hD0, hD⟩ := hB.bound I.length
    refine ⟨C * D, mul_nonneg hC0 hD0, fun r hr x => ?_⟩
    have h := hC r hr (bheat a j r) (D * r ^ (-(1 / 4) : ℝ))
      (mul_nonneg hD0 (Real.rpow_nonneg hr.le _)) (hB.smooth r hr) fun K hK => by
        rw [eLpNorm_exponent_top]
        · refine eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun y => ?_) |>.trans_eq rfl
          refine (hD r hr K hK y).trans_eq ?_
          rw [mul_assoc, ← Real.rpow_add hr]
          congr 2
          ring
        · exact (contDiff_iterD (hB.smooth r hr) K).continuous.aestronglyMeasurable
    have h2 := (eNorm_le_eLpNorm_top
      (contDiff_iterD ((hB.smooth r hr).mul (hB.smooth r hr)) I).continuous x).trans h
    rw [← ofReal_norm] at h2
    have h3 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC0
      (mul_nonneg hD0 (Real.rpow_nonneg hr.le _))) (Real.rpow_nonneg hr.le _))).1 h2
    refine h3.trans_eq ?_
    have : r ^ (-(1 / 4) : ℝ) * r ^ (-(1 / 4) - (I.length : ℝ) / 2) =
        r ^ (-(1 / 2) - (I.length : ℝ) / 2) := by
      rw [← Real.rpow_add hr]
      congr 1
      ring
    rw [← this]
    ring
  choose C hC0 hC using key
  refine ⟨∑ k ∈ Finset.range (n + 1), ∑ J : Fin k → Fin 2, C (List.ofFn J),
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun J _ => hC0 _, fun r hr K hK x => ?_⟩
  refine (hC K r hr x).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr.le _))
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun k => ∑ J : Fin k → Fin 2, C (List.ofFn J))
    (fun k _ => Finset.sum_nonneg fun J _ => hC0 _) (Finset.mem_range.2 (Nat.lt_succ_of_le hK)))
  have := Finset.single_le_sum (f := fun J : Fin K.length → Fin 2 => C (List.ofFn J))
    (fun J _ => hC0 _) (Finset.mem_univ K.get)
  simpa only [List.ofFn_get] using this

/-- The heat flow of divergence free data is divergence free. -/
theorem sum_iterD_bheat_eq_zero (ha : ∀ k, MemLp (a k) 4 volume) (hdiv : HasWeakDiv a 0)
    {r : ℝ} (hr : 0 < r) (x : Plane) : ∑ j, iterD e [j] (bheat a j r) x = 0 := by
  have hadm : ∀ j, HeatAdm (fun y => (a j y : ℂ)) := fun j =>
    heatAdm_of_memLp four_ge (memLp_data ha j)
  have hadmR : ∀ j, HeatAdm (a j) := fun j => heatAdm_of_memLp four_ge (ha j)
  have h1 : ∀ j, iterD e [j] (bheat a j r) x =
      ((∫ y, dHeatKernel j r (x - y) * a j y : ℝ) : ℂ) := by
    intro j
    change fderiv ℝ (heat r fun y => (a j y : ℂ)) x (e j) = _
    rw [fderiv_heat_apply (hadm j) hr, dheat, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [Complex.real_smul]
  rw [Finset.sum_congr rfl fun j _ => h1 j, ← Complex.ofReal_sum, Complex.ofReal_eq_zero]
  -- test the weak divergence against cut-offs of `y ↦ G_r(x - y)`
  set ψ : ℕ → Plane → ℝ := fun n y => cutoffFn n y * heatKernel r (x - y) with hψ
  obtain ⟨Cc, hCc0, hCc⟩ := exists_norm_fderiv_cutoffFn_le
  have hψs : ∀ n, ContDiff ℝ ∞ (ψ n) := fun n =>
    (cutoffFn_contDiff n).mul ((contDiff_heatKernel r).comp (contDiff_const.sub contDiff_id))
  have hψc : ∀ n, HasCompactSupport (ψ n) := fun n =>
    (cutoffFn_hasCompactSupport n).mul_right
  have hψd : ∀ n y j, fderiv ℝ (ψ n) y (e j)
      = cutoffFn n y * (-dHeatKernel j r (x - y))
        + fderiv ℝ (cutoffFn n) y (e j) * heatKernel r (x - y) := by
    intro n y j
    have h1 : HasFDerivAt (fun y => heatKernel r (x - y))
        ((fderiv ℝ (heatKernel r) (x - y)).comp (-ContinuousLinearMap.id ℝ Plane)) y :=
      ((((contDiff_heatKernel r).differentiable (n := ∞) (by simp)) (x - y)).hasFDerivAt).comp y
        ((hasFDerivAt_id y).const_sub x)
    have h2 := ((((cutoffFn_contDiff n).differentiable (by simp)) y).hasFDerivAt).mul h1
    rw [show ψ n = cutoffFn n * fun y => heatKernel r (x - y) from rfl, h2.fderiv]
    simp [fderiv_heatKernel hr]
    ring
  have hev : ∀ y : Plane, ∀ᶠ n : ℕ in atTop, ∀ j,
      fderiv ℝ (ψ n) y (e j) = -dHeatKernel j r (x - y) := by
    intro y
    obtain ⟨n0, hn0⟩ := exists_nat_gt ‖y‖
    filter_upwards [eventually_ge_atTop n0] with n hn j
    have hy : ‖y‖ < (n : ℝ) + 1 := by
      have : (n0 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h1 : cutoffFn n y = 1 := cutoffFn_eq_one hy.le
    have h2 : fderiv ℝ (cutoffFn n) y = 0 := by
      have : cutoffFn n =ᶠ[𝓝 y] fun _ => 1 := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
        exact cutoffFn_eq_one (le_of_lt hz)
      rw [this.fderiv_eq]; simp
    rw [hψd, h1, h2]; simp
  set D : ℕ → Plane → ℝ := fun n y =>
    fderiv ℝ (ψ n) y (e 0) * a 0 y + fderiv ℝ (ψ n) y (e 1) * a 1 y with hD
  have hzero : ∀ n, ∫ y, D n y = 0 := by
    intro n
    have := hdiv.2 (ψ n) (hψs n) (hψc n)
    simpa only [Pi.zero_apply, mul_zero, integral_zero, neg_zero] using this
  have hG : ∀ j, Integrable fun y => heatKernel r (x - y) * a j y := fun j => by
    simpa only [smul_eq_mul] using integrable_heatKernel_smul (hadmR j) hr x
  have hdG : ∀ j, Integrable fun y => dHeatKernel j r (x - y) * a j y := fun j => by
    simpa only [smul_eq_mul] using integrable_dHeatKernel_smul (hadmR j) j hr x
  have hlim : Tendsto (fun n => ∫ y, D n y) atTop
      (𝓝 (∫ y, ∑ j, (-dHeatKernel j r (x - y)) * a j y)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y => ∑ j, (‖dHeatKernel j r (x - y) * a j y‖ +
        Cc * ‖heatKernel r (x - y) * a j y‖)) (fun n => ?_)
      (integrable_finsetSum _ fun j _ => (hdG j).norm.add ((hG j).norm.const_mul _))
      (fun n => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
    · have hc : ∀ j, Continuous fun y => fderiv ℝ (ψ n) y (e j) := fun j =>
        ((hψs n).continuous_fderiv (by simp)).clm_apply continuous_const
      exact ((hc 0).aestronglyMeasurable.mul (ha 0).aestronglyMeasurable).add
        ((hc 1).aestronglyMeasurable.mul (ha 1).aestronglyMeasurable)
    · have hb : ∀ j, ‖fderiv ℝ (ψ n) y (e j) * a j y‖ ≤
          ‖dHeatKernel j r (x - y) * a j y‖ + Cc * ‖heatKernel r (x - y) * a j y‖ := by
        intro j
        rw [hψd, add_mul]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [mul_assoc, norm_mul, Real.norm_of_nonneg (cutoffFn_nonneg n y), neg_mul, norm_neg]
          exact mul_le_of_le_one_left (norm_nonneg _) (cutoffFn_le_one n y)
        · rw [mul_assoc, norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have h1 := (fderiv ℝ (cutoffFn n) y).le_opNorm (e j)
          have he : ‖e j‖ = 1 := by simp [e]
          rw [he, mul_one] at h1
          refine h1.trans ((hCc n y).trans ?_)
          exact div_le_self hCc0 (by
            have := Nat.cast_nonneg (α := ℝ) n
            linarith)
      rw [Fin.sum_univ_two]
      exact (norm_add_le _ _).trans (add_le_add (hb 0) (hb 1))
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev y] with n hn
      simp only [hD, hn, Fin.sum_univ_two]
  have hL : ∫ y, ∑ j, (-dHeatKernel j r (x - y)) * a j y = 0 :=
    tendsto_nhds_unique hlim (by simp only [hzero]; exact tendsto_const_nhds)
  have hint : ∀ j ∈ Finset.univ, Integrable fun y => (-dHeatKernel j r (x - y)) * a j y :=
    fun j _ => by simpa only [neg_mul] using (hdG j).fun_neg
  rw [integral_finsetSum _ hint] at hL
  simp only [neg_mul, integral_neg, Finset.sum_neg_distrib, neg_eq_zero] at hL
  exact hL

/-! ### The source -/

/-- The slices of `picardSource (heatConn a) U` in divergence form. -/
@[expose] noncomputable def srcSlice (a : Fin 2 → Plane → ℝ) (r : ℝ) (u : Plane → ℂ)
    (y : Plane) : ℂ :=
  ∑ j, (-(2 * Complex.I) * iterD e [j] (fun y => bheat a j r y * u y) y +
    -(bheat a j r y * bheat a j r y * u y))

theorem heatConn_apply_ex (a : Fin 2 → Plane → ℝ) (z : HPlane) (j : Fin 2) :
    heatConn a z (ex j) = heat z.1 (a j) z.2 := by
  fin_cases j <;> simp [heatConn, ex, e, Fin.sum_univ_two]

theorem picardSource_eq_srcSlice (ha : ∀ k, MemLp (a k) 4 volume) (hdiv : HasWeakDiv a 0)
    {S : ℝ} {U : HPlane → ℂ} (hU : ContDiffOn ℝ ∞ U (slab S)) {r : ℝ} (hr : r ∈ Ioo 0 S)
    (y : Plane) :
    picardSource (heatConn a) U (r, y) = srcSlice a r (fun y => U (r, y)) y := by
  set u : Plane → ℂ := fun y => U (r, y) with hu
  have hus : ContDiff ℝ ∞ u :=
    hU.comp_contDiff (contDiff_prodMk_right r) fun y => ⟨hr, mem_univ _⟩
  have hB : ∀ j, ContDiff ℝ ∞ (bheat a j r) := fun j => (coefB_bheat ha j).smooth r hr.1
  have hdU : ∀ j, fderiv ℝ U (r, y) (ex j) = iterD e [j] u y := by
    intro j
    exact iterD_slice hU hr [j] y
  have hprod : ∀ j, iterD e [j] (fun y => bheat a j r y * u y) y =
      iterD e [j] (bheat a j r) y * u y + bheat a j r y * iterD e [j] u y := by
    intro j
    change fderiv ℝ (fun y => bheat a j r y * u y) y (e j) =
      fderiv ℝ (bheat a j r) y (e j) * u y + bheat a j r y * fderiv ℝ u y (e j)
    rw [fderiv_fun_mul ((hB j).differentiable (by simp) y) (hus.differentiable (by simp) y)]
    simp [mul_comm, add_comm]
  have h0 := sum_iterD_bheat_eq_zero ha hdiv hr.1 y
  have hb : ∀ j, ((heatConn a (r, y) (ex j) : ℝ) : ℂ) = bheat a j r y := fun j => by
    rw [heatConn_apply_ex, bheat_eq ha j hr.1]
  unfold picardSource srcSlice
  simp only [Complex.ofReal_pow, hb, hdU, hprod, Fin.sum_univ_two] at h0 ⊢
  simp only [hu]
  linear_combination (2 * Complex.I * U (r, y)) * h0

private lemma contDiff_flux (ha : ∀ k, MemLp (a k) 4 volume) {r : ℝ} (hr : 0 < r)
    {u : Plane → ℂ} (hu : ContDiff ℝ ∞ u) (j : Fin 2) :
    ContDiff ℝ ∞ (fun y => bheat a j r y * u y) ∧
      ContDiff ℝ ∞ (fun y => bheat a j r y * bheat a j r y * u y) := by
  have hB := (coefB_bheat ha j).smooth r hr
  exact ⟨hB.mul hu, (hB.mul hB).mul hu⟩

theorem contDiff_srcSlice (ha : ∀ k, MemLp (a k) 4 volume) {r : ℝ} (hr : 0 < r)
    {u : Plane → ℂ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (srcSlice a r u) := by
  refine ContDiff.sum fun j _ => ?_
  obtain ⟨h1, h2⟩ := contDiff_flux ha hr hu j
  exact (contDiff_const.mul (contDiff_iterD h1 [j])).add h2.neg

/-- The words of the source, split over the flux and the potential terms. -/
theorem iterD_srcSlice (ha : ∀ k, MemLp (a k) 4 volume) {r : ℝ} (hr : 0 < r)
    {u : Plane → ℂ} (hu : ContDiff ℝ ∞ u) (J : List (Fin 2)) :
    iterD e J (srcSlice a r u) = fun y =>
      ∑ j, (-(2 * Complex.I) * iterD e (J ++ [j]) (fun y => bheat a j r y * u y) y +
        -iterD e J (fun y => bheat a j r y * bheat a j r y * u y) y) := by
  set f : Fin 2 → Plane → ℂ := fun j y => bheat a j r y * u y with hf
  set g : Fin 2 → Plane → ℂ := fun j y => bheat a j r y * bheat a j r y * u y with hg
  have hfs : ∀ j, ContDiff ℝ ∞ (f j) := fun j => (contDiff_flux ha hr hu j).1
  have hgs : ∀ j, ContDiff ℝ ∞ (g j) := fun j => (contDiff_flux ha hr hu j).2
  have hsl : iterD e J (srcSlice a r u) = fun y =>
      ∑ j, (-(2 * Complex.I) * iterD e (J ++ [j]) (f j) y + -iterD e J (g j) y) := by
    have hmul : ∀ (c : ℂ) (w : Plane → ℂ), ContDiff ℝ ∞ w → ∀ J : List (Fin 2),
        iterD e J (fun y => c * w y) = fun y => c * iterD e J w y := by
      intro c w hw J
      induction J with
      | nil => rfl
      | cons j J ih =>
        funext y
        change fderiv ℝ (iterD e J fun y => c * w y) y (e j) =
          c * fderiv ℝ (iterD e J w) y (e j)
        rw [ih, fderiv_const_mul ((contDiff_iterD hw J).differentiable (by simp) y)]
        rfl
    have h1 : ∀ j, ContDiff ℝ ∞ fun y => -(2 * Complex.I) * iterD e [j] (f j) y := fun j =>
      contDiff_const.mul (contDiff_iterD (hfs j) [j])
    have h2 : ∀ j, ContDiff ℝ ∞ fun y => (-1 : ℂ) * g j y := fun j =>
      contDiff_const.mul (hgs j)
    have h0 : srcSlice a r u = fun y =>
        (-(2 * Complex.I) * iterD e [0] (f 0) y + (-1) * g 0 y) +
          (-(2 * Complex.I) * iterD e [1] (f 1) y + (-1) * g 1 y) := by
      funext y
      simp only [srcSlice, Fin.sum_univ_two, neg_one_mul, hf, hg]
    have e1 : ∀ j, iterD e J (fun y => -(2 * Complex.I) * iterD e [j] (f j) y + (-1) * g j y) =
        fun y => -(2 * Complex.I) * iterD e (J ++ [j]) (f j) y + -iterD e J (g j) y := by
      intro j
      rw [iterD_fun_add (h1 j) (h2 j), hmul _ _ (contDiff_iterD (hfs j) [j]),
        hmul _ _ (hgs j)]
      simp only [iterD_append, neg_one_mul]
    rw [h0, iterD_fun_add (f := fun y => -(2 * Complex.I) * iterD e [0] (f 0) y + (-1) * g 0 y)
      (g := fun y => -(2 * Complex.I) * iterD e [1] (f 1) y + (-1) * g 1 y)
      ((h1 0).add (h2 0)) ((h1 1).add (h2 1)), e1 0, e1 1]
    simp only [Fin.sum_univ_two]
  exact hsl

/-- The words of `e^{tΔ}` applied to the source, split over the flux and the potential terms. -/
theorem iterD_heat_srcSlice (ha : ∀ k, MemLp (a k) 4 volume) {r : ℝ} (hr : 0 < r)
    {u : Plane → ℂ} (hu : ContDiff ℝ ∞ u)
    (hb1 : ∀ (j : Fin 2) (J : List (Fin 2)), ∃ K : ℝ, ∀ y,
      ‖iterD e J (fun y => bheat a j r y * u y) y‖ ≤ K)
    (hb2 : ∀ (j : Fin 2) (J : List (Fin 2)), ∃ K : ℝ, ∀ y,
      ‖iterD e J (fun y => bheat a j r y * bheat a j r y * u y) y‖ ≤ K)
    {t : ℝ} (ht : 0 < t) (J : List (Fin 2)) (x : Plane) :
    heat t (iterD e J (srcSlice a r u)) x =
      ∑ j, (-(2 * Complex.I) * heat t (iterD e (J ++ [j]) fun y => bheat a j r y * u y) x +
        -heat t (iterD e J fun y => bheat a j r y * bheat a j r y * u y) x) := by
  set f : Fin 2 → Plane → ℂ := fun j y => bheat a j r y * u y with hf
  set g : Fin 2 → Plane → ℂ := fun j y => bheat a j r y * bheat a j r y * u y with hg
  have hfs : ∀ j, ContDiff ℝ ∞ (f j) := fun j => (contDiff_flux ha hr hu j).1
  have hgs : ∀ j, ContDiff ℝ ∞ (g j) := fun j => (contDiff_flux ha hr hu j).2
  have hsl := iterD_srcSlice ha hr hu J
  have hadm1 : ∀ j, HeatAdm (iterD e (J ++ [j]) (f j)) := fun j => by
    obtain ⟨K, hK⟩ := hb1 j (J ++ [j])
    exact heatAdm_of_bound (contDiff_iterD (hfs j) _).continuous.aestronglyMeasurable
      (Eventually.of_forall hK)
  have hadm2 : ∀ j, HeatAdm (iterD e J (g j)) := fun j => by
    obtain ⟨K, hK⟩ := hb2 j J
    exact heatAdm_of_bound (contDiff_iterD (hgs j) _).continuous.aestronglyMeasurable
      (Eventually.of_forall hK)
  have hi1 : ∀ j, Integrable fun y => heatKernel t (x - y) • iterD e (J ++ [j]) (f j) y :=
    fun j => integrable_heatKernel_smul (hadm1 j) ht x
  have hi2 : ∀ j, Integrable fun y => heatKernel t (x - y) • iterD e J (g j) y :=
    fun j => integrable_heatKernel_smul (hadm2 j) ht x
  have hsm : ∀ (c : ℂ) (w : Plane → ℂ), heat t (fun y => c * w y) x = c * heat t w x :=
    fun c w => heat_smul (𝕜 := ℂ) c w t x
  have hi : ∀ j, Integrable fun y => heatKernel t (x - y) •
      (-(2 * Complex.I) * iterD e (J ++ [j]) (f j) y + -iterD e J (g j) y) := by
    intro j
    refine (((hi1 j).const_mul (-(2 * Complex.I))).add (hi2 j).neg).congr
      (Eventually.of_forall fun y => ?_)
    simp only [Pi.add_apply, Pi.neg_apply, Complex.real_smul]
    ring
  rw [hsl, heat]
  simp only [Finset.smul_sum]
  rw [integral_finsetSum _ fun j _ => hi j]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h3 : ∫ y, heatKernel t (x - y) •
      (-(2 * Complex.I) * iterD e (J ++ [j]) (f j) y + -iterD e J (g j) y) =
      (∫ y, -(2 * Complex.I) * (heatKernel t (x - y) • iterD e (J ++ [j]) (f j) y)) +
        ∫ y, -(heatKernel t (x - y) • iterD e J (g j) y) := by
    rw [← integral_add ((hi1 j).const_mul _) (hi2 j).fun_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [Complex.real_smul]
    ring
  rw [h3, integral_const_mul, integral_neg]
  rfl

end Magnetic
