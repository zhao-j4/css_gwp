module

public import css_gwp.Caloric.FrequencyEnvelope.Fields
public import css_gwp.Caloric.MetricDefs
import css_gwp.Caloric.SmoothExt
import css_gwp.Caloric.Evolution
import css_gwp.Caloric.GradientSmoothing
import css_gwp.Magnetic.MagneticFieldSmoothing
import css_gwp.Magnetic.Covariant.Iterated

/-!
# The components `s^{1/2} 𝐃_J φ(s)` of the energy profile

Smoothing bounds for `s^{1/2} 𝐃_J φ(s)`, `|J| = 2`, and the equation for their `s`-derivative.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

namespace FreqEnv

/-- `s^{1/2} 𝐃_J φ`, `|J| = 2`. -/
@[expose] noncomputable def pU (A : HConn) (φ : HPlane → ℂ) (J : Fin 2 → Fin 2) : HPlane → ℂ :=
  wt (iterCovD A ex (List.ofFn J) φ)

variable {S T : ℝ} {X : FEConfig} {A : HConn} {φ : HPlane → ℂ}

theorem contDiffOn_word (h : IsCaloricFlow T X A φ) (K : List (Fin 2)) :
    ContDiffOn ℝ ∞ (iterCovD A ex K φ) (slab T) :=
  contDiffOn_iterCovD (isOpen_slab T) h.ym.smooth h.smooth ex K

theorem contDiffOn_pU (h : IsCaloricFlow T X A φ) (J : Fin 2 → Fin 2) :
    ContDiffOn ℝ ∞ (pU A φ J) (slab T) :=
  contDiffOn_wt (contDiffOn_word h _)

theorem sum_eLpNorm_pU {s : ℝ} (hs : 0 < s) :
    ∑ J, eLpNorm (fun x : Plane => pU A φ J (s, x)) 2 volume =
      parNorm A (-(1 / 2)) 2 2 φ s := by
  have he : (-(1 / 2) + ((2 : ℕ) : ℝ) / 2) = (1 / 2 : ℝ) := by norm_num
  rw [parNorm, he, Finset.mul_sum]
  exact Finset.sum_congr rfl fun J _ => eLpNorm_wt _ hs.le

/-- Each word of length `n` is bounded by the sum over all words. -/
theorem word_le_parNorm {n : ℕ} (K : List (Fin 2)) (hK : K.length = n) (s : ℝ) :
    ENNReal.ofReal (s ^ (-(1 / 2) + (n : ℝ) / 2)) *
        eLpNorm (fun x : Plane => iterCovD A ex K φ (s, x)) 2 volume ≤
      parNorm A (-(1 / 2)) n 2 φ s := by
  subst hK
  refine mul_le_mul' le_rfl (le_of_eq_of_le ?_ (Finset.single_le_sum
    (f := fun J : Fin K.length → Fin 2 =>
      eLpNorm (fun x : Plane => iterCovD A ex (List.ofFn J) φ (s, x)) 2 volume)
    (fun _ _ => zero_le) (Finset.mem_univ K.get)))
  simp only [List.ofFn_get]

theorem word_diff_le_parNormDiff {A' : HConn} {φ' : HPlane → ℂ} {n : ℕ} (K : List (Fin 2))
    (hK : K.length = n) (s : ℝ) :
    ENNReal.ofReal (s ^ (-(1 / 2) + (n : ℝ) / 2)) *
        eLpNorm (fun x : Plane => iterCovD A ex K φ (s, x) - iterCovD A' ex K φ' (s, x))
          2 volume ≤
      parNormDiff A A' (-(1 / 2)) n 2 φ φ' s := by
  subst hK
  refine mul_le_mul' le_rfl (le_of_eq_of_le ?_ (Finset.single_le_sum
    (f := fun J : Fin K.length → Fin 2 => eLpNorm (fun x : Plane =>
      iterCovD A ex (List.ofFn J) φ (s, x) - iterCovD A' ex (List.ofFn J) φ' (s, x)) 2 volume)
    (fun _ _ => zero_le) (Finset.mem_univ K.get)))
  simp only [List.ofFn_get]

/-! ### The source term -/

/-- The fields in the source of the equation for `𝐃_a 𝐃_b φ`. -/
@[expose] noncomputable def srcU (A : HConn) (φ : HPlane → ℂ) (s : ℝ) (a b : Fin 2)
    (i : Fin 2 × Fin 3) (x : Plane) : ℂ :=
  iterCovD A ex (if i.2 = 0 then [i.1, b] else if i.2 = 1 then [a, i.1] else [i.1]) φ (s, x)

/-- The coefficients in the source of the equation for `𝐃_a 𝐃_b φ`. -/
@[expose] noncomputable def srcC (s : ℝ) (F₀ : Plane → ℝ) (a b : Fin 2) (i : Fin 2 × Fin 3)
    (x : Plane) : ℝ :=
  if i.2 = 0 then κ a i.1 * heat s F₀ x else if i.2 = 1 then κ b i.1 * heat s F₀ x
  else κ b i.1 * fderiv ℝ (heat s F₀) x (e a)

theorem continuous_srcC {F₀ : Plane → ℝ} (hF : MemLp F₀ 2 volume) {s : ℝ} (hs : 0 < s)
    (a b : Fin 2) (i : Fin 2 × Fin 3) : Continuous (srcC s F₀ a b i) := by
  have hadm := Heat.heatAdm_of_memLp one_le_two hF
  have h1 := Heat.continuous_heat hadm hs
  have h2 : Continuous fun x => fderiv ℝ (heat s F₀) x (e a) :=
    ((Heat.contDiff_heat hadm hs).continuous_fderiv (by simp)).clm_apply continuous_const
  unfold srcC
  split_ifs
  exacts [continuous_const.mul h1, continuous_const.mul h1, continuous_const.mul h2]

theorem srcC_sub {F₀ F₁ : Plane → ℝ} (hF : MemLp F₀ 2 volume) (hF' : MemLp F₁ 2 volume) {s : ℝ}
    (hs : 0 < s) (a b : Fin 2) (i : Fin 2 × Fin 3) (x : Plane) :
    srcC s (F₀ - F₁) a b i x = srcC s F₀ a b i x - srcC s F₁ a b i x := by
  have hA := Heat.heatAdm_of_memLp one_le_two hF
  have hA' := Heat.heatAdm_of_memLp one_le_two hF'
  have h : heat s (F₀ - F₁) = heat s F₀ - heat s F₁ := funext fun y => Heat.heat_sub hA hA' hs y
  unfold srcC
  rw [h, fderiv_sub ((Heat.differentiable_heat hA hs) x) ((Heat.differentiable_heat hA' hs) x),
    _root_.sub_apply, Pi.sub_apply]
  split_ifs <;> ring

/-- The `s`-derivative of `𝐃_a 𝐃_b φ` in caloric gauge. -/
theorem fderiv_es_word (h : IsCaloricFlow T X A φ) {s : ℝ} (hs : s ∈ Ioo 0 T) (x : Plane)
    (a b : Fin 2) :
    fderiv ℝ (iterCovD A ex [a, b] φ) (s, x) es =
      (∑ l, iterCovD A ex [l, l, a, b] φ (s, x)) +
        -2 * Complex.I * ∑ i, (srcC s X.F a b i x : ℂ) * srcU A φ s a b i x := by
  have hz : ((s, x) : HPlane) ∈ slab T := mem_slab.2 hs
  have hF₀ : MemLp X.F 2 volume := (X.memLp_da 0 1).sub (X.memLp_da 1 0)
  have hF : ∀ y : Plane, magField A (s, y) = heat s X.F y := fun y =>
    magField_eq_heat h.ym h.mag hF₀ hs y
  have hcurv : ∀ a' l : Fin 2, curv A (ex a') (ex l) (s, x) = κ a' l * heat s X.F x := by
    intro a' l
    rw [curv_eq_κ]
    exact congrArg _ (hF x)
  have hdcurv : ∀ l : Fin 2, fderiv ℝ (curv A (ex b) (ex l)) (s, x) (ex a) =
      κ b l * fderiv ℝ (heat s X.F) x (e a) := by
    intro l
    have hsm : ContDiffOn ℝ ∞ (curv A (ex b) (ex l)) (slab T) :=
      contDiffOn_curv (isOpen_slab T) h.ym.smooth _ _
    have hd : DifferentiableAt ℝ (curv A (ex b) (ex l)) (s, x) :=
      (hsm.contDiffAt ((isOpen_slab T).mem_nhds hz)).differentiableAt (by simp)
    have hsl : (fun y : Plane => curv A (ex b) (ex l) (s, y)) =
        fun y => κ b l * heat s X.F y := by
      funext y
      rw [curv_eq_κ]
      exact congrArg _ (hF y)
    have h1 := fderiv_slice hd (e a)
    rw [hsl, fderiv_const_mul ((Heat.differentiable_heat
      (Heat.heatAdm_of_memLp one_le_two hF₀) hs.1) x)] at h1
    exact h1.symm
  have h1 := parOp_covD_covD h.ym h.smooth h.eq hz a b
  have h2 : covD A es (covD A (ex a) (covD A (ex b) φ)) (s, x) =
      fderiv ℝ (iterCovD A ex [a, b] φ) (s, x) es := by
    have hA : A (s, x) es = 0 := h.caloric _ hz
    rw [covD, hA]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
    rfl
  rw [parOp, h2, sub_eq_iff_eq_add] at h1
  rw [h1, add_comm]
  congr 1
  rw [Fintype.sum_prod_type]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  rw [Fin.sum_univ_three, hcurv, hcurv, hdcurv]
  rfl

/-- `s^{3/2}` times the source is bounded by `‖s^{1/2} F̄‖` times lower order norms of `φ`. -/
theorem srcNorm_le {F₀ : Plane → ℝ} (hF : MemLp F₀ 2 volume) {s : ℝ} (hs : 0 < s) (a b : Fin 2)
    (U : Fin 2 × Fin 3 → Plane → ℂ) (P Q : ℝ≥0∞)
    (h0 : ∀ l, eLpNorm (U (l, 0)) 2 volume ≤ P) (h1 : ∀ l, eLpNorm (U (l, 1)) 2 volume ≤ P)
    (h2 : ∑ l, eLpNorm (U (l, 2)) 2 volume ≤ Q) :
    ENNReal.ofReal (s ^ (3 / 2 : ℝ)) *
        eLpNorm (fun x => -2 * Complex.I * ∑ i, (srcC s F₀ a b i x : ℂ) * U i x) 2 volume ≤
      8 * (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * eLpNorm F₀ 2 volume) *
          (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * P) +
        4 * (ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * eLpNorm F₀ 2 volume) * Q := by
  set N := eLpNorm F₀ 2 volume with hN
  set α0 := ENNReal.ofReal (s ^ (-(1 / 2) : ℝ)) * N with hα0
  set α2 := ENNReal.ofReal (2 * s ^ (-1 : ℝ)) * N with hα2
  have hbound : ∀ i : Fin 2 × Fin 3, eLpNorm (srcC s F₀ a b i) ⊤ volume ≤
      if i.2 = 2 then α2 else α0 := by
    rintro ⟨l, k⟩
    have hκ : ∀ (a' : Fin 2) (g : Plane → ℝ),
        eLpNorm (fun x => κ a' l * g x) ⊤ volume ≤ eLpNorm g ⊤ volume := by
      intro a' g
      have he : (fun x => κ a' l * g x) = κ a' l • g := rfl
      rw [he, eLpNorm_const_smul]
      refine mul_le_of_le_one_left' ?_
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_one.2 (abs_κ_le _ _)
    have hb := heat_F_bounds hF hs a
    fin_cases k
    · exact (hκ a _).trans hb.1
    · exact (hκ b _).trans hb.1
    · exact (hκ b _).trans hb.2
  have h := eLpNorm_source_le (srcC s F₀ a b) U _ (continuous_srcC hF hs a b) hbound
  have hsum : (∑ i : Fin 2 × Fin 3, (if i.2 = 2 then α2 else α0) * eLpNorm (U i) 2 volume) ≤
      α0 * (4 * P) + α2 * Q := by
    rw [Fintype.sum_prod_type]
    have hl : ∀ l : Fin 2, (∑ k : Fin 3, (if (l, k).2 = 2 then α2 else α0) *
        eLpNorm (U (l, k)) 2 volume) ≤ α0 * (2 * P) + α2 * eLpNorm (U (l, 2)) 2 volume := by
      intro l
      rw [Fin.sum_univ_three, two_mul, mul_add]
      refine add_le_add (add_le_add ?_ ?_) le_rfl
      · exact mul_le_mul' le_rfl (h0 l)
      · exact mul_le_mul' le_rfl (h1 l)
    refine (Finset.sum_le_sum fun l _ => hl l).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add (le_of_eq ?_) ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul' le_rfl h2))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, two_nsmul]
    ring
  set w := ENNReal.ofReal (s ^ (1 / 2 : ℝ)) with hw
  have h32 : ENNReal.ofReal (s ^ (3 / 2 : ℝ)) = w * w * w := by
    rw [hw, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← Real.rpow_add hs,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← Real.rpow_add hs]
    norm_num
  have e0 : w * ENNReal.ofReal (s ^ (-(1 / 2) : ℝ)) = 1 := by
    rw [hw, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← Real.rpow_add hs]
    norm_num
  have e2 : w * w * ENNReal.ofReal (2 * s ^ (-1 : ℝ)) = 2 := by
    rw [hw, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← Real.rpow_add hs,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), mul_left_comm, ← Real.rpow_add hs]
    norm_num
  refine (mul_le_mul' le_rfl (h.trans (mul_le_mul' le_rfl hsum))).trans (le_of_eq ?_)
  rw [h32, hα0, hα2]
  calc w * w * w * (2 * (ENNReal.ofReal (s ^ (-(1 / 2) : ℝ)) * N * (4 * P) +
        ENNReal.ofReal (2 * s ^ (-1 : ℝ)) * N * Q))
      = 8 * (w * ENNReal.ofReal (s ^ (-(1 / 2) : ℝ))) * (w * N) * (w * P) +
          2 * (w * w * ENNReal.ofReal (2 * s ^ (-1 : ℝ))) * (w * N) * Q := by ring
    _ = 8 * (w * N) * (w * P) + 4 * (w * N) * Q := by
        rw [e0, e2]
        ring

/-! ### Smoothing bounds -/

/-- The smoothing bounds for `𝐃^{(2)} φ`, `𝐃^{(4)} φ` and `𝐃 φ` on `(0, S)`. -/
theorem phi_smoothing : ∃ C : ℝ≥0, ∀ (lam S : ℝ) (X : FEConfig) (A : HConn) (φ : HPlane → ℂ),
    0 < lam → IsSmoothExt lam S X A φ →
    (∀ s ∈ Ioc 0 S, parNorm A (-(1 / 2)) 2 2 φ s ≤
      C * (4 * ∑ j, eLpNorm (X.Dφ j) 2 volume)) ∧
    scaleNorm (Ioo 0 S) 2 (parNorm A (-(1 / 2)) 2 2 φ) ≤
      C * ∑ j, eLpNorm (X.Dφ j) 2 volume ∧
    scaleNorm (Ioo 0 S) 2 (parNorm A (-(1 / 2)) 4 2 φ) ≤
      C * ∑ j, eLpNorm (X.Dφ j) 2 volume ∧
    (∀ s ∈ Ioo 0 S, ∑ j, eLpNorm (fun x : Plane => covD A (ex j) φ (s, x)) 2 volume ≤
      C * ∑ j, eLpNorm (X.Dφ j) 2 volume) := by
  obtain ⟨C0, h0⟩ := covD_smoothing 0
  obtain ⟨C1, h1⟩ := covD_smoothing 1
  obtain ⟨C2, h2⟩ := covD_smoothing 2
  refine ⟨C0 + C1 + C2, fun lam S X A φ hlam h => ?_⟩
  obtain ⟨hS, _, hF, _, _⟩ := h.basic hlam
  have hfl := h.toFlow
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD
  have he : (-(((2 : ℝ≥0∞))⁻¹).toReal) = (-(1 / 2) : ℝ) := by norm_num
  have H0 := h0 S X A φ 2 hS hfl hF le_rfl
  have H1 := h1 S X A φ 2 hS hfl hF le_rfl
  have H2 := h2 S X A φ 2 hS hfl hF le_rfl
  rw [he] at H0 H1 H2
  have hC0 : (C0 : ℝ≥0∞) * D ≤ ((C0 + C1 + C2 : ℝ≥0) : ℝ≥0∞) * D :=
    mul_le_mul' (ENNReal.coe_le_coe.2 (le_self_add.trans le_self_add)) le_rfl
  have hC1 : (C1 : ℝ≥0∞) * D ≤ ((C0 + C1 + C2 : ℝ≥0) : ℝ≥0∞) * D :=
    mul_le_mul' (ENNReal.coe_le_coe.2 (le_add_self.trans le_self_add)) le_rfl
  have hC2 : (C2 : ℝ≥0∞) * D ≤ ((C0 + C1 + C2 : ℝ≥0) : ℝ≥0∞) * D :=
    mul_le_mul' (ENNReal.coe_le_coe.2 le_add_self) le_rfl
  have Hsup : ∀ s ∈ Ioo 0 S, parNorm A (-(1 / 2)) 2 2 φ s ≤
      ((C0 + C1 + C2 : ℝ≥0) : ℝ≥0∞) * D := fun s hs =>
    (le_iSup₂ (f := fun r (_ : r ∈ Ioo 0 S) => parNorm A (-(1 / 2)) 2 2 φ r) s hs).trans
      ((le_self_add.trans H1).trans hC1)
  refine ⟨fun s hs => ?_, (le_add_self.trans H0).trans hC0, (le_add_self.trans H2).trans hC2,
    fun s hs => ?_⟩
  · obtain ⟨T, hT, hflT⟩ := h.flow
    have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_lt hT⟩
    set M := ((C0 + C1 + C2 : ℝ≥0) : ℝ≥0∞) * D with hM
    have hJ : ∀ J : Fin 2 → Fin 2, ∀ r ∈ Ioc 0 S,
        eLpNorm (fun x : Plane => pU A φ J (r, x)) 2 volume ≤ M := by
      intro J
      have hIoo : ∀ r ∈ Ioo 0 S, eLpNorm (fun x : Plane => pU A φ J (r, x)) 2 volume ≤ M := by
        intro r hr
        refine le_trans ?_ (Hsup r hr)
        rw [← sum_eLpNorm_pU hr.1]
        exact Finset.single_le_sum (f := fun J => eLpNorm (fun x : Plane => pU A φ J (r, x))
          2 volume) (fun _ _ => zero_le) (Finset.mem_univ J)
      intro r hr
      rcases hr.2.lt_or_eq with hlt | rfl
      · exact hIoo r ⟨hr.1, hlt⟩
      · exact eLpNorm_slice_le_of_Ioo hS hT (contDiffOn_pU hflT J).continuousOn hIoo
    rw [← sum_eLpNorm_pU hs.1]
    refine (Finset.sum_le_sum fun J _ => hJ J s hs).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    simp only [hM, ENNReal.coe_add]
    ring
  · have hsup : parNorm A (-(1 / 2)) 1 2 φ s ≤ ((C0 + C1 + C2 : ℝ≥0) : ℝ≥0∞) * D :=
      (le_iSup₂ (f := fun r (_ : r ∈ Ioo 0 S) => parNorm A (-(1 / 2)) 1 2 φ r) s hs).trans
        ((le_self_add.trans H0).trans hC0)
    refine le_trans (le_of_eq ?_) hsup
    have he1 : (-(1 / 2) + ((1 : ℕ) : ℝ) / 2) = (0 : ℝ) := by norm_num
    rw [parNorm, he1, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2))]
    exact Finset.sum_congr rfl fun J _ => by simp [iterCovD]

end FreqEnv

end Magnetic
