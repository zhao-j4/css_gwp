module

public import css_gwp.Picard.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Star

/-!
# Auxiliary lemmas for the energy estimates of Appendix C

Integration in time of differential inequalities for `‖f(t)‖²_{L²}`, and the integrations by parts
on the time slices.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-! ### Differential inequalities in time -/

/-- The square root trick on the interior: `(N²)' ≤ 2 N H` implies `N(t) ≤ N(s) + ∫ H`. -/
private theorem energy_sqrt_interior {T : ℝ} {N D : ℝ → ℝ} {H : ℝ → ℝ≥0∞}
    (hN : ContinuousOn N (Icc 0 T)) (hN0 : ∀ r ∈ Icc 0 T, 0 ≤ N r)
    (hD : ∀ r ∈ Ioo 0 T, HasDerivAt (fun r => N r ^ 2) (D r) r)
    (hHm : AEMeasurable H (volume.restrict (Ioo 0 T))) (hHt : ∀ r ∈ Ioo 0 T, H r ≠ ⊤)
    (h : ∀ r ∈ Ioo 0 T, D r ≤ 2 * N r * (H r).toReal) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (ht : t < T) : ENNReal.ofReal (N t) ≤ ENNReal.ofReal (N s) + ∫⁻ r in Ioo s t, H r := by
  by_cases hfin : (∫⁻ r in Ioo s t, H r) = ⊤
  · rw [hfin, add_top]
    exact le_top
  have hsub : Icc s t ⊆ Ioo 0 T := fun r hr => ⟨hs.trans_le hr.1, hr.2.trans_lt ht⟩
  have hsub' : Ioo s t ⊆ Ioo 0 T := Ioo_subset_Icc_self.trans hsub
  have hm : AEMeasurable H (volume.restrict (Ioo s t)) := hHm.mono_set hsub'
  have hint : IntegrableOn (fun r => (H r).toReal) (Icc s t) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    exact integrable_toReal_of_lintegral_ne_top hm hfin
  have hI : ∫ r in s..t, (H r).toReal = (∫⁻ r in Ioo s t, H r).toReal := by
    rw [intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo]
    exact integral_toReal hm
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => (hHt r (hsub' hr)).lt_top)
  have hsIcc : s ∈ Icc 0 T := Ioo_subset_Icc_self (hsub ⟨le_rfl, hst⟩)
  have htIcc : t ∈ Icc 0 T := Ioo_subset_Icc_self (hsub ⟨hst, le_rfl⟩)
  have key : N t ≤ N s + (∫⁻ r in Ioo s t, H r).toReal := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set δ := ε ^ 2 with hδ
    have hδ0 : 0 < δ := by positivity
    set g : ℝ → ℝ := fun r => Real.sqrt (N r ^ 2 + δ) with hg
    have hpos : ∀ r, 0 < N r ^ 2 + δ := fun r => by positivity
    have hgc : ContinuousOn g (Icc s t) :=
      (((hN.mono (hsub.trans Ioo_subset_Icc_self)).pow 2).add continuousOn_const).sqrt
    have hgd : ∀ r ∈ Ioo s t, HasDerivWithinAt g (D r / (2 * g r)) (Ioi r) r := fun r hr =>
      (((hD r (hsub' hr)).add_const δ).sqrt (hpos r).ne').hasDerivWithinAt
    have hle : ∀ r ∈ Ioo s t, D r / (2 * g r) ≤ (H r).toReal := by
      intro r hr
      have hg0 : 0 < g r := Real.sqrt_pos.2 (hpos r)
      rw [div_le_iff₀ (by positivity)]
      have hNg : N r ≤ g r := Real.le_sqrt_of_sq_le (by linarith)
      have := mul_le_mul_of_nonneg_right hNg (ENNReal.toReal_nonneg (a := H r))
      linarith [h r (hsub' hr)]
    have hmain := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hst hgc hgd hint hle
    have h1 : N t ≤ g t := Real.le_sqrt_of_sq_le (by linarith)
    have h2 : g s ≤ N s + ε := by
      have h0 := hN0 s hsIcc
      refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
      rw [hδ]
      nlinarith only [mul_nonneg h0 hε.le]
    rw [hI] at hmain
    linarith
  have := ENNReal.ofReal_le_ofReal key
  rwa [ENNReal.ofReal_add (hN0 s hsIcc) ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin] at this

/-- If `N ≥ 0` is continuous on `[0, T]` and `(N²)' ≤ 2 N H` inside, then
`N(t) ≤ N(s) + ∫_s^t H`, up to the end points. -/
theorem energy_sqrt_le {T : ℝ} {N D : ℝ → ℝ} {H : ℝ → ℝ≥0∞}
    (hN : ContinuousOn N (Icc 0 T)) (hN0 : ∀ r ∈ Icc 0 T, 0 ≤ N r)
    (hD : ∀ r ∈ Ioo 0 T, HasDerivAt (fun r => N r ^ 2) (D r) r)
    (hHm : AEMeasurable H (volume.restrict (Ioo 0 T))) (hHt : ∀ r ∈ Ioo 0 T, H r ≠ ⊤)
    (h : ∀ r ∈ Ioo 0 T, D r ≤ 2 * N r * (H r).toReal) {s t : ℝ} (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc s T) :
    ENNReal.ofReal (N t) ≤ ENNReal.ofReal (N s) + ∫⁻ r in Ioo s t, H r := by
  rcases ht.1.eq_or_lt with rfl | hst
  · exact le_self_add
  set d : ℕ → ℝ := fun n => (t - s) / (n + 3) with hd
  have hd0 : ∀ n, 0 < d n := fun n => div_pos (by linarith) (by positivity)
  have hd3 : ∀ n, 3 * d n ≤ t - s := by
    intro n
    have h3 : (3 : ℝ) ≤ n + 3 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    calc 3 * d n ≤ (n + 3) * d n := mul_le_mul_of_nonneg_right h3 (hd0 n).le
      _ = t - s := by rw [hd]; field_simp
  have hdlim : Tendsto d atTop (𝓝 0) := by
    have := tendsto_const_nhds (x := t - s).div_atTop
      (tendsto_atTop_add_const_right atTop (3 : ℝ) tendsto_natCast_atTop_atTop)
    exact this
  have htT : t ≤ T := ht.2
  have hs0 : 0 ≤ s := hs.1
  have hmem : ∀ n, s + d n ∈ Icc 0 T ∧ t - d n ∈ Icc 0 T := by
    intro n
    have := hd0 n
    have := hd3 n
    constructor <;> constructor <;> linarith
  have hlim : ∀ (u : ℕ → ℝ) (x : ℝ), x ∈ Icc 0 T → (∀ n, u n ∈ Icc 0 T) → Tendsto u atTop (𝓝 x) →
      Tendsto (fun n => ENNReal.ofReal (N (u n))) atTop (𝓝 (ENNReal.ofReal (N x))) := by
    intro u x hx hu hux
    refine ENNReal.tendsto_ofReal ((hN x hx).tendsto.comp ?_)
    exact tendsto_nhdsWithin_iff.2 ⟨hux, Eventually.of_forall hu⟩
  have h1 := hlim (fun n => t - d n) t ⟨by linarith, htT⟩ (fun n => (hmem n).2)
    (by simpa using tendsto_const_nhds.sub hdlim)
  have h2 := hlim (fun n => s + d n) s hs (fun n => (hmem n).1)
    (by simpa using tendsto_const_nhds.add hdlim)
  refine le_of_tendsto_of_tendsto' h1 (h2.add_const _) fun n => ?_
  have := hd0 n
  have := hd3 n
  refine (energy_sqrt_interior hN hN0 hD hHm hHt h (s := s + d n) (t := t - d n) (by linarith)
    (by linarith) (by linarith)).trans (add_le_add le_rfl (lintegral_mono_set ?_))
  exact Ioo_subset_Ioo (by linarith) (by linarith)

/-- Integrated energy inequality with dissipation: `y' + P ≤ Q`. -/
theorem energy_dissipation_le {t : ℝ} (ht : 0 ≤ t) {y D P Q : ℝ → ℝ}
    (hy : ContinuousOn y (Icc 0 t)) (hP : ContinuousOn P (Icc 0 t))
    (hQ : ContinuousOn Q (Icc 0 t)) (hD : ∀ r ∈ Ioo 0 t, HasDerivAt y (D r) r)
    (h : ∀ r ∈ Ioo 0 t, D r + P r ≤ Q r) :
    y t + ∫ r in (0 : ℝ)..t, P r ≤ y 0 + ∫ r in (0 : ℝ)..t, Q r := by
  have hPi : IntervalIntegrable P volume 0 t := hP.intervalIntegrable_of_Icc ht
  have hQi : IntervalIntegrable Q volume 0 t := hQ.intervalIntegrable_of_Icc ht
  have hmain := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g := y)
    (g' := D) (φ := fun r => Q r - P r) ht hy
    (fun r hr => (hD r hr).hasDerivWithinAt) (hQ.sub hP).integrableOn_Icc
    (fun r hr => by have := h r hr; linarith)
  rw [intervalIntegral.integral_sub hQi hPi] at hmain
  linarith

/-! ### `L²` norms on the slices -/

section L2

variable {F : Type*} [NormedAddCommGroup F]

/-- The `L²` norm as a real number. -/
@[expose] noncomputable def l2N (f : Plane → F) : ℝ := (eLpNorm f 2 volume).toReal

/-- The real `L²` norm is nonnegative. -/
theorem l2N_nonneg (f : Plane → F) : 0 ≤ l2N f := ENNReal.toReal_nonneg

/-- `l2N` is the `L²` norm, for functions in `L²`. -/
theorem ofReal_l2N {f : Plane → F} (hf : MemLp f 2 volume) :
    ENNReal.ofReal (l2N f) = eLpNorm f 2 volume :=
  ENNReal.ofReal_toReal hf.eLpNorm_ne_top

/-- `∫ ‖f‖² = ‖f‖²_{L²}`. -/
theorem integral_norm_sq_eq_l2N {f : Plane → F} (hf : MemLp f 2 volume) :
    ∫ x, ‖f x‖ ^ 2 = l2N f ^ 2 := by
  have h0 : 0 ≤ ∫ x, ‖f x‖ ^ 2 := integral_nonneg fun x => by positivity
  have h := hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  rw [l2N, h]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul h0, show (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]

/-- Cauchy–Schwarz for the integral of the product of the norms. -/
theorem integral_norm_mul_le_l2N {G : Type*} [NormedAddCommGroup G] {f : Plane → F}
    {g : Plane → G} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ x, ‖f x‖ * ‖g x‖ ≤ l2N f * l2N g := by
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := (volume : Measure Plane))
    (f := fun x => ‖f x‖) (g := fun x => ‖g x‖) Real.HolderConjugate.two_two (h2 ▸ hf.norm)
    (h2 ▸ hg.norm)
  simp only [Real.rpow_two, norm_norm] at h
  rw [integral_norm_sq_eq_l2N hf, integral_norm_sq_eq_l2N hg, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow, Real.sqrt_sq (l2N_nonneg f), Real.sqrt_sq (l2N_nonneg g)] at h
  exact h

end L2

/-! ### Integration by parts on the slices -/

/-- Integration by parts for `H¹` functions on the plane which are differentiable. -/
theorem integral_mul_fderiv_e {𝕜 : Type*} [RCLike 𝕜] {u v : Plane → 𝕜} (j : Fin 2)
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (hu2 : MemLp u 2 volume)
    (hv2 : MemLp v 2 volume) (hu' : MemLp (fun x => fderiv ℝ u x (e j)) 2 volume)
    (hv' : MemLp (fun x => fderiv ℝ v x (e j)) 2 volume) :
    ∫ x, u x * fderiv ℝ v x (e j) = -∫ x, fderiv ℝ u x (e j) * v x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hu'.integrable_mul hv2)
    (hu2.integrable_mul hv') (hu2.integrable_mul hv2) (fun x _ => hu x) fun x _ => hv x

/-- A bounded continuous function times an `L²` function is in `L²`. -/
theorem memLp_bdd_mul {𝕜 : Type*} [RCLike 𝕜] {a f : Plane → 𝕜} (hf : MemLp f 2 volume)
    (ha : AEStronglyMeasurable a volume) {M : ℝ} (hM : ∀ x, ‖a x‖ ≤ M) :
    MemLp (fun x => a x * f x) 2 volume :=
  hf.of_le_mul (c := M) (ha.mul hf.aestronglyMeasurable) (Eventually.of_forall fun x => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))

/-- The energy identity of the magnetic Schrödinger equation on a slice: the symmetric part of
`∂_t F = -i (R - 𝐃^j 𝐃_j F - (∂^j A_j + V) F)` drops out. -/
theorem schrodinger_slice_le {A : Fin 2 → Plane → ℝ} {V : Plane → ℝ} {F W R : Plane → ℂ}
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (hF : ContDiff ℝ ∞ F) (hV : Continuous V)
    {MA MA' MV : ℝ} (hMA : ∀ j x, |A j x| ≤ MA) (hMA' : ∀ j x, |fderiv ℝ (A j) x (e j)| ≤ MA')
    (hMV : ∀ x, |V x| ≤ MV) (hF2 : MemLp F 2 volume)
    (hF1 : ∀ j, MemLp (fun x => fderiv ℝ F x (e j)) 2 volume)
    (hF11 : ∀ j, MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ F y (e j)) x (e j)) 2 volume)
    (hW : MemLp W 2 volume)
    (heq : ∀ x, Complex.I * W x +
      (∑ j, (fderiv ℝ (fun y => fderiv ℝ F y (e j) - Complex.I * (A j y : ℂ) * F y) x (e j) -
        Complex.I * (A j x : ℂ) * (fderiv ℝ F x (e j) - Complex.I * (A j x : ℂ) * F x))) +
      ((∑ j, fderiv ℝ (A j) x (e j) + V x : ℝ) : ℂ) * F x = R x) :
    MemLp R 2 volume ∧ ∫ x, (conj (F x) * W x).re ≤ l2N F * l2N R := by
  set G : Fin 2 → Plane → ℂ := fun j y => fderiv ℝ F y (e j) - Complex.I * (A j y : ℂ) * F y
    with hGdef
  set K : Fin 2 → Plane → ℂ := fun j x =>
    fderiv ℝ (G j) x (e j) - Complex.I * (A j x : ℂ) * G j x with hKdef
  set q : Plane → ℝ := fun x => ∑ j, fderiv ℝ (A j) x (e j) + V x with hq
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  have hFd' : ∀ j, ContDiff ℝ ∞ fun y => fderiv ℝ F y (e j) := fun j =>
    (hF.fderiv_right (by simp)).clm_apply contDiff_const
  have hAC : ∀ j, ContDiff ℝ ∞ fun y => Complex.I * (A j y : ℂ) := fun j =>
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hA j))
  have hGc : ∀ j, ContDiff ℝ ∞ (G j) := fun j => (hFd' j).sub ((hAC j).mul hF)
  have hIA : ∀ j x, ‖Complex.I * (A j x : ℂ)‖ ≤ MA := fun j x => by
    simpa [Complex.norm_real] using hMA j x
  have hA'c : ∀ j, Continuous fun x => (fderiv ℝ (A j) x (e j) : ℂ) := fun j =>
    Complex.continuous_ofReal.comp
      (((hA j).continuous_fderiv (by simp)).clm_apply continuous_const)
  have hG2 : ∀ j, MemLp (G j) 2 volume := fun j =>
    (hF1 j).sub (memLp_bdd_mul hF2 (hAC j).continuous.aestronglyMeasurable (hIA j))
  have hGd : ∀ j x, fderiv ℝ (G j) x (e j) = fderiv ℝ (fun y => fderiv ℝ F y (e j)) x (e j) -
      (Complex.I * (A j x : ℂ) * fderiv ℝ F x (e j) +
        Complex.I * (fderiv ℝ (A j) x (e j) : ℂ) * F x) := by
    intro j x
    have hAj : HasFDerivAt (fun y => (A j y : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (A j) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x ((hA j).differentiable (by simp) x).hasFDerivAt
    have h := (((hFd' j).differentiable (by simp) x).hasFDerivAt).sub
      ((hAj.const_mul Complex.I).mul (hFd x).hasFDerivAt)
    rw [show G j = (fun y => fderiv ℝ F y (e j)) - (fun y => Complex.I * (A j y : ℂ)) * F from rfl,
      h.fderiv]
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, smul_eq_mul]
    ring
  have hG' : ∀ j, MemLp (fun x => fderiv ℝ (G j) x (e j)) 2 volume := by
    intro j
    simp only [hGd]
    have hm : AEStronglyMeasurable
        (fun x => Complex.I * (fderiv ℝ (A j) x (e j) : ℂ)) volume :=
      (continuous_const.mul (hA'c j)).aestronglyMeasurable
    refine (hF11 j).sub ((memLp_bdd_mul (hF1 j) (hAC j).continuous.aestronglyMeasurable
      (hIA j)).add (memLp_bdd_mul hF2 hm (M := MA') fun x => ?_))
    simpa [Complex.norm_real] using hMA' j x
  have hK2 : ∀ j, MemLp (K j) 2 volume := fun j =>
    (hG' j).sub (memLp_bdd_mul (hG2 j) (hAC j).continuous.aestronglyMeasurable (hIA j))
  have hqc : Continuous fun x => (q x : ℂ) := by
    have h1 : Continuous q := (continuous_finsetSum _ fun j _ =>
      ((hA j).continuous_fderiv (by simp)).clm_apply continuous_const).add hV
    exact Complex.continuous_ofReal.comp h1
  have hqb : ∀ x, ‖(q x : ℂ)‖ ≤ 2 * MA' + MV := by
    intro x
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ (hMV x))
    rw [Fin.sum_univ_two, two_mul]
    exact (abs_add_le _ _).trans (add_le_add (hMA' 0 x) (hMA' 1 x))
  have hqF : MemLp (fun x => (q x : ℂ) * F x) 2 volume :=
    memLp_bdd_mul hF2 hqc.aestronglyMeasurable hqb
  have hcF : MemLp (fun x => conj (F x)) 2 volume := hF2.star
  -- integration by parts
  have hibp : ∀ j, ∫ x, conj (F x) * K j x = -∫ x, ((Complex.normSq (G j x) : ℝ) : ℂ) := by
    intro j
    have hconj : ∀ x, fderiv ℝ (fun y => conj (F y)) x (e j) = conj (fderiv ℝ F x (e j)) := by
      intro x
      have h : HasFDerivAt (fun y => conj (F y))
          ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ F x)) x :=
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x (hFd x).hasFDerivAt
      rw [h.fderiv]
      rfl
    have hcF' : MemLp (fun x => fderiv ℝ (fun y => conj (F y)) x (e j)) 2 volume := by
      simp only [hconj]
      exact (hF1 j).star
    have h := integral_mul_fderiv_e (u := fun y => conj (F y)) (v := G j) j
      (Complex.conjCLE.differentiable.comp hFd) ((hGc j).differentiable (by simp)) hcF (hG2 j)
      hcF' (hG' j)
    simp only [hconj] at h
    have i1 : Integrable (fun x => conj (F x) * fderiv ℝ (G j) x (e j)) :=
      hcF.integrable_mul (hG' j)
    have i2 : Integrable (fun x => conj (F x) * (Complex.I * (A j x : ℂ) * G j x)) :=
      hcF.integrable_mul (memLp_bdd_mul (hG2 j) (hAC j).continuous.aestronglyMeasurable (hIA j))
    have i3 : Integrable (fun x => conj (fderiv ℝ F x (e j)) * G j x) :=
      (hF1 j).star.integrable_mul (hG2 j)
    calc ∫ x, conj (F x) * K j x
        = (∫ x, conj (F x) * fderiv ℝ (G j) x (e j)) -
            ∫ x, conj (F x) * (Complex.I * (A j x : ℂ) * G j x) := by
          rw [← integral_sub i1 i2]
          simp only [hKdef, mul_sub]
      _ = -((∫ x, conj (fderiv ℝ F x (e j)) * G j x) +
            ∫ x, conj (F x) * (Complex.I * (A j x : ℂ) * G j x)) := by
          rw [h]; ring
      _ = -∫ x, ((Complex.normSq (G j x) : ℝ) : ℂ) := by
          rw [← integral_add i3 i2]
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [Complex.normSq_eq_conj_mul_self, hGdef, map_sub, map_mul, Complex.conj_I,
            Complex.conj_ofReal]
          ring
  have iK : ∀ j, Integrable (fun x => conj (F x) * K j x) := fun j => hcF.integrable_mul (hK2 j)
  have iq : Integrable (fun x => conj (F x) * ((q x : ℂ) * F x)) := hcF.integrable_mul hqF
  have hR : MemLp R 2 volume := by
    have h : MemLp (fun x => Complex.I * W x + (∑ j, K j x) + (q x : ℂ) * F x) 2 volume :=
      ((hW.const_mul _).add (memLp_finsetSum _ fun j _ => hK2 j)).add hqF
    exact h.ae_eq (Eventually.of_forall heq)
  refine ⟨hR, ?_⟩
  have iR : Integrable (fun x => conj (F x) * R x) := hcF.integrable_mul hR
  have iS : Integrable (fun x => (∑ j, conj (F x) * K j x) + conj (F x) * ((q x : ℂ) * F x)) :=
    (integrable_finsetSum _ fun j _ => iK j).add iq
  have hsym : (∫ x, (∑ j, conj (F x) * K j x) + conj (F x) * ((q x : ℂ) * F x)).im = 0 := by
    rw [integral_add (integrable_finsetSum _ fun j _ => iK j) iq,
      integral_finsetSum _ fun j _ => iK j, Complex.add_im, Complex.im_sum]
    have h1 : ∀ j, (∫ x, conj (F x) * K j x).im = 0 := by
      intro j
      rw [hibp j, integral_complex_ofReal, Complex.neg_im, Complex.ofReal_im, neg_zero]
    have h2 : (∫ x, conj (F x) * ((q x : ℂ) * F x)) =
        ((∫ x, q x * Complex.normSq (F x) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
      ring
    rw [Finset.sum_eq_zero fun j _ => h1 j, h2, Complex.ofReal_im, add_zero]
  have hpt : ∀ x, conj (F x) * W x = -Complex.I * (conj (F x) * R x) +
      Complex.I * ((∑ j, conj (F x) * K j x) + conj (F x) * ((q x : ℂ) * F x)) := by
    intro x
    have h : Complex.I * W x + (∑ j, K j x) + (q x : ℂ) * F x = R x := heq x
    rw [← Finset.mul_sum, ← h]
    linear_combination (conj (F x) * W x) * Complex.I_mul_I
  have iW : Integrable (fun x => conj (F x) * W x) := hcF.integrable_mul hW
  have hre : ∫ x, (conj (F x) * W x).re = (∫ x, conj (F x) * W x).re := integral_re iW
  rw [hre, integral_congr_ae (Eventually.of_forall hpt),
    integral_add (iR.const_mul _) (iS.const_mul _), integral_const_mul, integral_const_mul,
    Complex.add_re]
  have h1 : (Complex.I * ∫ x, (∑ j, conj (F x) * K j x) + conj (F x) * ((q x : ℂ) * F x)).re
      = 0 := by
    rw [Complex.mul_re, Complex.I_re, Complex.I_im, hsym]
    ring
  rw [h1, add_zero]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul, RCLike.norm_conj]
  exact integral_norm_mul_le_l2N hF2 hR

/-- `∫ v Δv = -∫ |∇v|²` for real functions in `H²`. -/
theorem integral_mul_lap {v : Plane → ℝ} (hv : ContDiff ℝ ∞ v) (hv2 : MemLp v 2 volume)
    (hv1 : ∀ l, MemLp (fun x => fderiv ℝ v x (e l)) 2 volume)
    (hv11 : ∀ l, MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ v y (e l)) x (e l)) 2 volume) :
    ∫ x, v x * ∑ l, fderiv ℝ (fun y => fderiv ℝ v y (e l)) x (e l) =
      -∑ l, l2N (fun x => fderiv ℝ v x (e l)) ^ 2 := by
  have hvd : ∀ l, Differentiable ℝ fun y => fderiv ℝ v y (e l) := fun l =>
    ((hv.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun l _ => by exact hv2.integrable_mul (hv11 l)),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_mul_fderiv_e l (hv.differentiable (by simp)) (hvd l) hv2 (hv1 l) (hv1 l) (hv11 l),
    ← integral_norm_sq_eq_l2N (hv1 l)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, pow_two]
  rw [← pow_two, ← pow_two, sq_abs]

end Magnetic
