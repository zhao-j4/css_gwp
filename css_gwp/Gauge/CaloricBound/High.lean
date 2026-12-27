module

public import css_gwp.Gauge.Defs
public import css_gwp.Caloric.ExtDefs
public import css_gwp.Gauge.CaloricBound.Flow
import css_gwp.Gauge.HalfNorm
import css_gwp.Caloric.DyadicSmoothing.Tools
import css_gwp.Picard.ConnBounds.Basic

/-!
# Section 7: the high frequency part of the magnetic potential in `H^{3/2}`

`A(s) - A(S) = -∫_s^S ∂^ℓ F_{ℓ·}(r) dr`, and the `H^{1/2}` norms of the integrals of the first
and second derivatives of `F₁₂` are bounded on `𝔈(S)`, by Minkowski's inequality and
interpolation.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic.CaloricBound

/-- Symmetry of second derivatives for `∂_J`. -/
lemma iterD_swap {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 2) (x : Plane) :
    iterD e [i, j] f x = iterD e [j, i] f x := by
  change fderiv ℝ (fun y => fderiv ℝ f y (e j)) x (e i) =
    fderiv ℝ (fun y => fderiv ℝ f y (e i)) x (e j)
  have hat : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f x := hf.contDiffAt
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hat.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.2 le_top)).differentiableAt
      one_ne_zero
  have key : ∀ a : Plane, fderiv ℝ (fun w => fderiv ℝ f w a) x =
      (fderiv ℝ (fderiv ℝ f) x).flip a := by
    intro a
    rw [fderiv_clm_apply hdf (differentiableAt_const a)]
    simp
  have h2 : minSmoothness ℝ 2 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 le_top
  simp only [key, ContinuousLinearMap.flip_apply]
  exact (hat.isSymmSndFDerivAt h2).eq _ _

/-- One derivative of `∂_L f` is one of the terms of `‖∇^{(|L|+1)} f‖`. -/
lemma sum_eLpNorm_fderiv_le (L : List (Fin 2)) (f : Plane → ℝ) :
    ∑ j, eLpNorm (fun x => fderiv ℝ (iterD e L f) x (e j)) 2 volume ≤
      gradNorm (L.length + 1) 2 f := by
  have h : ∀ (j : Fin 2), ∃ J : Fin (L.length + 1) → Fin 2, List.ofFn J = j :: L := by
    intro j
    refine ⟨Fin.cons j L.get, ?_⟩
    rw [List.ofFn_cons, List.ofFn_get]
  choose J hJ using h
  have hinj : Function.Injective J := fun a b hab => by
    have := congrArg List.ofFn hab
    rw [hJ, hJ] at this
    exact (List.cons_eq_cons.1 this).1
  have e1 : ∀ j, (fun x => fderiv ℝ (iterD e L f) x (e j)) = iterD e (List.ofFn (J j)) f :=
    fun j => by
      rw [hJ]
      rfl
  simp only [e1]
  rw [gradNorm, ← Finset.sum_image (f := fun J => eLpNorm (iterD e (List.ofFn J) f) 2 volume)
    hinj.injOn]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- `‖∂_L f‖₂ ≤ ‖∇^{(|L|)} f‖₂`. -/
lemma eLpNorm_iterD_le_gradNorm (L : List (Fin 2)) (f : Plane → ℝ) :
    eLpNorm (iterD e L f) 2 volume ≤ gradNorm L.length 2 f := by
  have := Finset.single_le_sum
    (f := fun J : Fin L.length → Fin 2 => eLpNorm (iterD e (List.ofFn J) f) 2 volume)
    (fun _ _ => zero_le) (Finset.mem_univ L.get)
  rwa [List.ofFn_get] at this

/-- Derivatives `∂_L f` of a smooth real function are smooth. -/
lemma contDiff_iterD_mag {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (L : List (Fin 2)) :
    ContDiff ℝ ∞ (iterD e L f : Plane → ℝ) :=
  contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ hf.contDiffOn e L)

private lemma lintegral_rpow_le {s S c : ℝ} (hs : 0 < s) (hS : 0 < S) (hc : 0 ≤ c) :
    ∫⁻ r in Ioo s S, ENNReal.ofReal (c * r ^ (-(7 / 8) : ℝ)) ≤
      ENNReal.ofReal (c * (8 * S ^ (1 / 8 : ℝ))) := by
  refine (lintegral_mono_set (Ioo_subset_Ioo_left hs.le)).trans ?_
  have hi : IntegrableOn (fun r : ℝ => c * r ^ (-(7 / 8) : ℝ)) (Ioo 0 S) := by
    refine Integrable.const_mul ?_ c
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff hS).2 (by norm_num)
  rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioo).2
    (Eventually.of_forall fun r hr => mul_nonneg hc (Real.rpow_nonneg hr.1.le _)))]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hS.le, integral_rpow (Or.inl (by norm_num)),
    Real.zero_rpow (by norm_num), show (-(7 / 8) : ℝ) + 1 = 1 / 8 by norm_num]
  ring

/-- The estimate for the high-frequency part: for `L` of length `1` or `2`,
`‖∫_s^S ∂_L F₁₂(r) dr‖_{H^{1/2}} ≲ 1`, with any sign. -/
theorem exists_high {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) : ∃ H : ℝ≥0,
    ∀ (Y : FEConfig) (B : HConn) (ψ : HPlane → ℂ), IsSmoothExt lam S Y B ψ → ∀ s ∈ Ioc 0 S,
    ∀ (L : List (Fin 2)), L.length = 1 ∨ L.length = 2 → ∀ c : ℝ, ‖c‖ = 1 →
      halfNorm (fun x => ∫ r in s..S, c * iterD e L (mag B r) x) ≤ H := by
  obtain ⟨Ki, hKi⟩ := halfNorm_le_interpolation
  obtain ⟨K1, hK10, hK1⟩ := exists_mag_bound hlam S 0
  obtain ⟨K2, hK20, hK2⟩ := exists_mag_bound hlam S 1
  obtain ⟨K3, hK30, hK3⟩ := exists_mag_bound hlam S 2
  set K : ℝ := K1 + K2 + K3 with hK
  have hK0 : 0 ≤ K := by positivity
  set H : ℝ≥0∞ := 2 * ENNReal.ofReal (2 * Ki * K * (8 * S ^ (1 / 8 : ℝ))) with hH
  have hHt : H ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top
  refine ⟨H.toNNReal, fun Y B ψ h s hs L hL c hc => ?_⟩
  rw [ENNReal.coe_toNNReal hHt]
  have hS1 := (h.basic hlam).2.1
  obtain ⟨S', hSS', h'⟩ := h.exists_longer hlam
  have hf := h'.toFlow
  set u : ℝ → Plane → ℝ := fun r x => c * iterD e L (mag B r) x with hu
  have hcont : ContinuousOn (fun z : ℝ × Plane => u z.1 z.2) (Icc s S ×ˢ univ) :=
    continuousOn_const.mul (continuousOn_mag hf hs.1 hSS' L)
  refine (halfNorm_intervalIntegral_le hs.2 hcont).trans (mul_le_mul_right ?_ _)
  have hpt : ∀ r ∈ Ioo s S, halfNorm (u r) ≤
      ENNReal.ofReal (2 * Ki * K * r ^ (-(7 / 8) : ℝ)) := by
    intro r hr
    have hr0 : 0 < r := hs.1.trans hr.1
    have hrS : r ∈ Ioc 0 S := ⟨hr0, hr.2.le⟩
    have hr1 : r ≤ 1 := hr.2.le.trans hS1.le
    have hsm : ContDiff ℝ ∞ (mag B r) := contDiff_mag hf ⟨hr0, hr.2.trans hSS'⟩
    have hsmL := contDiff_iterD_mag hsm L
    have hur : ContDiff ℝ 1 (u r) := by
      refine contDiff_const.mul (hsmL.of_le ?_)
      exact WithTop.coe_le_coe.2 le_top
    set P : ℝ≥0∞ := ENNReal.ofReal (K * r ^ (-(7 / 8) : ℝ)) with hP
    -- the bounds for `∇^{(n)} F`
    have mono : ∀ (K' α : ℝ), 0 ≤ K' → K' ≤ K → -(7 / 8) ≤ α →
        K' * r ^ α ≤ K * r ^ (-(7 / 8) : ℝ) := fun K' α hK' hle hα =>
      mul_le_mul hle (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hα)
        (Real.rpow_nonneg hr0.le _) hK0
    have hg1 := hK1 Y B ψ h r hrS
    have hg2 := hK2 Y B ψ h r hrS
    have hg3 := hK3 Y B ψ h r hrS
    norm_num only at hg1 hg2 hg3
    have le1 : K1 ≤ K := by rw [hK]; linarith
    have le2 : K2 ≤ K := by rw [hK]; linarith
    have le3 : K3 ≤ K := by rw [hK]; linarith
    set a := eLpNorm (u r) 2 volume with ha
    set b := ∑ j, eLpNorm (fun x => fderiv ℝ (u r) x (e j)) 2 volume with hb
    have hau : a = eLpNorm (iterD e L (mag B r)) 2 volume := by
      rw [ha, show u r = c • (iterD e L (mag B r) : Plane → ℝ) from rfl, eLpNorm_const_smul,
        ← ofReal_norm, hc, ENNReal.ofReal_one, one_mul]
    have hbu : b ≤ gradNorm (L.length + 1) 2 (mag B r) := by
      refine le_of_eq_of_le ?_ (sum_eLpNorm_fderiv_le L (mag B r))
      refine Finset.sum_congr rfl fun j _ => ?_
      have e1 : (fun x => fderiv ℝ (u r) x (e j)) =
          c • fun x => fderiv ℝ (iterD e L (mag B r)) x (e j) := by
        funext x
        have hd : DifferentiableAt ℝ (iterD e L (mag B r) : Plane → ℝ) x :=
          (hsmL.differentiable (by simp)) x
        rw [hu]
        simp only [fderiv_const_mul hd, Pi.smul_apply, smul_apply]
      rw [e1, eLpNorm_const_smul, ← ofReal_norm, hc, ENNReal.ofReal_one, one_mul]
    have hau' := hau.le.trans (eLpNorm_iterD_le_gradNorm L (mag B r))
    have key : a ≤ P ∧ a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) ≤ P := by
      have two : ∀ (A₁ A₂ α β : ℝ), 0 ≤ A₁ → A₁ ≤ K → 0 ≤ A₂ → A₂ ≤ K →
          -(7 / 4) ≤ α + β → a ≤ ENNReal.ofReal (A₁ * r ^ α) →
          b ≤ ENNReal.ofReal (A₂ * r ^ β) → a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) ≤ P := by
        intro A₁ A₂ α β h1 h2 h3 h4 hαβ haa hbb
        have p1 : 0 ≤ A₁ * r ^ α := mul_nonneg h1 (Real.rpow_nonneg hr0.le _)
        have p2 : 0 ≤ A₂ * r ^ β := mul_nonneg h3 (Real.rpow_nonneg hr0.le _)
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        refine (ENNReal.rpow_le_rpow (mul_le_mul' haa hbb) (by norm_num)).trans ?_
        rw [← ENNReal.ofReal_mul p1, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg p1 p2)
          (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (mul_nonneg hK0 (Real.rpow_nonneg hr0.le _))]
        have q1 : r ^ α * r ^ β ≤ (r ^ (-(7 / 8) : ℝ)) ^ 2 := by
          rw [← Real.rpow_add hr0, sq, ← Real.rpow_add hr0]
          exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)
        have q2 : A₁ * A₂ ≤ K ^ 2 := by
          rw [sq]
          exact mul_le_mul h2 h4 h3 hK0
        calc A₁ * r ^ α * (A₂ * r ^ β) = (A₁ * A₂) * (r ^ α * r ^ β) := by ring
          _ ≤ K ^ 2 * (r ^ (-(7 / 8) : ℝ)) ^ 2 :=
              mul_le_mul q2 q1 (mul_nonneg (Real.rpow_nonneg hr0.le _)
                (Real.rpow_nonneg hr0.le _)) (sq_nonneg _)
          _ = _ := by ring
      rcases hL with hL | hL
      · rw [hL] at hau' hbu
        have x1 := hau'.trans hg1
        have x2 := hbu.trans hg2
        exact ⟨x1.trans (ENNReal.ofReal_le_ofReal (mono _ _ hK10 le1 (by norm_num))),
          two K1 K2 _ _ hK10 le1 hK20 le2 (by norm_num) x1 x2⟩
      · rw [hL] at hau' hbu
        have x1 := hau'.trans hg2
        have x2 := hbu.trans hg3
        exact ⟨x1.trans (ENNReal.ofReal_le_ofReal (mono _ _ hK20 le2 (by norm_num))),
          two K2 K3 _ _ hK20 le2 hK30 le3 (by norm_num) x1 x2⟩
    refine (hKi (u r) hur).trans ?_
    rw [← ha, ← hb]
    refine (mul_le_mul_right (add_le_add key.1 key.2) _).trans_eq ?_
    rw [hP, ← two_mul, ← mul_assoc, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul Ki.coe_nonneg,
      ← ENNReal.ofReal_mul (mul_nonneg Ki.coe_nonneg zero_le_two)]
    congr 1
    ring
  refine (setLIntegral_mono' measurableSet_Ioo hpt).trans ?_
  exact lintegral_rpow_le hs.1 hS (mul_nonneg (mul_nonneg zero_le_two Ki.coe_nonneg) hK0)

end Magnetic.CaloricBound
