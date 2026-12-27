module

public import css_gwp.Magnetic.LinearDefs
public import css_gwp.Caloric.ExtDefs
import css_gwp.Gauge.NewtonL4
import css_gwp.Gauge.CaloricBound.Flow
import css_gwp.Caloric.ScalarBounds.Charge
import css_gwp.Caloric.Slices
import css_gwp.Caloric.DyadicSmoothing.Tools
import css_gwp.Caloric.Energy
import css_gwp.Conservation.BiotSavart
import css_gwp.Magnetic.HelmholtzLp
import css_gwp.Magnetic.BiotSavart.Liouville

/-!
# Section 7: the `L⁴` bound of `ℙ^df B(S)`

For the smooth representative `(B, ψ)` of an `𝔈`-caloric extension, the divergence free part of
`B(S)` is bounded in `L⁴` by a constant which depends only on `λ` and `S`. This uses the modified
Biot–Savart law at `s = S`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.CaloricBound

/-- A second derivative of a test function times a locally integrable function is integrable. -/
private lemma low_integrable {ψ f : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (i j : Fin 2) (hf : LocallyIntegrable f volume) :
    Integrable fun x => fderiv ℝ (fun y => fderiv ℝ ψ y (e i)) x (e j) * f x := by
  have hd : ContDiff ℝ ∞ fun y => fderiv ℝ ψ y (e i) :=
    (hψ.fderiv_right (m := ∞) (by exact_mod_cast le_rfl)).clm_apply contDiff_const
  have hg : Continuous fun x => fderiv ℝ (fun y => fderiv ℝ ψ y (e i)) x (e j) :=
    (hd.continuous_fderiv (by simp)).clm_apply continuous_const
  simpa only [smul_eq_mul] using hf.integrable_smul_left_of_hasCompactSupport hg
    ((hc.fderiv_apply ℝ (e i)).fderiv_apply ℝ (e j))

/-- The mixed second derivatives of a test function agree: `∂₂∂₁ψ = ∂₁∂₂ψ`. -/
private lemma low_symm {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (x : Plane) :
    fderiv ℝ (fun y => fderiv ℝ ψ y (e 0)) x (e 1) =
      fderiv ℝ (fun y => fderiv ℝ ψ y (e 1)) x (e 0) := by
  have hat : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ x := hψ.contDiffAt
  have hdf : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hat.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.2 le_top)).differentiableAt
      one_ne_zero
  have key : ∀ a : Plane, fderiv ℝ (fun w => fderiv ℝ ψ w a) x =
      (fderiv ℝ (fderiv ℝ ψ) x).flip a := by
    intro a
    rw [fderiv_clm_apply hdf (differentiableAt_const a)]
    simp
  have h2 : minSmoothness ℝ 2 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 le_top
  simp only [key, ContinuousLinearMap.flip_apply]
  exact (hat.isSymmSndFDerivAt h2).eq _ _

/-- A field which is divergence free and curl free in the weak sense is weakly harmonic. -/
private lemma integral_mul_lap_eq_zero {V : Fin 2 → Plane → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hV : ∀ k, LocallyIntegrable (V k) volume) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {W₁ W₂ : Fin 2 → Plane → ℝ} (h1 : ∀ k, MemLp (W₁ k) p volume)
    (h2 : ∀ k, MemLp (W₂ k) q volume) (hV' : ∀ k, V k = fun x => W₁ k x - W₂ k x)
    (div1 : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, (fderiv ℝ ψ x (e 0) * W₁ 0 x + fderiv ℝ ψ x (e 1) * W₁ 1 x) = 0)
    (div2 : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, (fderiv ℝ ψ x (e 0) * W₂ 0 x + fderiv ℝ ψ x (e 1) * W₂ 1 x) = 0)
    (curl : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, (fderiv ℝ ψ x (e 0) * V 1 x - fderiv ℝ ψ x (e 1) * V 0 x) = 0)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∫ x, V 0 x * lap e ψ x = 0 := by
  set d : Fin 2 → Plane → ℝ := fun i x => fderiv ℝ ψ x (e i) with hd
  have hds : ∀ i, ContDiff ℝ ∞ (d i) := fun i =>
    (hψ.fderiv_right (m := ∞) (by exact_mod_cast le_rfl)).clm_apply contDiff_const
  have hdc : ∀ i, HasCompactSupport (d i) := fun i => hc.fderiv_apply ℝ (e i)
  have hint : ∀ (i j : Fin 2) (f : Plane → ℝ), LocallyIntegrable f volume →
      Integrable fun x => fderiv ℝ (d i) x (e j) * f x := fun i j _ hf =>
    low_integrable hψ hc i j hf
  have hsymm : ∀ x, fderiv ℝ (d 0) x (e 1) = fderiv ℝ (d 1) x (e 0) := low_symm hψ
  have hVd : ∀ i, ∫ x, (fderiv ℝ (d i) x (e 0) * V 0 x + fderiv ℝ (d i) x (e 1) * V 1 x) = 0 := by
    intro i
    have i1 : ∀ (W : Fin 2 → Plane → ℝ), (∀ k, LocallyIntegrable (W k) volume) →
        Integrable fun x => fderiv ℝ (d i) x (e 0) * W 0 x + fderiv ℝ (d i) x (e 1) * W 1 x :=
      fun W hW => (hint i 0 _ (hW 0)).add (hint i 1 _ (hW 1))
    have e1 : (fun x => fderiv ℝ (d i) x (e 0) * V 0 x + fderiv ℝ (d i) x (e 1) * V 1 x) =
        fun x => (fderiv ℝ (d i) x (e 0) * W₁ 0 x + fderiv ℝ (d i) x (e 1) * W₁ 1 x) -
          (fderiv ℝ (d i) x (e 0) * W₂ 0 x + fderiv ℝ (d i) x (e 1) * W₂ 1 x) := by
      funext x
      rw [hV' 0, hV' 1]
      ring
    rw [e1, integral_sub (i1 W₁ fun k => (h1 k).locallyIntegrable hp)
      (i1 W₂ fun k => (h2 k).locallyIntegrable hq), div1 _ (hds i) (hdc i),
      div2 _ (hds i) (hdc i), sub_zero]
  have a := hVd 0
  have b := curl _ (hds 1) (hdc 1)
  have e1 : (fun x => V 0 x * lap e ψ x) = fun x =>
      (fderiv ℝ (d 0) x (e 0) * V 0 x + fderiv ℝ (d 0) x (e 1) * V 1 x) -
      (fderiv ℝ (d 1) x (e 0) * V 1 x - fderiv ℝ (d 1) x (e 1) * V 0 x) := by
    funext x
    rw [hsymm x]
    simp only [lap, Fin.sum_univ_two, hd]
    ring
  rw [e1, integral_sub, a, b, sub_zero]
  · exact (hint 0 0 _ (hV 0)).add (hint 0 1 _ (hV 1))
  · exact (hint 1 0 _ (hV 1)).sub (hint 1 1 _ (hV 0))

/-- The divergence free part of the `L²` decomposition of a field in `L² ∩ L⁴` is in `L⁴`. -/
private lemma exists_df_two_four : ∃ K : ℝ≥0, ∀ J : Fin 2 → Plane → ℝ, (∀ k, MemLp (J k) 2 volume) →
    (∀ k, MemLp (J k) 4 volume) → ∃ P Q : Fin 2 → Plane → ℝ, IsHelmholtz 2 J P Q ∧
      ∀ k, eLpNorm (P k) 4 volume ≤ K * ∑ i, eLpNorm (J i) 4 volume := by
  obtain ⟨K2, h2⟩ := exists_isHelmholtz (p := 2) ENNReal.one_lt_two ENNReal.ofNat_ne_top
  obtain ⟨K4, h4⟩ := exists_isHelmholtz (p := 4) (by norm_num) ENNReal.ofNat_ne_top
  refine ⟨K4, fun J hJ2 hJ4 => ?_⟩
  obtain ⟨P, Q, hPQ, -⟩ := h2 J hJ2
  obtain ⟨P', Q', hPQ', hb⟩ := h4 J hJ4
  refine ⟨P, Q, hPQ, fun k => ?_⟩
  have one2 : (1 : ℝ≥0∞) ≤ 2 := one_le_two
  have one4 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  set V : Fin 2 → Plane → ℝ := fun k x => P k x - P' k x with hVdef
  have hVl : ∀ k, LocallyIntegrable (V k) volume := fun k =>
    ((hPQ.memLp_df k).locallyIntegrable one2).sub ((hPQ'.memLp_df k).locallyIntegrable one4)
  have hVQ : ∀ k, V k =ᵐ[volume] fun x => Q' k x - Q k x := fun k => by
    filter_upwards [hPQ.add k, hPQ'.add k] with x hx hy
    simp only [hVdef]
    linarith
  have hcurl : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, (fderiv ℝ ψ x (e 0) * V 1 x - fderiv ℝ ψ x (e 1) * V 0 x) = 0 := by
    intro ψ hψ hc
    have hint : ∀ (i : Fin 2) (f : Plane → ℝ), LocallyIntegrable f volume →
        Integrable fun x => fderiv ℝ ψ x (e i) * f x := by
      intro i f hf
      have hg : Continuous fun x => fderiv ℝ ψ x (e i) :=
        (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
      simpa only [smul_eq_mul] using
        hf.integrable_smul_left_of_hasCompactSupport hg (hc.fderiv_apply ℝ (e i))
    have iQ : ∀ (W : Fin 2 → Plane → ℝ), (∀ k, LocallyIntegrable (W k) volume) →
        Integrable fun x => fderiv ℝ ψ x (e 0) * W 1 x - fderiv ℝ ψ x (e 1) * W 0 x :=
      fun W hW => (hint 0 _ (hW 1)).sub (hint 1 _ (hW 0))
    have e1 : ∫ x, (fderiv ℝ ψ x (e 0) * V 1 x - fderiv ℝ ψ x (e 1) * V 0 x) =
        ∫ x, ((fderiv ℝ ψ x (e 0) * Q' 1 x - fderiv ℝ ψ x (e 1) * Q' 0 x) -
          (fderiv ℝ ψ x (e 0) * Q 1 x - fderiv ℝ ψ x (e 1) * Q 0 x)) := by
      refine integral_congr_ae ?_
      filter_upwards [hVQ 0, hVQ 1] with x h0 h1
      rw [h0, h1]
      ring
    rw [e1, integral_sub (iQ Q' fun k => (hPQ'.memLp_cf k).locallyIntegrable one4)
      (iQ Q fun k => (hPQ.memLp_cf k).locallyIntegrable one2), hPQ'.curl_free ψ hψ hc,
      hPQ.curl_free ψ hψ hc, sub_zero]
  have hcurl1 : ∀ k : Fin 2, V k =ᵐ[volume] 0 := by
    have harm : ∀ (W : Fin 2 → Plane → ℝ), (∀ k, LocallyIntegrable (W k) volume) →
        (∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          ∫ x, W 0 x * lap e ψ x = 0) →
        (W 0 = V 0 ∨ W 0 = V 1) → W 0 =ᵐ[volume] 0 := by
      intro W _ hΔ hW
      obtain ⟨i, hi⟩ : ∃ i, W 0 = V i := hW.elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
      refine ae_eq_zero_of_weakly_harmonic_add (p₁ := 2) (p₂ := 4) (p₃ := 2) one2
        ENNReal.ofNat_ne_top one4 ENNReal.ofNat_ne_top one2 ENNReal.ofNat_ne_top
        (hPQ.memLp_df i) (hPQ'.memLp_df i).neg MemLp.zero
        (Eventually.of_forall fun x => ?_) hΔ
      simp only [hi, hVdef, Pi.neg_apply, Pi.zero_apply, add_zero, sub_eq_add_neg]
    intro k
    fin_cases k
    · refine harm V hVl (fun ψ hψ hc => ?_) (Or.inl rfl)
      exact integral_mul_lap_eq_zero one2 hVl one4 hPQ.memLp_df hPQ'.memLp_df (fun _ => rfl)
        hPQ.div_free hPQ'.div_free hcurl hψ hc
    · -- rotate the field by interchanging the coordinates of the field
      refine harm (fun _ => V 1) (fun _ => hVl 1) (fun ψ hψ hc => ?_) (Or.inr rfl)
      set d : Fin 2 → Plane → ℝ := fun i x => fderiv ℝ ψ x (e i) with hd
      have hds : ∀ i, ContDiff ℝ ∞ (d i) := fun i =>
        (hψ.fderiv_right (m := ∞) (by exact_mod_cast le_rfl)).clm_apply contDiff_const
      have hdc : ∀ i, HasCompactSupport (d i) := fun i => hc.fderiv_apply ℝ (e i)
      have hint : ∀ (i j : Fin 2) (f : Plane → ℝ), LocallyIntegrable f volume →
          Integrable fun x => fderiv ℝ (d i) x (e j) * f x := fun i j _ hf =>
        low_integrable hψ hc i j hf
      have hsymm : ∀ x, fderiv ℝ (d 0) x (e 1) = fderiv ℝ (d 1) x (e 0) := low_symm hψ
      have hdiv : ∫ x, (fderiv ℝ (d 1) x (e 0) * V 0 x + fderiv ℝ (d 1) x (e 1) * V 1 x) = 0 := by
        have i1 : ∀ (W : Fin 2 → Plane → ℝ), (∀ k, LocallyIntegrable (W k) volume) →
            Integrable fun x =>
              fderiv ℝ (d 1) x (e 0) * W 0 x + fderiv ℝ (d 1) x (e 1) * W 1 x :=
          fun W hW => (hint 1 0 _ (hW 0)).add (hint 1 1 _ (hW 1))
        have e1 : (fun x => fderiv ℝ (d 1) x (e 0) * V 0 x + fderiv ℝ (d 1) x (e 1) * V 1 x) =
            fun x => (fderiv ℝ (d 1) x (e 0) * P 0 x + fderiv ℝ (d 1) x (e 1) * P 1 x) -
              (fderiv ℝ (d 1) x (e 0) * P' 0 x + fderiv ℝ (d 1) x (e 1) * P' 1 x) := by
          funext x
          simp only [hVdef]
          ring
        rw [e1, integral_sub (i1 P fun k => (hPQ.memLp_df k).locallyIntegrable one2)
          (i1 P' fun k => (hPQ'.memLp_df k).locallyIntegrable one4),
          hPQ.div_free _ (hds 1) (hdc 1), hPQ'.div_free _ (hds 1) (hdc 1), sub_zero]
      have hcu := hcurl _ (hds 0) (hdc 0)
      have e1 : (fun x => V 1 x * lap e ψ x) = fun x =>
          (fderiv ℝ (d 1) x (e 0) * V 0 x + fderiv ℝ (d 1) x (e 1) * V 1 x) +
          (fderiv ℝ (d 0) x (e 0) * V 1 x - fderiv ℝ (d 0) x (e 1) * V 0 x) := by
        funext x
        rw [hsymm x]
        simp only [lap, Fin.sum_univ_two, hd]
        ring
      rw [e1, integral_add, hdiv, hcu, add_zero]
      · exact (hint 1 0 _ (hVl 0)).add (hint 1 1 _ (hVl 1))
      · exact (hint 0 0 _ (hVl 1)).sub (hint 0 1 _ (hVl 0))
  have hPP : P k =ᵐ[volume] P' k := by
    filter_upwards [hcurl1 k] with x hx
    exact sub_eq_zero.1 hx
  rw [eLpNorm_congr_ae hPP]
  exact (hb k).1

/-- The `L⁴` norm of `ℙ^df B(S)` is bounded on `𝔈(S)`. -/
theorem exists_low {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) : ∃ K : ℝ≥0,
    ∀ (Y : FEConfig) (B : HConn) (ψ : HPlane → ℂ), IsSmoothExt lam S Y B ψ →
      ∃ b c : Fin 2 → Plane → ℝ, IsHelmholtz 4 (fun k x => B (S, x) (ex k)) b c ∧
        ∀ k, eLpNorm (b k) 4 volume ≤ K := by
  obtain ⟨Kg, hKg⟩ := gradInvLap_L4
  obtain ⟨Kd, hKd⟩ := exists_df_two_four
  obtain ⟨K4, h4⟩ := exists_isHelmholtz (p := 4) (by norm_num) ENNReal.ofNat_ne_top
  obtain ⟨M, hM0, hM⟩ := exists_scalar_bound hlam S
  obtain ⟨C2, hC2⟩ := covD_slice_le 2 le_rfl
  obtain ⟨C4, hC4⟩ := covD_slice_le 4 (by norm_num)
  obtain ⟨Cc, hCc⟩ := charge_bound
  set m : ℝ≥0∞ := ENNReal.ofReal (M * S ^ (-(1 / 8) : ℝ)) with hm
  set D : ℝ≥0∞ := ENNReal.ofReal (2 * S ^ (-(1 / 2) : ℝ)) with hD
  set F : ℝ≥0∞ := ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) with hF
  set d2 : ℝ≥0∞ := ENNReal.ofReal (S ^ (-(-((2 : ℝ≥0∞)⁻¹).toReal + 1 / 2))) * (C2 * D) with hd2
  set d4 : ℝ≥0∞ := ENNReal.ofReal (S ^ (-(-((4 : ℝ≥0∞)⁻¹).toReal + 1 / 2))) * (C4 * D) with hd4
  set W : ℝ≥0∞ := Cc * (ENNReal.ofReal (2 * lam ^ (-(1 / 2) : ℝ) * S ^ (-(1 / 2) : ℝ)) + D)
    with hW
  set V1 : ℝ≥0∞ := W * F + 2 * (d2 * d2) with hV1
  set V2 : ℝ≥0∞ := (1 + m ^ 2) * F + 2 * (d4 * d4) with hV2
  set Z : ℝ≥0∞ := Kg * (V1 + V2) + Kd * (2 * (m * d4)) with hZ
  have hd2t : d2 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
  have hd4t : d4 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
  have hWt : W ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
  have hmt : m ≠ ⊤ := ENNReal.ofReal_ne_top
  have hFt : F ≠ ⊤ := ENNReal.ofReal_ne_top
  have hV1t : V1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hWt hFt,
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.mul_ne_top hd2t hd2t)⟩
  have hV2t : V2 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.pow_ne_top hmt⟩) hFt,
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.mul_ne_top hd4t hd4t)⟩
  have hZt : Z ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.add_ne_top.2 ⟨hV1t, hV2t⟩), ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.mul_ne_top hmt hd4t))⟩
  refine ⟨Z.toNNReal, fun Y B ψ h => ?_⟩
  rw [ENNReal.coe_toNNReal hZt]
  have hSm : S ∈ Ioc 0 S := ⟨hS, le_rfl⟩
  obtain ⟨Y0, hY⟩ := Magnetic.exists_isSlice hlam h hSm
  obtain ⟨-, -, -, hDY, -⟩ := h.basic hlam
  obtain ⟨S', hSS', h'⟩ := h.exists_longer hlam
  obtain ⟨hS', -, hF', -, -⟩ := h'.basic hlam
  have hf := h'.toFlow
  have hSS : S ∈ Ioo 0 S' := ⟨hS, hSS'⟩
  have hmag : Y0.F = mag B S := hY.F_eq
  have hFb : eLpNorm Y0.F 2 volume ≤ F := by
    rw [hmag]
    refine (eLpNorm_mag_le h hSm).trans ?_
    exact (h.basic hlam).2.2.1
  have hφc : Continuous Y0.φ := by
    rw [hY.scalar]
    exact (contDiff_slice hf.smooth hSS).continuous
  have hφm : ∀ᵐ x, ‖Y0.φ x‖ₑ ≤ m := by
    have h1 : eLpNorm Y0.φ ⊤ volume ≤ m := by
      rw [hY.scalar]
      exact hM Y B ψ h S hSm
    rw [eLpNorm_exponent_top hφc.aestronglyMeasurable] at h1
    filter_upwards [eNorm_ae_le_eLpNormEssSup Y0.φ volume] with x hx
    exact hx.trans h1
  have hD2 : ∀ j, eLpNorm (Y0.Dφ j) 2 volume ≤ d2 := fun j => by
    rw [hY.Dφ]
    exact (hC2 S' Y B ψ hS' hf hF' S hSS j).trans
      (mul_le_mul_right (mul_le_mul_right hDY _) _)
  have hD4 : ∀ j, eLpNorm (Y0.Dφ j) 4 volume ≤ d4 := fun j => by
    rw [hY.Dφ]
    exact (hC4 S' Y B ψ hS' hf hF' S hSS j).trans
      (mul_le_mul_right (mul_le_mul_right hDY _) _)
  have hDm : ∀ j, AEStronglyMeasurable (Y0.Dφ j) volume := fun j =>
    (Y0.memLp_Dφ j).aestronglyMeasurable
  -- the charge density
  have hρ : eLpNorm (fun x => 1 - ‖Y0.φ x‖ ^ 2) 2 volume ≤ W := by
    have h1 := hCc (1 / 2) lam S' Y B ψ le_rfl hlam hS' h'.mem hf
    have hYρ := (MemE.bounds le_rfl hlam hS h.mem).2.2.2.2
    have hcont : ∀ r ∈ Ioo 0 S', eLpNorm (fun x : Plane => 1 - ‖ψ (r, x)‖ ^ 2) 2 volume ≤
        Cc * (eLpNorm (fun x => 1 - ‖Y.φ x‖ ^ 2) 2 volume + ∑ j, eLpNorm (Y.Dφ j) 2 volume) :=
      fun r hr => (le_iSup₂ (f := fun r (_ : r ∈ Ioo 0 S') =>
        eLpNorm (fun x : Plane => 1 - ‖ψ (r, x)‖ ^ 2) 2 volume) r hr).trans h1
    rw [hY.scalar]
    exact (hcont S hSS).trans (mul_le_mul_right (add_le_add hYρ hDY) _)
  have hρm : AEStronglyMeasurable (fun x => 1 - ‖Y0.φ x‖ ^ 2) volume :=
    (continuous_const.sub (hφc.norm.pow 2)).aestronglyMeasurable
  have hFm : AEStronglyMeasurable Y0.F volume :=
    ((Y0.memLp_da 0 1).sub (Y0.memLp_da 1 0)).aestronglyMeasurable
  -- the vorticity
  set u : Plane → ℝ := fun x => (1 - ‖Y0.φ x‖ ^ 2) * Y0.F x with hu
  set v : Plane → ℝ := fun x => 2 * (conj (Y0.Dφ 0 x) * Y0.Dφ 1 x).im with hv
  have hum : AEStronglyMeasurable u volume := hρm.mul hFm
  have hwm : AEStronglyMeasurable (fun x => conj (Y0.Dφ 0 x) * Y0.Dφ 1 x) volume :=
    (Complex.continuous_conj.comp_aestronglyMeasurable (hDm 0)).mul (hDm 1)
  have hvm : AEStronglyMeasurable v volume :=
    (Complex.continuous_im.comp_aestronglyMeasurable hwm).const_mul 2
  have hvort : Y0.vort = u + v := rfl
  have h442 : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_add,
      ENNReal.inv_two_add_inv_two, mul_one]⟩
  have hvb : ∀ (p q : ℝ≥0∞) [ENNReal.HolderTriple q q p], 1 ≤ p → ∀ d : ℝ≥0∞,
      (∀ j, eLpNorm (Y0.Dφ j) q volume ≤ d) → eLpNorm v p volume ≤ 2 * (d * d) := by
    intro p q _ _ d hd
    have h1 : eLpNorm v p volume ≤
        2 * eLpNorm ((fun x => ‖Y0.Dφ 0 x‖) • fun x => ‖Y0.Dφ 1 x‖) p volume := by
      have h2 : eLpNorm v p volume ≤
          eLpNorm ((2 : ℝ) • ((fun x => ‖Y0.Dφ 0 x‖) • fun x => ‖Y0.Dφ 1 x‖)) p volume := by
        refine eLpNorm_mono hvm fun x => ?_
        change ‖2 * (conj (Y0.Dφ 0 x) * Y0.Dφ 1 x).im‖ ≤ ‖2 * (‖Y0.Dφ 0 x‖ * ‖Y0.Dφ 1 x‖)‖
        rw [norm_mul, norm_mul (2 : ℝ), norm_mul ‖Y0.Dφ 0 x‖, norm_norm, norm_norm]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine (Complex.abs_im_le_norm _).trans_eq ?_
        rw [norm_mul, RCLike.norm_conj]
      refine h2.trans_eq ?_
      rw [eLpNorm_const_smul, Real.eNorm_of_nonneg zero_le_two, ENNReal.ofReal_ofNat]
    refine h1.trans (mul_le_mul_right ?_ _)
    refine (eLpNorm_smul_le_mul_eLpNorm (p := q) (q := q) (hDm 0).norm (hDm 1).norm).trans ?_
    rw [eLpNorm_norm _ (hDm 0), eLpNorm_norm _ (hDm 1)]
    exact mul_le_mul' (hd 0) (hd 1)
  have hu1 : eLpNorm u 1 volume ≤ W * F := by
    refine (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hρm hFm).trans ?_
    exact mul_le_mul' hρ hFb
  have hu2 : eLpNorm u 2 volume ≤ (1 + m ^ 2) * F := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 hum (c := 1 + m ^ 2) (g := Y0.F) ?_).trans
      (mul_le_mul_right hFb _)
    filter_upwards [hφm] with x hx
    have h1 : ‖(1 : ℝ) - ‖Y0.φ x‖ ^ 2‖ₑ ≤ 1 + m ^ 2 := by
      refine eNorm_sub_le.trans (add_le_add (by simp) ?_)
      rw [eNorm_pow, eNorm_norm]
      exact pow_le_pow_left' hx 2
    rw [hu]
    simp only [eNorm_mul]
    exact mul_le_mul_left h1 _
  have hv1 : eLpNorm v 1 volume ≤ 2 * (d2 * d2) := hvb 1 2 le_rfl d2 hD2
  have hv2 : eLpNorm v 2 volume ≤ 2 * (d4 * d4) := hvb 2 4 one_le_two d4 hD4
  have hV1b : eLpNorm Y0.vort 1 volume ≤ V1 := by
    rw [hvort]
    exact (eLpNorm_add_le le_rfl).trans (add_le_add hu1 hv1)
  have hV2b : eLpNorm Y0.vort 2 volume ≤ V2 := by
    rw [hvort]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add hu2 hv2)
  have hvortm : AEStronglyMeasurable Y0.vort volume := by
    rw [hvort]
    exact hum.add hvm
  have mv1 : MemLp Y0.vort 1 volume :=
    (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 (hV1b.trans_lt hV1t.lt_top)
  have mv2 : MemLp Y0.vort 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hV2b.trans_lt hV2t.lt_top)
  -- the current
  have hJm : ∀ k, AEStronglyMeasurable (Y0.current k) volume := fun k =>
    Complex.continuous_im.comp_aestronglyMeasurable
      ((Complex.continuous_conj.comp_aestronglyMeasurable hφc.aestronglyMeasurable).mul (hDm k))
  have hJb : ∀ (p : ℝ≥0∞) (d : ℝ≥0∞), (∀ j, eLpNorm (Y0.Dφ j) p volume ≤ d) → ∀ k,
      eLpNorm (Y0.current k) p volume ≤ m * d := by
    intro p d hd k
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (hJm k) (c := m) (g := Y0.Dφ k) ?_).trans
      (mul_le_mul_right (hd k) _)
    filter_upwards [hφm] with x hx
    have h1 : ‖Y0.current k x‖ₑ ≤ ‖Y0.φ x‖ₑ * ‖Y0.Dφ k x‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [FEConfig.current, Real.norm_eq_abs]
      exact (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj])
    exact h1.trans (mul_le_mul_left hx _)
  have mJ2 : ∀ k, MemLp (Y0.current k) 2 volume := fun k =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
      ((hJb 2 d2 hD2 k).trans_lt (ENNReal.mul_lt_top hmt.lt_top hd2t.lt_top))
  have mJ4 : ∀ k, MemLp (Y0.current k) 4 volume := fun k =>
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2
      ((hJb 4 d4 hD4 k).trans_lt (ENNReal.mul_lt_top hmt.lt_top hd4t.lt_top))
  obtain ⟨P, Q, hPQ, hPb⟩ := hKd Y0.current mJ2 mJ4
  obtain ⟨b, c, hbc, -⟩ := h4 Y0.a Y0.memLp_a
  have hzero : IsHelmholtz (4 / 3) (0 : Fin 2 → Plane → ℝ) 0 0 :=
    ⟨fun _ => MemLp.zero, fun _ => MemLp.zero, fun _ => Eventually.of_forall fun _ => by simp,
      fun _ _ _ => by simp, fun _ _ _ => by simp⟩
  have hbs := modified_biot_savart Y0 (J₁ := Y0.current) (J₂ := 0) hbc
    (fun k => Eventually.of_forall fun _ => by simp) hPQ hzero
  have hPb' : ∀ k, eLpNorm (P k) 4 volume ≤ Kd * (2 * (m * d4)) := fun k => by
    refine (hPb k).trans (mul_le_mul_right ?_ _)
    rw [Fin.sum_univ_two, two_mul]
    exact add_le_add (hJb 4 d4 hD4 0) (hJb 4 d4 hD4 1)
  have hGb : ∀ k, eLpNorm (gradInvLap k Y0.vort) 4 volume ≤ Kg * (V1 + V2) := fun k =>
    (hKg _ k mv1 mv2).trans (mul_le_mul_right (add_le_add hV1b hV2b) _)
  have hGm : ∀ k, AEStronglyMeasurable (gradInvLap k Y0.vort) volume := by
    intro k
    have : AEStronglyMeasurable (fun z : Plane × Plane => newtonGrad k (z.1 - z.2) * Y0.vort z.2)
        (volume.prod volume) := by
      refine AEStronglyMeasurable.mul ?_ hvortm.comp_snd
      have hk : Measurable fun x : Plane => x k := (PiLp.continuous_apply 2 _ k).measurable
      have hng : Measurable (newtonGrad k) := by
        have e1 : newtonGrad k = fun x => (2 * Real.pi)⁻¹ * (x k / ‖x‖ ^ 2) := by
          funext x
          rfl
        rw [e1]
        exact (hk.div (measurable_norm.pow_const 2)).const_mul _
      exact (hng.comp measurable_sub).aestronglyMeasurable
    exact this.integral_prod_right'
  have hPm : ∀ k, AEStronglyMeasurable (P k) volume := fun k =>
    (hPQ.memLp_df k).aestronglyMeasurable
  have hbb : ∀ k, eLpNorm (b k) 4 volume ≤ Z := by
    have one4 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
    intro k
    fin_cases k
    · have e1 : b 0 =ᵐ[volume] (-gradInvLap 1 Y0.vort) - P 0 := by
        filter_upwards [hbs.1] with x hx
        simp [hx]
      change eLpNorm (b 0) 4 volume ≤ Z
      rw [eLpNorm_congr_ae e1]
      refine (eLpNorm_sub_le one4).trans ?_
      rw [eLpNorm_neg]
      exact add_le_add (hGb 1) (hPb' 0)
    · have e1 : b 1 =ᵐ[volume] gradInvLap 0 Y0.vort - P 1 := by
        filter_upwards [hbs.2] with x hx
        simp [hx]
      change eLpNorm (b 1) 4 volume ≤ Z
      rw [eLpNorm_congr_ae e1]
      exact (eLpNorm_sub_le one4).trans (add_le_add (hGb 0) (hPb' 1))
  have ha : (fun k x => B (S, x) (ex k)) = Y0.a := by
    funext k x
    rw [hY.a]
  exact ⟨b, c, ha ▸ hbc, hbb⟩

end Magnetic.CaloricBound
