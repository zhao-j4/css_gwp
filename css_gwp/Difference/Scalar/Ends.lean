module

public import css_gwp.Tension.Defs
public import css_gwp.Paradifferential.Defs
import css_gwp.Tension.Main.Envelopes
import css_gwp.Tension.Main.Slices
import css_gwp.Caloric.DyadicSmoothing.Tools
import css_gwp.Caloric.GradientSmoothing.L2
import css_gwp.Caloric.SmoothExt
import css_gwp.Caloric.Energy
import css_gwp.Magnetic.MagneticInterpolation
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Gauge.Bounds.Common
import css_gwp.Tension.Main.Endpoint
import css_gwp.Tension.Main.FieldBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Bounds at `s = S` for one solution

Uniform bounds for the covariant derivatives of `φ(t, S)` and of the Schrödinger tension field
`CSS(t, S)` of a smooth solution, and the interpolation which turns `L²` bounds into `L^p` bounds.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- `‖𝐃_J u‖_{L^p}`, `2 ≤ p ≤ ∞`, `|J| = n`, from `L²` bounds for the orders `n, n+1, n+2`. -/
theorem exists_eLpNorm_iterCovD_interp_le : ∃ C : ℝ≥0, ∀ (a : Plane → Plane →L[ℝ] ℝ)
    (u : Plane → ℂ), ContDiff ℝ ∞ a → ContDiff ℝ ∞ u → ∀ (n : ℕ) (p M : ℝ≥0∞), 2 ≤ p →
    (∀ J : List (Fin 2), n ≤ J.length → J.length ≤ n + 2 →
      eLpNorm (iterCovD a e J u) 2 volume ≤ M) →
    ∀ J : List (Fin 2), J.length = n →
      eLpNorm (iterCovD a e J u) p volume ≤ C * (2 ^ n * 4) * M := by
  obtain ⟨C, hC⟩ := magnetic_Lp_interpolation
  refine ⟨C + 1, fun a u ha hu n p M hp hM J hJ => ?_⟩
  have h0 : ((C + 1 : ℝ≥0) : ℝ≥0∞) * (2 ^ n * 4) ≠ 0 :=
    mul_ne_zero (by simp) (mul_ne_zero (pow_ne_zero _ two_ne_zero) four_ne_zero)
  rcases eq_or_ne M ⊤ with rfl | hMt
  · rw [ENNReal.mul_top h0]
    exact le_top
  have hA : MemLpLoc a 2 := fun K hK => by
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn ha.continuous.continuousOn
    exact MemLp.of_bound ha.continuous.aestronglyMeasurable N
      (ae_restrict_of_forall_mem hK.measurableSet hN)
  set U : List (Fin 2) → Plane → ℂ := fun J => iterCovD a e J u with hU
  have hjet : ∀ m, n ≤ m → m ≤ n + 2 → jetNorm U m 2 ≤ 2 ^ m * M := by
    intro m h1 h2
    refine (Finset.sum_le_card_nsmul _ _ M fun K _ =>
      hM (List.ofFn K) (by simpa) (by simpa)).trans_eq ?_
    simp
  have hfin : ∀ m, n ≤ m → m ≤ n + 2 → jetNorm U m 2 < ⊤ := fun m h1 h2 =>
    (hjet m h1 h2).trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofNat_lt_top)
      hMt.lt_top)
  have h := hC a u U n p hA (isCovJet_of_contDiff ha hu (n + 2)) hp hfin
  have h1 : eLpNorm (iterCovD a e J u) p volume ≤ jetNorm U n p := by
    subst hJ
    have e : U (List.ofFn fun i => J.get i) = iterCovD a e J u := by
      simp only [hU, List.ofFn_get]
    rw [← e]
    exact Finset.single_le_sum (f := fun K : Fin J.length → Fin 2 =>
      eLpNorm (U (List.ofFn K)) p volume) (fun _ _ => zero_le) (Finset.mem_univ _)
  set Z : ℝ≥0∞ := 2 ^ n * 4 * M with hZ
  have hZn : ∀ m, n ≤ m → m ≤ n + 2 → jetNorm U m 2 ≤ Z := by
    intro m hm1 hm2
    refine (hjet m hm1 hm2).trans (mul_le_mul' ?_ le_rfl)
    have : (2 : ℝ≥0∞) ^ (n + 2) = 2 ^ n * 4 := by
      rw [pow_add]
      norm_num
    rw [← this]
    exact pow_le_pow_right₀ one_le_two hm2
  set θ := (p⁻¹).toReal with hθ
  have hθ0 : 0 ≤ θ := ENNReal.toReal_nonneg
  have hθ2 : θ ≤ 1 / 2 := by
    have h := ENNReal.toReal_mono (by norm_num) (ENNReal.inv_le_inv.2 hp)
    rwa [ENNReal.toReal_inv 2, ENNReal.toReal_ofNat, ← hθ, ← one_div] at h
  refine h1.trans (h.trans ?_)
  rw [mul_assoc, mul_assoc, ← hZ]
  refine mul_le_mul' (ENNReal.coe_le_coe.2 le_self_add) ?_
  calc jetNorm U n 2 ^ (1 / 2 + θ) * jetNorm U (n + 2) 2 ^ (1 / 2 - θ)
      ≤ Z ^ (1 / 2 + θ) * Z ^ (1 / 2 - θ) :=
        mul_le_mul' (ENNReal.rpow_le_rpow (hZn n le_rfl (by omega)) (by linarith))
          (ENNReal.rpow_le_rpow (hZn (n + 2) (by omega) le_rfl) (by linarith))
    _ = Z := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by linarith),
          show 1 / 2 + θ + (1 / 2 - θ) = 1 by ring, ENNReal.rpow_one]

/-- The slices at heat-time `S` of a smooth solution are smooth. -/
theorem IsSmoothDP.contDiff_slices_end {lam T S t : ℝ} {A : DConn} {φ : DSpace → ℂ}
    {X : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X) (hS : 0 < S) (ht : t ∈ Ioo 0 T) :
    ContDiff ℝ ∞ (A.slice t S) ∧ ContDiff ℝ ∞ (dslice φ t S) := by
  have hSI : S ∈ Icc 0 S := right_mem_Icc.2 hS.le
  have htI := Ioo_subset_Icc_self ht
  refine ⟨?_, contDiff_slice_box h.smooth_φ hSI htI⟩
  have h1 : ContDiffOn ℝ ∞ (fun w : HPlane => A (S, w)) (slab T) :=
    h.smooth_A.comp (contDiff_prodMk_right S).contDiffOn
      fun _ hw => ⟨hSI, Ioo_subset_Icc_self hw.1, hw.2⟩
  have hatS : ContDiffOn ℝ ∞ (A.atS S) (slab T) := h1.clm_comp contDiffOn_const
  exact contDiff_sliceA hatS ht

/-- The derivatives of `φ(t, S)` of order `1 ≤ n ≤ 6` are bounded in `L²`, uniformly. -/
theorem exists_eLpNorm_iterCovD_end_le {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) : ∃ C : ℝ≥0,
    ∀ (T : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (t : ℝ),
    IsSmoothDP lam T S A φ X → t ∈ Ioo 0 T → ∀ J : List (Fin 2), J ≠ [] → J.length ≤ 6 →
    eLpNorm (iterCovD (A.slice t S) e J (dslice φ t S)) 2 volume ≤ C := by
  choose Cg hCg using covD_smoothing_two
  set M : ℝ≥0∞ := ∑ m ∈ Finset.range 6,
    (ENNReal.ofReal (S ^ ((m : ℝ) / 2)))⁻¹ * (Cg m * ENNReal.ofReal (2 * S ^ (-(1 / 2) : ℝ)))
    with hM
  have hw : ∀ m : ℕ, ENNReal.ofReal (S ^ ((m : ℝ) / 2)) ≠ 0 := fun m =>
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hS _)).ne'
  have hMt : M ≠ ⊤ := ENNReal.sum_ne_top.2 fun m _ => ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.2 (hw m)) (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
  refine ⟨M.toNNReal, fun T A φ X t h ht J hJ hJ6 => ?_⟩
  rw [ENNReal.coe_toNNReal hMt]
  have hT : 0 < T := ht.1.trans ht.2
  have htI := Ioo_subset_Icc_self ht
  obtain ⟨B, ψ, hext, hq, -⟩ := h.exists_sliceGauge hlam hT hS htI
  obtain ⟨J', j, rfl⟩ : ∃ J' j, J = J' ++ [j] :=
    ⟨J.dropLast, J.getLast hJ, (List.dropLast_append_getLast hJ).symm⟩
  set m := J'.length with hm
  have hm6 : m < 6 := by
    rw [List.length_append] at hJ6
    simpa [hm] using hJ6
  obtain ⟨S', hSS', hext'⟩ := hext.exists_longer hlam
  have hS' : 0 < S' := hS.trans hSS'
  have hb := (hCg m S' (X t 0) B ψ hS' hext'.toFlow (hext'.basic hlam).2.2.1 j).1
  have hD : ∑ i, eLpNorm ((X t 0).Dφ i) 2 volume ≤ ENNReal.ofReal (2 * S ^ (-(1 / 2) : ℝ)) :=
    (hext.basic hlam).2.2.2.1
  have h1 := (le_supNorm (g := parNorm B 0 m 2 (covD B (ex j) ψ)) (I := Ioo 0 S')
    ⟨hS, hSS'⟩).trans (hb.trans (mul_le_mul' le_rfl hD))
  have h2 : ENNReal.ofReal (S ^ ((m : ℝ) / 2)) *
      eLpNorm (iterCovD (A.slice t S) e (J' ++ [j]) (dslice φ t S)) 2 volume ≤
      Cg m * ENNReal.ofReal (2 * S ^ (-(1 / 2) : ℝ)) := by
    refine le_trans ?_ h1
    unfold parNorm
    rw [zero_add]
    refine mul_le_mul' le_rfl ?_
    obtain ⟨K, hK⟩ : ∃ K : Fin m → Fin 2, List.ofFn K = J' := ⟨J'.get, List.ofFn_get J'⟩
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun K : Fin m → Fin 2 => eLpNorm (fun x : Plane =>
        iterCovD B ex (List.ofFn K) (covD B (ex j) ψ) (S, x)) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ K))
    have e : (fun x : Plane => iterCovD B ex (List.ofFn K) (covD B (ex j) ψ) (S, x)) =
        fun x => iterCovD B ex (J' ++ [j]) ψ (S, x) := by
      funext x
      rw [hK, iterCovD_append]
      rfl
    rw [e, hq.eLpNorm_iterCovD (right_mem_Ioc.2 hS)]
  have h3 : eLpNorm (iterCovD (A.slice t S) e (J' ++ [j]) (dslice φ t S)) 2 volume ≤
      (ENNReal.ofReal (S ^ ((m : ℝ) / 2)))⁻¹ *
        (Cg m * ENNReal.ofReal (2 * S ^ (-(1 / 2) : ℝ))) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl h2)
    rw [← mul_assoc, ENNReal.inv_mul_cancel (hw m) ENNReal.ofReal_ne_top, one_mul]
  exact h3.trans (Finset.single_le_sum (f := fun m : ℕ =>
    (ENNReal.ofReal (S ^ ((m : ℝ) / 2)))⁻¹ * (Cg m * ENNReal.ofReal (2 * S ^ (-(1 / 2) : ℝ))))
    (fun _ _ => zero_le) (Finset.mem_range.2 hm6))

/-- `CSS(t, S)` is smooth. -/
theorem IsSmoothDP.contDiff_schrSlice_end {lam T S t : ℝ} {A : DConn} {φ : DSpace → ℂ}
    {X : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X) (hS : 0 < S) (ht : t ∈ Ioo 0 T) :
    ContDiff ℝ ∞ (schrSlice lam A φ t S) := by
  have hSI : S ∈ Icc 0 S := right_mem_Icc.2 hS.le
  have htI := Ioo_subset_Icc_self ht
  have hT : 0 < T := ht.1.trans ht.2
  rw [h.schrSlice_eq_schrBox hT hS hSI ht]
  exact contDiff_slice_box (h.smooth_schrBox hT hS) hSI htI

/-- The derivatives of `CSS(t, S)` of order `n ≤ 3` are bounded in `L²`, uniformly. -/
theorem exists_eLpNorm_iterCovD_schr_end_le {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) : ∃ C : ℝ≥0,
    ∀ (T : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (t : ℝ),
    IsSmoothDP lam T S A φ X → t ∈ Ioo 0 T → ∀ J : List (Fin 2), J.length ≤ 3 →
    eLpNorm (iterCovD (A.slice t S) e J (schrSlice lam A φ t S)) 2 volume ≤ C := by
  obtain ⟨K, hK⟩ := exists_isPathEnvelope
  obtain ⟨Kφ, hφ⟩ := exists_eLpNorm_dslice_S_top_le hlam hS
  choose Cs hCs using fun n => schr_envelope hlam K n
  set M : ℝ≥0∞ := ∑ n ∈ Finset.range 4, (ENNReal.ofReal (S ^ (-(1 / 2) + (n : ℝ) / 2)))⁻¹ *
    (Cs n * ((Kφ : ℝ≥0∞) * ENNReal.ofReal (2 * S ^ (-(1 / 2) : ℝ)) + ENNReal.ofReal S⁻¹) *
      (K * ENNReal.ofReal ((1 / 2) / S) ^ (1 / 2 : ℝ))) with hM
  have hw : ∀ n : ℕ, ENNReal.ofReal (S ^ (-(1 / 2) + (n : ℝ) / 2)) ≠ 0 := fun n =>
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hS _)).ne'
  have hMt : M ≠ ⊤ := by
    refine ENNReal.sum_ne_top.2 fun n _ => ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (hw n)) ?_
    have : ENNReal.ofReal ((1 / 2) / S) ^ (1 / 2 : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    finiteness
  refine ⟨M.toNNReal, fun T A φ X t h ht J hJ => ?_⟩
  rw [ENNReal.coe_toNNReal hMt]
  have hT : 0 < T := ht.1.trans ht.2
  have htI := Ioo_subset_Icc_self ht
  set n := J.length with hn
  have hn4 : n ∈ Finset.range 4 := Finset.mem_range.2 (by omega)
  obtain ⟨c, hc⟩ := hK lam T S A φ X t hlam hT hS h htI
  have hfull : (X t 0).fullEnergy lam ≤ ENNReal.ofReal ((1 / 2) / S) := by
    refine le_trans ?_ (le_of_lt (h.mem t htI))
    unfold FEConfig.fullEnergy
    rw [add_assoc]
    exact le_add_self
  have hcS : c S ≤ K * ENNReal.ofReal ((1 / 2) / S) ^ (1 / 2 : ℝ) :=
    hc.low_le.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hfull (by norm_num)))
  have hD : ∑ j, eLpNorm ((X t 0).Dφ j) 2 volume ≤ ENNReal.ofReal (2 * S ^ (-(1 / 2) : ℝ)) := by
    obtain ⟨B, ψ, hext, -⟩ := h.exists_sliceGauge hlam hT hS htI
    exact (hext.basic hlam).2.2.2.1
  have h1 := hCs n T S A φ X c t S hS h ht (right_mem_Ioc.2 hS) hc
  have h2 : ENNReal.ofReal (S ^ (-(1 / 2) + (n : ℝ) / 2)) *
      eLpNorm (iterCovD (A.slice t S) e J (schrSlice lam A φ t S)) 2 volume ≤
      Cs n * ((Kφ : ℝ≥0∞) * ENNReal.ofReal (2 * S ^ (-(1 / 2) : ℝ)) + ENNReal.ofReal S⁻¹) *
        (K * ENNReal.ofReal ((1 / 2) / S) ^ (1 / 2 : ℝ)) := by
    refine le_trans ?_ (h1.trans (mul_le_mul' (mul_le_mul' le_rfl
      (add_le_add (mul_le_mul' (hφ T A φ X t hT h htI) hD) le_rfl)) hcS))
    unfold pathNorm planeNorm
    refine mul_le_mul' le_rfl ?_
    obtain ⟨I, hI⟩ : ∃ I : Fin n → Fin 2, List.ofFn I = J := ⟨J.get, List.ofFn_get J⟩
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun I : Fin n → Fin 2 =>
        eLpNorm (iterCovD (A.slice t S) e (List.ofFn I) (schrSlice lam A φ t S)) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ I))
    rw [hI]
  have h3 : eLpNorm (iterCovD (A.slice t S) e J (schrSlice lam A φ t S)) 2 volume ≤
      (ENNReal.ofReal (S ^ (-(1 / 2) + (n : ℝ) / 2)))⁻¹ *
        (Cs n * ((Kφ : ℝ≥0∞) * ENNReal.ofReal (2 * S ^ (-(1 / 2) : ℝ)) + ENNReal.ofReal S⁻¹) *
          (K * ENNReal.ofReal ((1 / 2) / S) ^ (1 / 2 : ℝ))) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl h2)
    rw [← mul_assoc, ENNReal.inv_mul_cancel (hw n) ENNReal.ofReal_ne_top, one_mul]
  exact h3.trans (Finset.single_le_sum (f := fun n : ℕ =>
    (ENNReal.ofReal (S ^ (-(1 / 2) + (n : ℝ) / 2)))⁻¹ *
    (Cs n * ((Kφ : ℝ≥0∞) * ENNReal.ofReal (2 * S ^ (-(1 / 2) : ℝ)) + ENNReal.ofReal S⁻¹) *
      (K * ENNReal.ofReal ((1 / 2) / S) ^ (1 / 2 : ℝ)))) (fun _ _ => zero_le) hn4)

end Magnetic
