module

public import css_gwp.Tension.TimeRegularity.Elec
import css_gwp.Tension.TimeRegularity.TimeDeriv
import css_gwp.Paradifferential.Box.Slices
import css_gwp.Paradifferential.Tension
import css_gwp.Magnetic.Covariant.Iterated

/-!
# Section 6: bounds for the fields of a smooth solution of (dP-CSS)

The regularity of smooth solutions of (dP-CSS) used to set up the estimates for the tension fields.

## Main statements

* `IsSmoothDP.elec_bound`: the electric field `F_{tj}` is bounded in `L²_x`, uniformly in `(t, s)`.
* `IsSmoothDP.schr_bound`: the Schrödinger tension field is bounded.
* `IsSmoothDP.tension_trace`: the tension fields tend to `0` in `L²_loc` as `s → 0⁺`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- The electric field of a smooth solution is bounded in `L²_x`, uniformly in `t` and `s`. -/
theorem IsSmoothDP.elec_bound {lam T S : ℝ} (hlam : 0 < lam) (hS : 0 < S) {A : DConn}
    {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ t ∈ Ioo 0 T, ∀ s ∈ Ioo 0 S, ∀ j,
      eLpNorm (A.elec t s j) 2 volume ≤ M := by
  -- the sign of `lam` plays no role
  have := hlam
  rcases le_or_gt T 0 with hT | hT
  · exact ⟨0, ENNReal.zero_ne_top, fun t ht => absurd (ht.1.trans ht.2) hT.not_gt⟩
  choose M hM hb using fun j => h.exists_eLpNorm_elecBox_le hT hS j
  refine ⟨∑ j, M j, ENNReal.sum_ne_top.2 fun j _ => hM j, fun t ht s hs j => ?_⟩
  have e1 : A.elec t s j = fun x => elecBox T S A j (s, (t, x)) :=
    funext fun x => h.elec_eq (Ioo_subset_Icc_self hs) ht j x
  rw [e1]
  exact (hb j t ht s hs).trans (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))

/-- The Schrödinger tension field of a smooth solution is bounded. -/
theorem IsSmoothDP.schr_bound {lam T S : ℝ} (hlam : 0 < lam) (hS : 0 < S) {A : DConn}
    {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X) :
    ∃ M : ℝ, ∀ t ∈ Ioo 0 T, ∀ s ∈ Ioo 0 S, ∀ x, ‖schrSlice lam A φ t s x‖ ≤ M := by
  have := hlam
  rcases le_or_gt T 0 with hT | hT
  · exact ⟨0, fun t ht => absurd (ht.1.trans ht.2) hT.not_gt⟩
  obtain ⟨K, hK⟩ := h.exists_norm_dt_le hT hS
  obtain ⟨Ka, hKa0, hKa⟩ := (h.hinf_connT.cb hT hS).exists_bound_closed hT hS
  obtain ⟨B0, hB0, hφ⟩ := h.exists_norm_boxDs_le hS []
  choose B2 _ hD2 using fun j : Fin 2 => h.exists_norm_boxDs_le hS [j, j]
  refine ⟨K + Ka * B0 + (∑ j, B2 j) + |lam / 2| * (1 + B0 ^ 2) * B0, fun t ht s hs x => ?_⟩
  have hsI := Ioo_subset_Icc_self hs
  rw [h.schrSlice_eq hT hS hsI ht x]
  have hz : ((s, (t, x)) : DSpace) ∈ dboxClosed T S :=
    ⟨hsI, Ioo_subset_Icc_self ht, mem_univ x⟩
  have h0 : ‖φ (s, (t, x))‖ ≤ B0 := hφ s hsI t ht x
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_mul, Complex.norm_I, one_mul]
    refine (norm_sub_le _ _).trans (add_le_add (hK s hsI t ht x) ?_)
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    exact mul_le_mul (hKa _ hz) h0 (norm_nonneg _) hKa0
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hD2 j s hsI t ht x)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) h0 (norm_nonneg _)
      (mul_nonneg (abs_nonneg _) (by positivity))
    refine (abs_sub _ _).trans ?_
    rw [abs_one, abs_of_nonneg (sq_nonneg _)]
    gcongr

/-- A function continuous up to `s = 0` and vanishing there gives the zero trace to every function
which agrees with it on `(0, S) × ℝ²`. -/
private theorem hasTrace_zero_of_continuousOn {G : Type*} [NormedAddCommGroup G] {S : ℝ}
    (hS : 0 < S) (p : ℝ≥0∞) {U V : HPlane → G} (hV : ContinuousOn V (Icc 0 S ×ˢ univ))
    (h0 : ∀ x, V (0, x) = 0) (hUV : ∀ s ∈ Ioo 0 S, ∀ x, U (s, x) = V (s, x)) :
    HasTrace p U 0 := by
  intro K hK
  refine (hasTrace_of_continuousOn hS p hV K hK).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hS] with s hs
  congr 1
  funext x
  rw [hUV s hs, h0, Pi.zero_apply]

/-- The tension fields tend to `0` in `L²_loc(ℝ²)` as `s → 0⁺`. -/
theorem IsSmoothDP.tension_trace {lam T S : ℝ} (hS : 0 < S) {A : DConn} {φ : DSpace → ℂ}
    {X : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    (∀ j, HasTrace 2 (fun z : HPlane => ampSlice A φ t z.1 j z.2) 0) ∧
      HasTrace 2 (fun z : HPlane => schrSlice lam A φ t z.1 z.2) 0 := by
  have hT : 0 < T := ht.1.trans ht.2
  have h0S : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have hc : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : DSpace → G},
      ContinuousOn f (dboxClosed T S) →
      ContinuousOn (fun z : HPlane => f (z.1, (t, z.2))) (Icc 0 S ×ˢ univ) := by
    intro G _ _ f hf
    exact hf.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
      fun z hz => ⟨hz.1, Ioo_subset_Icc_self ht, mem_univ _⟩
  have cφ := hc h.smooth_φ.continuousOn
  have cD : ∀ k, ContinuousOn (fun z : HPlane => boxD T S A k φ (z.1, (t, z.2)))
      (Icc 0 S ×ˢ univ) := fun k =>
    hc (contDiffOn_boxD hT hS h.smooth_A h.smooth_φ k).continuousOn
  refine ⟨fun j => ?_, ?_⟩
  · refine hasTrace_zero_of_continuousOn hS 2 (V := fun z : HPlane =>
      elecBox T S A j (z.1, (t, z.2)) + ∑ k, eps j k *
        ((conj (φ (z.1, (t, z.2))) * boxD T S A k φ (z.1, (t, z.2))).im +
          ∑ l, dCurv T S A l k (z.1, (t, z.2)))) ?_ (fun x => ?_)
      fun s hs x => h.ampSlice_eq hT hS (Ioo_subset_Icc_self hs) ht j x
    · refine (hc (h.smooth_elecBox hT hS j).continuousOn).add
        (continuousOn_finsetSum _ fun k _ => continuousOn_const.mul (ContinuousOn.add ?_
          (continuousOn_finsetSum _ fun l _ => hc (h.hinf_dCurv hT hS l k).1.continuousOn)))
      exact Complex.continuous_im.comp_continuousOn
        ((Complex.continuous_conj.comp_continuousOn cφ).mul (cD k))
    · dsimp only
      rw [h.elecBox_zero hT hS ht j x]
      exact neg_add_cancel _
  · refine hasTrace_zero_of_continuousOn hS 2 (V := fun z : HPlane =>
      Complex.I * (dBox T S (some none) φ (z.1, (t, z.2)) -
          Complex.I * (connT A (z.1, (t, z.2)) : ℂ) * φ (z.1, (t, z.2))) +
        (∑ j, boxD T S A j (boxD T S A j φ) (z.1, (t, z.2))) +
        ((lam / 2 * (1 - ‖φ (z.1, (t, z.2))‖ ^ 2) : ℝ) : ℂ) * φ (z.1, (t, z.2))) ?_
      (fun x => ?_) fun s hs x => h.schrSlice_eq hT hS (Ioo_subset_Icc_self hs) ht x
    · have c1 := hc (contDiffOn_dBox hT hS h.smooth_φ (some none)).continuousOn
      have c2 := hc h.hinf_connT.1.continuousOn
      have c3 : ∀ j, ContinuousOn (fun z : HPlane =>
          boxD T S A j (boxD T S A j φ) (z.1, (t, z.2))) (Icc 0 S ×ˢ univ) := fun j =>
        hc (contDiffOn_boxD hT hS h.smooth_A
          (contDiffOn_boxD hT hS h.smooth_A h.smooth_φ j) j).continuousOn
      exact ((continuousOn_const.mul (c1.sub ((continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn c2)).mul cφ))).add
        (continuousOn_finsetSum _ fun j _ => c3 j)).add
        ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul
          (continuousOn_const.sub (cφ.norm.pow 2)))).mul cφ)
    · rw [← h.schrSlice_eq hT hS h0S ht x]
      exact (solvesCSS_iff_tension.1 (h.css (t, x) ⟨ht, mem_univ x⟩)).1

end Magnetic
