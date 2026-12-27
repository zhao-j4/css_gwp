module

public import css_gwp.Energy.Defs
public import css_gwp.Tension.Defs
public import css_gwp.Gauge.Defs
import css_gwp.Caloric.GeneralMetric.Transform
import css_gwp.Continuation.Continuation.Config
import css_gwp.Gauge.GaugeTransform.Regular
import css_gwp.Gauge.GaugeTransform.Time
import css_gwp.Paradifferential.Box.Slices
import css_gwp.Tension.Main.Transfer
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Section 9: gauge invariance of the quantities in the covariant Strichartz estimate

For a regular gauge transformation `χ` the solutions `(A, φ)` and `(A + dχ, e^{iχ}φ)` have the same
mixed norms of `𝐃_J φ(s)`, the same control parameter and the same weak envelopes.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {lam T S s t : ℝ} {A : DConn} {φ : DSpace → ℂ} {X X' : ℝ → ℝ → FEConfig}
  {χ : DSpace → ℝ}

/-- The spatial slices of `A + dχ`, also at the boundary of the closed box. -/
private lemma strich_slice_gaugeBox (hχ : ContDiffOn ℝ ∞ χ (dboxClosed T S))
    (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) :
    (A.gaugeBox T S χ).slice t s = gaugeA (fun x : Plane => χ (s, (t, x))) (A.slice t s) := by
  funext x
  rw [gaugeA, (hasFDerivAt_slice_box hχ hs ht x).fderiv]
  ext v
  simp [DConn.slice, sliceA, DConn.atS, DConn.gaugeBox]

/-- The spatial potential of a slice is smooth. -/
private lemma strich_contDiff_slice (h : IsSmoothDP lam T S A φ X) (hs : s ∈ Icc 0 S)
    (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (A.slice t s) ∧ ContDiff ℝ ∞ (dslice φ t s) := by
  have h1 : ContDiff ℝ ∞ fun x : Plane => A (s, (t, x)) := contDiff_slice_box h.smooth_A hs ht
  exact ⟨(h1.clm_comp contDiff_const).clm_comp contDiff_const,
    contDiff_slice_box h.smooth_φ hs ht⟩

/-- `|𝐃_J φ(t, s)|` is gauge invariant. -/
private lemma strich_norm_jet (hT : 0 < T) (hS : 0 < S) (h : IsSmoothDP lam T S A φ X)
    (hχ : IsRegularGauge T S χ) (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) (J : List (Fin 2))
    (x : Plane) :
    ‖iterCovD ((A.gaugeBox T S χ).slice t s) e J (dslice (gaugeΦ χ φ) t s) x‖ =
      ‖iterCovD (A.slice t s) e J (dslice φ t s) x‖ := by
  have hθ := hχ.isSmoothGauge_slice hT hS hs ht
  obtain ⟨ha, hu⟩ := strich_contDiff_slice h hs ht
  have he : dslice (gaugeΦ χ φ) t s =
      gaugeΦ (fun x : Plane => χ (s, (t, x))) (dslice φ t s) := rfl
  rw [strich_slice_gaugeBox hχ.smooth hs ht, he, iterCovD_gaugeΦ ha hθ.smooth hu, gaugeΦ,
    norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]

/-- The norms of the jets are gauge invariant. -/
private lemma strich_eLpNorm_jet (hT : 0 < T) (hS : 0 < S) (h : IsSmoothDP lam T S A φ X)
    (h' : IsSmoothDP lam T S (A.gaugeBox T S χ) (gaugeΦ χ φ) X')
    (hχ : IsRegularGauge T S χ) (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) (J : List (Fin 2))
    (p : ℝ≥0∞) :
    eLpNorm (iterCovD ((A.gaugeBox T S χ).slice t s) e J (dslice (gaugeΦ χ φ) t s)) p volume =
      eLpNorm (iterCovD (A.slice t s) e J (dslice φ t s)) p volume := by
  have hc : ∀ (B : DConn) (ψ : DSpace → ℂ) (Y : ℝ → ℝ → FEConfig), IsSmoothDP lam T S B ψ Y →
      Continuous (iterCovD (B.slice t s) e J (dslice ψ t s)) := by
    intro B ψ Y hB
    obtain ⟨ha, hu⟩ := strich_contDiff_slice hB hs ht
    exact (contDiffOn_univ.1 (contDiffOn_iterCovD isOpen_univ ha.contDiffOn hu.contDiffOn e
      J)).continuous
  exact eLpNorm_congr_norm_ae (hc _ _ _ h').aestronglyMeasurable
    (hc _ _ _ h).aestronglyMeasurable
    (Eventually.of_forall (strich_norm_jet hT hS h hχ hs ht J))

/-- The mixed norms of `𝐃_J φ(s)` are gauge invariant. -/
theorem strich_mixedNorm_gauge (hT : 0 < T) (hS : 0 < S) (h : IsSmoothDP lam T S A φ X)
    (h' : IsSmoothDP lam T S (A.gaugeBox T S χ) (gaugeΦ χ φ) X')
    (hχ : IsRegularGauge T S χ) (hs : s ∈ Icc 0 S) (p q : ℝ≥0∞) (J : List (Fin 2)) :
    mixedNorm (Ioo 0 T) p q (covPath (A.gaugeBox T S χ) (gaugeΦ χ φ) s J) =
      mixedNorm (Ioo 0 T) p q (covPath A φ s J) := by
  unfold mixedNorm
  refine eLpNorm_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact strich_eLpNorm_jet hT hS h h' hχ hs (Ioo_subset_Icc_self ht) J q

/-- The data of the gauge transformed solution at `s = 0`. -/
private lemma strich_data_gauge (hT : 0 < T) (hS : 0 < S) (h : IsSmoothDP lam T S A φ X)
    (h' : IsSmoothDP lam T S (A.gaugeBox T S χ) (gaugeΦ χ φ) X')
    (hχ : IsRegularGauge T S χ) (ht : t ∈ Icc 0 T) :
    (X' t 0).G =ᵐ[volume] (X t 0).G ∧
      (X' t 0).higgsEnergy lam = (X t 0).higgsEnergy lam := by
  have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have hθ := hχ.isSmoothGauge_slice hT hS h0 ht
  set Y := gaugeConfig (X t 0) _ hθ with hY
  have ha : ∀ k, (X' t 0).a k =ᵐ[volume] Y.a k := by
    intro k
    refine Eventually.of_forall fun x => ?_
    rw [h'.slice_a t ht 0 h0 k]
    change _ = (X t 0).a k x + fderiv ℝ (fun y : Plane => χ (0, (t, y))) x (e k)
    rw [h.slice_a t ht 0 h0 k, fderiv_slice_box hχ.smooth h0 ht]
    rfl
  have hφ : (X' t 0).φ =ᵐ[volume] Y.φ := by
    refine Eventually.of_forall fun x => ?_
    rw [h'.slice_φ t ht 0 h0]
    change _ = cphase (fun x : Plane => χ (0, (t, x))) x * (X t 0).φ x
    rw [h.slice_φ t ht 0 h0]
    rfl
  refine ⟨?_, ?_⟩
  · have := FEConfig.G_ae_congr ha hφ
    rwa [hY, gaugeConfig_G] at this
  · rw [FEConfig.higgsEnergy_congr lam ha hφ, hY, gaugeConfig_higgsEnergy]

/-- The control parameter is gauge invariant. -/
theorem strich_cSharp_gauge (hT : 0 < T) (hS : 0 < S) (h : IsSmoothDP lam T S A φ X)
    (h' : IsSmoothDP lam T S (A.gaugeBox T S χ) (gaugeΦ χ φ) X')
    (hχ : IsRegularGauge T S χ) (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) :
    cSharp S X' (gaugeΦ χ φ) t s = cSharp S X φ t s := by
  have h1 := (strich_data_gauge hT hS h h' hχ ht).1
  have h2 : eLpNorm (dslice (gaugeΦ χ φ) t s) ⊤ volume = eLpNorm (dslice φ t s) ⊤ volume :=
    strich_eLpNorm_jet hT hS h h' hχ hs ht [] ⊤
  unfold cSharp
  rw [eLpNorm_congr_ae h1, h2]

/-- The energy profile is gauge invariant. -/
private lemma strich_pathProfile_gauge (hT : 0 < T) (hS : 0 < S) (h : IsSmoothDP lam T S A φ X)
    (h' : IsSmoothDP lam T S (A.gaugeBox T S χ) (gaugeΦ χ φ) X')
    (hχ : IsRegularGauge T S χ) (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) :
    pathProfile (X' t 0) ((A.gaugeBox T S χ).slice t) (dslice (gaugeΦ χ φ) t) s =
      pathProfile (X t 0) (A.slice t) (dslice φ t) s := by
  have h1 := (strich_data_gauge hT hS h h' hχ ht).1
  have hheat : Magnetic.heat s (X' t 0).G = Magnetic.heat s (X t 0).G := by
    funext x
    refine integral_congr_ae ?_
    filter_upwards [h1] with y hy
    rw [hy]
  have hn : planeNorm ((A.gaugeBox T S χ).slice t s) 2 2 (dslice (gaugeΦ χ φ) t s) =
      planeNorm (A.slice t s) 2 2 (dslice φ t s) :=
    Finset.sum_congr rfl fun J _ => strich_eLpNorm_jet hT hS h h' hχ hs ht _ _
  unfold pathProfile pathNorm
  rw [hheat, hn]

/-- Weak envelopes are gauge invariant. -/
theorem strich_weakEnvelope_gauge (hT : 0 < T) (hS : 0 < S) (h : IsSmoothDP lam T S A φ X)
    (h' : IsSmoothDP lam T S (A.gaugeBox T S χ) (gaugeΦ χ φ) X')
    (hχ : IsRegularGauge T S χ) (ht : t ∈ Icc 0 T) {K : ℝ≥0} {c : ℝ → ℝ≥0∞}
    (hc : IsWeakEnvelope K lam S (X t 0) (A.slice t) (dslice φ t) c) :
    IsWeakEnvelope K lam S (X' t 0) ((A.gaugeBox T S χ).slice t) (dslice (gaugeΦ χ φ) t) c :=
  { finite := hc.finite
    slow := hc.slow
    under := fun s hs => by
      rw [strich_pathProfile_gauge hT hS h h' hχ (Ioc_subset_Icc_self hs) ht]
      exact hc.under s hs
    low_ge := by
      rw [(strich_data_gauge hT hS h h' hχ ht).2]
      exact hc.low_ge }

end Magnetic
