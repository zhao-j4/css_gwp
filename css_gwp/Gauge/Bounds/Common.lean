module

public import css_gwp.Gauge.Defs
public import css_gwp.Paradifferential.Box.Defs
public import css_gwp.Picard.Defs
import css_gwp.Paradifferential.Box.Slices
import css_gwp.Tension.Main.FieldBounds
import css_gwp.Tension.TimeRegularity.Basic
import css_gwp.Caloric.ScalarBounds
import css_gwp.Caloric.DyadicSmoothing.Tools
import css_gwp.Gauge.GaugeTransform.Regular

/-!
# Section 7: tools for the uniform bounds of Proposition 7.4

The bound for `φ` at `s = S`, the iterated spatial derivatives on the closed box, and Fatou's lemma
along the time interval.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- `‖φ(t, S)‖_∞` is bounded by a constant depending only on `lam` and `S`. -/
theorem exists_eLpNorm_dslice_S_top_le {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) :
    ∃ K : ℝ≥0, ∀ (T : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (t : ℝ),
      0 < T → IsSmoothDP lam T S A φ X → t ∈ Icc 0 T → eLpNorm (dslice φ t S) ⊤ volume ≤ K := by
  obtain ⟨C, hC⟩ := scalar_Linfty hlam
  refine ⟨C * (S ^ (-(1 / 2) : ℝ) * (1 + Real.log 2 ^ (1 / 2 : ℝ))).toNNReal,
    fun T A φ X t hT h ht => ?_⟩
  obtain ⟨B, ψ, hext, hg, -⟩ := h.exists_sliceGauge hlam hT hS ht
  obtain ⟨S', hSS', hext'⟩ := hext.exists_longer hlam
  set R := min S' (2 * S) with hR
  have hSR : S < R := lt_min hSS' (by linarith)
  have hR0 : 0 < R := hS.trans hSR
  have hRS' : R ≤ S' := min_le_left _ _
  have hmem : MemE (1 / 2) lam R (X t 0) := by
    have h1 := hext'.mem
    unfold MemE at h1 ⊢
    exact h1.trans_le (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_left (by norm_num) hR0 hRS'))
  have key := hC (1 / 2) R (X t 0) B ψ S le_rfl hR0 hmem (hext'.toFlow.mono hRS') ⟨hS, hSR⟩
  rw [← hg.eLpNorm_eq ⟨hS, le_rfl⟩, ENNReal.coe_mul]
  refine key.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_))
  have h1 : R ^ (-(1 / 2) : ℝ) ≤ S ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hS hSR.le (by norm_num)
  have h2 : 0 ≤ Real.log (R / S) := Real.log_nonneg <| by
    rw [le_div_iff₀ hS, one_mul]
    exact hSR.le
  have h3 : Real.log (R / S) ≤ Real.log 2 := by
    refine Real.log_le_log (div_pos hR0 hS) ?_
    rw [div_le_iff₀ hS]
    exact min_le_right _ _
  exact mul_le_mul h1 (add_le_add le_rfl (Real.rpow_le_rpow h2 h3 (by norm_num)))
    (add_nonneg zero_le_one (Real.rpow_nonneg h2 _)) (Real.rpow_nonneg hS.le _)

/-- The iterated spatial derivative on the closed box. -/
@[expose] noncomputable def boxX (T S : ℝ) (J : List (Fin 2)) (f : DSpace → ℝ) : DSpace → ℝ :=
  J.foldr (fun j g => dBox T S (some (some j)) g) f

variable {T S : ℝ} {f : DSpace → ℝ}

/-- `boxX` preserves smoothness on the closed box. -/
theorem contDiffOn_boxX (hT : 0 < T) (hS : 0 < S) (hf : ContDiffOn ℝ ∞ f (dboxClosed T S))
    (J : List (Fin 2)) : ContDiffOn ℝ ∞ (boxX T S J f) (dboxClosed T S) := by
  induction J with
  | nil => exact hf
  | cons j J ih => exact contDiffOn_dBox hT hS ih _

/-- The derivatives of a slice are the slices of the derivatives. -/
theorem iterD_slice_eq_boxX (hT : 0 < T) (hS : 0 < S) (hf : ContDiffOn ℝ ∞ f (dboxClosed T S))
    {s t : ℝ} (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) (J : List (Fin 2)) :
    iterD e J (fun x : Plane => f (s, (t, x))) = fun x => boxX T S J f (s, (t, x)) := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    funext x
    change fderiv ℝ (iterD e J fun x : Plane => f (s, (t, x))) x (e j) = _
    rw [ih, fderiv_slice_box (contDiffOn_boxX hT hS hf J) hs ht]
    rfl

/-- `∂_t` commutes with the spatial derivatives on the closed box. -/
theorem dBox_t_boxX (hT : 0 < T) (hS : 0 < S) (hf : ContDiffOn ℝ ∞ f (dboxClosed T S))
    (J : List (Fin 2)) : EqOn (dBox T S (some none) (boxX T S J f))
      (boxX T S J (dBox T S (some none) f)) (dboxClosed T S) := by
  induction J with
  | nil => exact fun _ _ => rfl
  | cons j J ih =>
    intro z hz
    refine (dBox_comm_eqOn hT hS (contDiffOn_boxX hT hS hf J)
      (some none) (some (some j)) hz).trans ?_
    change fderivWithin ℝ (dBox T S (some none) (boxX T S J f)) (dboxClosed T S) z _ =
      fderivWithin ℝ (boxX T S J (dBox T S (some none) f)) (dboxClosed T S) z _
    rw [fderivWithin_congr ih (ih hz)]

/-- Fatou's lemma along the time interval: an `L^p` bound for `t ∈ (0, T)` holds on `[0, T]`. -/
theorem eLpNorm_box_le_of_Ioo (hT : 0 < T) {g : DSpace → ℝ}
    (hg : ContinuousOn g (dboxClosed T S)) {s : ℝ} (hs : s ∈ Icc 0 S) {p M : ℝ≥0∞}
    (h : ∀ t ∈ Ioo 0 T, eLpNorm (fun x : Plane => g (s, (t, x))) p volume ≤ M) {t : ℝ}
    (ht : t ∈ Icc 0 T) : eLpNorm (fun x : Plane => g (s, (t, x))) p volume ≤ M := by
  have hcl : t ∈ closure (Ioo 0 T) := by rwa [closure_Ioo hT.ne]
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
  have hcont : ∀ r ∈ Icc 0 T, Continuous fun x : Plane => g (s, (r, x)) := fun r hr =>
    hg.comp_continuous (f := fun x : Plane => ((s, (r, x)) : DSpace)) (by fun_prop)
      fun x => ⟨hs, hr, mem_univ _⟩
  have hpt : ∀ x : Plane, Tendsto (fun n => g (s, (u n, x))) atTop (𝓝 (g (s, (t, x)))) := by
    intro x
    have hc : ContinuousOn (fun r : ℝ => g (s, (r, x))) (Icc 0 T) :=
      hg.comp (f := fun r : ℝ => ((s, (r, x)) : DSpace)) (by fun_prop)
        fun r hr => ⟨hs, hr, mem_univ _⟩
    exact (hc t ht).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hlim, Eventually.of_forall fun n => Ioo_subset_Icc_self (hu n)⟩)
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n => (hcont _ (Ioo_subset_Icc_self (hu n))).aestronglyMeasurable) _
    (hcont t ht).aestronglyMeasurable
    (Eventually.of_forall hpt)).trans ?_
  refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
  obtain ⟨n, hn⟩ := hb.exists
  exact hn.trans (h _ (hu n))

end Magnetic
