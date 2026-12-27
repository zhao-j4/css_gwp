module

public import css_gwp.Caloric.ExtDefs
import css_gwp.Caloric.GeneralRegularisation
import css_gwp.Caloric.Extension.Existence
import css_gwp.Caloric.Regularisation
import css_gwp.Caloric.Regularisation.Fields
import css_gwp.Caloric.Slices
import css_gwp.Caloric.SmoothExt

/-!
# Density of smooth configurations in `𝔈(S)`

`cor:smooth-data` for general data: the time slices of the caloric extension approximate the data.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- Smooth configurations are dense in `𝔈(S)` (paper, `cor:smooth-data`). -/
theorem exists_smooth_config_approx {lam S : ℝ} (hlam : 0 < lam) {X : FEConfig}
    (h : MemE (1 / 2) lam S X) : ∃ Y : ℕ → FEConfig, (∀ n, IsSmoothConfig (Y n)) ∧
      (∀ n, MemE (1 / 2) lam S (Y n)) ∧
      limsup (fun n => eLpNorm (Y n).G ⊤ volume) atTop ≤ eLpNorm X.G ⊤ volume ∧
      Tendsto (fun n => distE (Y n) X) atTop (𝓝 0) ∧
      (X.IsCoulomb → ∀ n, (Y n).IsCoulomb) := by
  obtain ⟨E, rfl⟩ := exists_caloricExt h
  obtain ⟨Y, s, hs, -, hY, hmem, hsup, hdist, -⟩ := exists_smooth_approx hlam E.smoothExt
  choose Z hZ hsm using fun n => E.exists_isSlice hlam (hs n)
  have hg : ∀ n, IsGaugeTransform E.g (Y n) (Z n) := fun n =>
    CaloricExt.IsSlice.isGaugeTransform (hY n) (hZ n)
  obtain ⟨hda, -, hG, -⟩ := E.gauge.fields
  refine ⟨Z, hsm, fun n => (hg n).memE_transform (hmem n), ?_, ?_, fun hC n => ?_⟩
  · have e1 : (fun n => eLpNorm (Z n).G ⊤ volume) = fun n => eLpNorm (Y n).G ⊤ volume := by
      funext n
      exact eLpNorm_congr_ae (hg n).fields.2.2.1
    rw [e1, eLpNorm_congr_ae hG]
    exact hsup
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdist
      (fun _ => zero_le) fun n => (hg n).distE_le E.gauge
  · obtain ⟨T, -, hsT, hf⟩ := E.smoothExt.exists_flow_mem (hs n)
    unfold FEConfig.IsCoulomb at hC ⊢
    filter_upwards [div_conn_slice hf hsT, hC, hda 0 0, hda 1 1, (hg n).fields.1 0 0,
      (hg n).fields.1 1 1] with x hdiv hC h00 h11 z00 z11
    rw [h00, h11] at hC
    rw [z00, z11, (hY n).da, (hY n).da]
    linarith

end Magnetic
