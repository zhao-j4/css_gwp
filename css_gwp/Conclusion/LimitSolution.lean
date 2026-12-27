module

public import css_gwp.Introduction.Topology
public import css_gwp.Conclusion.Basic
import css_gwp.Conclusion.Limit
import css_gwp.Conclusion.Limit.Pairings
import css_gwp.Difference.GaussTransport
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Section 11: limits of solutions of (CSS-DT)

A uniform limit in `dist_𝔈` of finite-energy solutions of (CSS-DT) is a finite-energy solution of
(CSS-DT).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

public section

namespace Magnetic

/-- Uniform limits in `dist_𝔈` preserve time derivatives: if the quantities `Φ X` and `Ψ X` are
continuous in `dist_𝔈` and `∂_t Φ (Z n t) = Ψ (Z n t)`, the same holds for the limit. -/
theorem hasDerivAt_of_tendsto_distE {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedSpace ℂ V] {T : ℝ} {Z : ℕ → ℝ → FEConfig} {Y : ℝ → FEConfig}
    (hY : ∀ x ∈ Icc 0 T, Tendsto (fun t => distE (Y t) (Y x)) (𝓝[Icc 0 T] x) (𝓝 0))
    (h : Tendsto (fun n => ⨆ t ∈ Icc 0 T, distE (Z n t) (Y t)) atTop (𝓝 0))
    {Φ Ψ : FEConfig → V}
    (hΦ : ∀ {ι : Type} {l : Filter ι} {X : ι → FEConfig} {W : FEConfig},
      Tendsto (fun i => distE (X i) W) l (𝓝 0) → Tendsto (fun i => Φ (X i)) l (𝓝 (Φ W)))
    (hΨ' : ∀ {l : Filter (ℕ × ℝ)} {X : ℕ × ℝ → FEConfig} {W : FEConfig},
      Tendsto (fun i => distE (X i) W) l (𝓝 0) → Tendsto (fun i => Ψ (X i)) l (𝓝 (Ψ W)))
    (hΨ'' : ∀ {l : Filter ℝ} {X : ℝ → FEConfig} {W : FEConfig},
      Tendsto (fun i => distE (X i) W) l (𝓝 0) → Tendsto (fun i => Ψ (X i)) l (𝓝 (Ψ W)))
    (hd : ∀ n, ∀ t ∈ interior (Icc (0 : ℝ) T),
      HasDerivAt (fun s => Φ (Z n s)) (Ψ (Z n t)) t)
    {t : ℝ} (ht : t ∈ interior (Icc (0 : ℝ) T)) :
    HasDerivAt (fun s => Φ (Y s)) (Ψ (Y t)) t := by
  have hpt : ∀ n, ∀ s ∈ Icc 0 T, distE (Z n s) (Y s) ≤ ⨆ t ∈ Icc 0 T, distE (Z n t) (Y t) :=
    fun n s hs => le_iSup₂ (f := fun t _ => distE (Z n t) (Y t)) s hs
  have hunif : TendstoLocallyUniformlyOn (fun n s => Ψ (Z n s)) (fun s => Ψ (Y s)) atTop
      (interior (Icc 0 T)) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro x hx
    have hx' : x ∈ Icc 0 T := interior_subset hx
    have hle : 𝓝[interior (Icc 0 T)] x ≤ 𝓝[Icc 0 T] x := nhdsWithin_mono _ interior_subset
    have h1 : Tendsto (fun y : ℕ × ℝ => distE (Y y.2) (Y x))
        (atTop ×ˢ 𝓝[interior (Icc 0 T)] x) (𝓝 0) :=
      ((hY x hx').mono_left hle).comp tendsto_snd
    have h2 : Tendsto (fun y : ℕ × ℝ => distE (Z y.1 y.2) (Y x))
        (atTop ×ˢ 𝓝[interior (Icc 0 T)] x) (𝓝 0) := by
      have h3 := (h.comp (tendsto_fst (g := 𝓝[interior (Icc 0 T)] x))).add h1
      rw [add_zero] at h3
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
        (Eventually.of_forall fun _ => zero_le) ?_
      have hmem : ∀ᶠ y : ℕ × ℝ in atTop ×ˢ 𝓝[interior (Icc 0 T)] x, y.2 ∈ interior (Icc 0 T) :=
        tendsto_snd.eventually self_mem_nhdsWithin
      filter_upwards [hmem] with y hy
      exact (distE_triangle _ (Y y.2) _).trans
        (add_le_add_left (hpt y.1 y.2 (interior_subset hy)) _)
    have h4 : Tendsto (fun y : ℕ × ℝ => Ψ (Y y.2)) (atTop ×ˢ 𝓝[interior (Icc 0 T)] x)
        (𝓝 (Ψ (Y x))) :=
      (hΨ'' ((hY x hx').mono_left hle)).comp tendsto_snd
    exact (h4.prodMk_nhds (hΨ' h2)).mono_right (nhds_le_uniformity _)
  refine hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_interior hunif
    (Eventually.of_forall hd) (fun x hx => ?_) ht
  exact hΦ (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => hpt n x (interior_subset hx))

/-- **Limits of solutions**: a uniform limit in `dist_𝔈` of finite-energy solutions of (CSS-DT) on
`[0, T]` is a finite-energy solution of (CSS-DT). Section 11. -/
theorem IsSolutionDT.of_tendsto {lam T : ℝ} (hT : 0 < T) {Z : ℕ → ℝ → FEConfig}
    {Y : ℝ → FEConfig} (hZ : ∀ n, IsSolutionDT lam (Icc 0 T) (Z n))
    (h : Tendsto (fun n => ⨆ t ∈ Icc 0 T, distE (Z n t) (Y t)) atTop (𝓝 0)) :
    IsSolutionDT lam (Icc 0 T) Y := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hc := (continuousOn_of_distE_limit (fun n => (hZ n).continuousOn)
    (fun n s hs t ht => ((hZ n).gauss_eq hs).trans ((hZ n).gauss_eq ht).symm) h).1
  have hY : ∀ x ∈ Icc 0 T, Tendsto (fun t => distE (Y t) (Y x)) (𝓝[Icc 0 T] x) (𝓝 0) := by
    intro x hx
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_iff_edist_tendsto_0.1 (hc x hx)) (fun _ => zero_le) fun t => distE_le_edist _ _
  refine ⟨hc, fun ψ hψ hψc t ht => ?_, fun j ψ hψ hψc t ht => ?_⟩
  · refine hasDerivAt_of_tendsto_distE (V := ℂ) hY h (Φ := fun W => ∫ x, W.φ x * (ψ x : ℂ))
      (Ψ := fun W => Complex.I * W.schrPair lam ψ)
      (fun hX => tendsto_distE_integral_φ hX hψ.continuous hψc)
      (fun hX => (tendsto_distE_schrPair hX lam hψ hψc).const_mul _)
      (fun hX => (tendsto_distE_schrPair hX lam hψ hψc).const_mul _)
      (fun n t ht => (hZ n).schrodinger ψ hψ hψc t ht) ht
  · have hreal : ∀ (f : ℝ → ℝ) (f' x : ℝ), HasDerivAt (fun s => (f s : ℂ)) (f' : ℂ) x →
        HasDerivAt f f' x := by
      intro f f' x hf
      have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf
      simpa [Function.comp_def] using this
    refine hreal _ _ _ (hasDerivAt_of_tendsto_distE (V := ℂ) hY h
      (Φ := fun W => ((∫ x, W.a j x * ψ x : ℝ) : ℂ)) (Ψ := fun W => (W.heatPair j ψ : ℂ))
      (fun hX => (tendsto_distE_integral_a hX hψ.continuous hψc j).ofReal)
      (fun hX => (tendsto_distE_heatPair hX j hψ hψc).ofReal)
      (fun hX => (tendsto_distE_heatPair hX j hψ hψc).ofReal)
      (fun n t ht => ((hZ n).heat j ψ hψ hψc t ht).ofReal_comp) ht)

end Magnetic
