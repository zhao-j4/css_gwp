module

public import css_gwp.Conclusion.Distributional.Defs
import css_gwp.Caloric.CoulombGauge

/-!
# Elementary properties of finite-energy solutions in caloric-temporal gauge

Restriction to smaller intervals of time, extension to `[0, ∞)`, and the gauge invariance of the
electric field and of the electric potential in caloric-temporal gauge.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-! ### Restriction to smaller intervals -/

theorem IsSolutionCT.mono {lam S : ℝ} {I J : Set ℝ} {E : ℝ → CaloricExt lam S}
    {At : ℝ → ℝ → Plane → ℝ} (h : IsSolutionCT lam S I E At) (hJ : J ⊆ I) :
    IsSolutionCT lam S J E At where
  continuous N M t ht := (h.continuous N M t (hJ ht)).mono_left (nhdsWithin_mono t hJ)
  memLp t ht := h.memLp t (hJ ht)
  weak_continuous ψ hψ := (h.weak_continuous ψ hψ).mono (prod_mono hJ Subset.rfl)
  temporal t ht := h.temporal t (hJ ht)
  heat_t ψ hψ hc a ha hac has := h.heat_t ψ hψ hc a ha hac (has.trans (interior_mono hJ))
  schrodinger ψ hψ hc t ht := h.schrodinger ψ hψ hc t (interior_mono hJ ht)
  ampere j ψ hψ hc t ht := h.ampere j ψ hψ hc t (interior_mono hJ ht)

/-- A path is a solution on `[0, ∞)` if it is a solution on `[0, T]` for every `T > 0`. -/
theorem IsSolutionCT.of_forall {lam S : ℝ} {E : ℝ → CaloricExt lam S} {At : ℝ → ℝ → Plane → ℝ}
    (h : ∀ T > 0, IsSolutionCT lam S (Icc 0 T) E At) : IsSolutionCT lam S (Ici 0) E At := by
  have hn : ∀ t : ℝ, Icc 0 (t + 1) ∈ 𝓝[Ici 0] t := fun t =>
    mem_nhdsWithin.2 ⟨Iio (t + 1), isOpen_Iio, by simp, fun r hr => ⟨hr.2, (mem_Iio.1 hr.1).le⟩⟩
  have hpos : ∀ t ∈ Ici (0 : ℝ), 0 < t + 1 := fun t ht => by linarith [mem_Ici.1 ht]
  have hmem : ∀ t ∈ Ici (0 : ℝ), t ∈ Icc 0 (t + 1) := fun t ht => ⟨ht, by linarith⟩
  have hint : ∀ t ∈ interior (Ici (0 : ℝ)), t ∈ interior (Icc 0 (t + 1)) := fun t ht => by
    rw [interior_Ici] at ht
    rw [interior_Icc]
    exact ⟨ht, by linarith⟩
  refine ⟨fun N M t ht => ?_, fun t ht => (h _ (hpos t ht)).memLp t (hmem t ht), fun ψ hψ => ?_,
    fun t ht => (h _ (hpos t ht)).temporal t (hmem t ht), fun ψ hψ hc a ha hac has => ?_,
    fun ψ hψ hc t ht => ?_, fun j ψ hψ hc t ht => ?_⟩
  · exact ((h _ (hpos t ht)).continuous N M t (hmem t ht)).mono_left (nhdsWithin_le_of_mem (hn t))
  · rintro ⟨t, s⟩ ⟨ht, hs⟩
    refine ((h _ (hpos t ht)).weak_continuous ψ hψ (t, s) ⟨hmem t ht, hs⟩).mono_of_mem_nhdsWithin ?_
    rw [nhdsWithin_prod_eq]
    exact prod_mem_prod (hn t) self_mem_nhdsWithin
  · obtain ⟨R, hR⟩ := hac.isBounded.subset_ball 0
    have hR' : tsupport a ⊆ interior (Icc 0 (max R 1)) := fun t ht => by
      have h1 := has ht
      have h2 := hR ht
      rw [interior_Ici] at h1
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at h2
      rw [interior_Icc]
      exact ⟨h1, (le_abs_self t).trans_lt (h2.trans_le (le_max_left _ _))⟩
    exact (h _ (by positivity)).heat_t ψ hψ hc a ha hac hR'
  · rw [interior_Ici] at ht
    exact (h _ (hpos t (le_of_lt ht))).schrodinger ψ hψ hc t (hint t (by rwa [interior_Ici]))
  · rw [interior_Ici] at ht
    exact (h _ (hpos t (le_of_lt ht))).ampere j ψ hψ hc t (hint t (by rwa [interior_Ici]))

/-- The equations at `s = 0` only depend on the values of the path on `[0, T]`. -/
theorem IsReducedCT.congr {lam S T : ℝ} {X X' : ℝ → FEConfig}
    (h : IsReducedCT lam S (Icc 0 T) X) (hX : ∀ t ∈ Icc 0 T, X' t = X t) :
    IsReducedCT lam S (Icc 0 T) X' := by
  have hn : ∀ t ∈ interior (Icc 0 T), ∀ᶠ r in 𝓝 t, X' r = X r := fun t ht => by
    filter_upwards [isOpen_interior.mem_nhds ht] with r hr using hX r (interior_subset hr)
  refine ⟨h.continuousOn.congr hX, fun ψ hψ hc t ht => ?_, fun j ψ hψ hc t ht => ?_⟩
  · rw [hX t (interior_subset ht)]
    exact (h.schrodinger ψ hψ hc t ht).congr_of_eventuallyEq
      ((hn t ht).mono fun r hr => by simp only [hr])
  · rw [hX t (interior_subset ht)]
    exact (h.ampere j ψ hψ hc t ht).congr_of_eventuallyEq
      ((hn t ht).mono fun r hr => by simp only [hr])

/-! ### Gauge invariance -/

/-- The electric potential only depends on the class of the electric field modulo null sets. -/
theorem heatDivPot_congr {S s : ℝ} {f g : Fin 2 → Plane → ℝ} (h : ∀ j, f j =ᵐ[volume] g j) :
    heatDivPot S s f = heatDivPot S s g := by
  have h1 : ∀ r j, heat r (f j) = heat r (g j) := fun r j => by
    funext x
    exact integral_congr_ae ((h j).mono fun y hy => by simp only [hy])
  funext x
  simp only [heatDivPot, h1]

/-- The electric field is gauge invariant. -/
theorem IsGaugeTransform.elecField_ae {g : Gauge} {Y X : FEConfig} (h : IsGaugeTransform g Y X)
    (j : Fin 2) : X.elecField j =ᵐ[volume] Y.elecField j := by
  obtain ⟨-, -, -, hdG, hD⟩ := h.fields
  have hk : ∀ x k, X.φ x = g.phase x * Y.φ x → X.Dφ k x = g.phase x * Y.Dφ k x →
      conj (X.φ x) * X.Dφ k x = conj (Y.φ x) * Y.Dφ k x := fun x k h1 h2 => by
    have h3 : conj (g.phase x) * g.phase x = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, g.norm_phase]
      norm_num
    rw [h1, h2, map_mul]
    linear_combination (conj (Y.φ x) * Y.Dφ k x) * h3
  filter_upwards [h.scalar, ae_all_iff.2 hD, hdG j] with x h1 h2 h3
  simp only [FEConfig.elecField, FEConfig.current, hk x _ h1 (h2 _), h3]

theorem IsGaugeTransform.elecPot_eq {g : Gauge} {Y X : FEConfig} (h : IsGaugeTransform g Y X)
    (S s : ℝ) : X.elecPot S s = Y.elecPot S s :=
  heatDivPot_congr h.elecField_ae

end Magnetic
