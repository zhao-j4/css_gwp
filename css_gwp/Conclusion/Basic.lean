module

public import css_gwp.Introduction.Topology
import css_gwp.Caloric.GeneralMetric.Approx

/-!
# The metric `dist_𝔈`

Symmetry, the triangle inequality and invariance under changes on null sets for `distE`, and a
lemma on uniform Cauchy sequences of paths.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

public section

namespace Magnetic

theorem distE_symm (X Y : FEConfig) : distE X Y = distE Y X := by
  have hs : ∀ {E : Type} [NormedAddCommGroup E] {p : ℝ≥0∞} (f g : Plane → E),
      eLpNorm (fun x => f x - g x) p volume = eLpNorm (fun x => g x - f x) p volume :=
    fun f g => eLpNorm_sub_comm f g _ volume
  unfold distE distDφ distG distA
  rw [normL2Linf_sub_comm X.φ Y.φ, hs X.G Y.G]
  simp only [fun j => hs (p := 2) (X.Dφ j) (Y.Dφ j), fun j => hs (p := 2) (X.dG j) (Y.dG j),
    fun j => hs (p := 4) (X.a j) (Y.a j), fun j k => hs (p := 2) (X.da j k) (Y.da j k)]

theorem distE_triangle (X Y Z : FEConfig) : distE X Z ≤ distE X Y + distE Y Z := by
  have ht : ∀ {E : Type} [NormedAddCommGroup E] {p : ℝ≥0∞}, 1 ≤ p → ∀ f g h : Plane → E,
      eLpNorm (fun x => f x - h x) p volume ≤
        eLpNorm (fun x => f x - g x) p volume + eLpNorm (fun x => g x - h x) p volume := by
    intro E _ p hp f g h
    have e : (fun x => f x - h x) = (fun x => f x - g x) + fun x => g x - h x := by
      funext x; simp
    rw [e]
    exact eLpNorm_add_le hp
  have h2 : (1 : ℝ≥0∞) ≤ 2 := one_le_two
  have hφ : normL2Linf (fun x => X.φ x - Z.φ x) ≤
      normL2Linf (fun x => X.φ x - Y.φ x) + normL2Linf (fun x => Y.φ x - Z.φ x) := by
    have e : (fun x => X.φ x - Z.φ x) = fun x => X.φ x - Y.φ x + (Y.φ x - Z.φ x) := by
      funext x; ring
    rw [e]
    exact normL2Linf_add_le _ _
  have hD : distDφ X Z ≤ distDφ X Y + distDφ Y Z := by
    unfold distDφ
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => ht h2 _ _ _
  have hG : distG X Z ≤ distG X Y + distG Y Z := by
    unfold distG
    rw [add_add_add_comm, ← Finset.sum_add_distrib]
    exact add_le_add (ht h2 _ _ _) (Finset.sum_le_sum fun j _ => ht h2 _ _ _)
  have hA : distA X Z ≤ distA X Y + distA Y Z := by
    unfold distA
    rw [add_add_add_comm]
    refine add_le_add ?_ ?_
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ => ht (by norm_num) _ _ _
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ => ht h2 _ _ _
  calc distE X Z ≤ distDφ X Y + distDφ Y Z + (distG X Y + distG Y Z) +
        (distA X Y + distA Y Z) + (normL2Linf (fun x => X.φ x - Y.φ x) +
          normL2Linf (fun x => Y.φ x - Z.φ x)) := by
        unfold distE
        gcongr
    _ = distE X Y + distE Y Z := by
        unfold distE
        abel

theorem distE_eq_zero_iff {X Y : FEConfig} : distE X Y = 0 ↔ X.Equiv Y := by
  rw [← FEConfig.edist_eq_zero_iff, FEConfig.edist_def, add_eq_zero]
  refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
  have h1 : eLpNorm (fun x => X.G x - Y.G x) 2 volume = 0 := by
    simp only [distE, distG, add_eq_zero] at h
    exact h.1.1.2.1
  rw [eLpNorm_congr_ae ((eLpNorm_eq_zero_iff two_ne_zero).1 h1)]
  exact eLpNorm_zero

theorem FEConfig.Equiv.symm {X Y : FEConfig} (h : X.Equiv Y) : Y.Equiv X :=
  ⟨fun k => (h.1 k).symm, h.2.symm⟩

theorem FEConfig.Equiv.trans {X Y Z : FEConfig} (h : X.Equiv Y) (h' : Y.Equiv Z) : X.Equiv Z :=
  ⟨fun k => (h.1 k).trans (h'.1 k), h.2.trans h'.2⟩

theorem distE_congr_left {X X' : FEConfig} (h : X.Equiv X') (Y : FEConfig) :
    distE X Y = distE X' Y := by
  refine le_antisymm ?_ ?_
  · exact (distE_triangle X X' Y).trans (by rw [distE_eq_zero_iff.2 h, zero_add])
  · exact (distE_triangle X' X Y).trans (by rw [distE_eq_zero_iff.2 h.symm, zero_add])

theorem distE_congr_right (X : FEConfig) {Y Y' : FEConfig} (h : Y.Equiv Y') :
    distE X Y = distE X Y' := by
  rw [distE_symm X Y, distE_symm X Y', distE_congr_left h]

/-- The Gauss tension fields of configurations which agree almost everywhere agree almost
everywhere. -/
theorem FEConfig.Equiv.G_ae_eq {X Y : FEConfig} (h : X.Equiv Y) : X.G =ᵐ[volume] Y.G := by
  have h1 := distE_eq_zero_iff.2 h
  simp only [distE, distG, add_eq_zero] at h1
  filter_upwards [(eLpNorm_eq_zero_iff two_ne_zero).1 h1.1.1.2.1] with x hx using sub_eq_zero.1 hx

theorem FEConfig.Equiv.memE {X Y : FEConfig} (h : X.Equiv Y) {ε lam S : ℝ} (hX : MemE ε lam S X) :
    MemE ε lam S Y := by
  have h1 := distE_eq_zero_iff.2 h
  simp only [distE, distDφ, distG, distA, add_eq_zero, Finset.sum_eq_zero_iff, Finset.mem_univ,
    true_imp_iff] at h1
  have he : ∀ {E : Type} [NormedAddCommGroup E] {f g : Plane → E},
      eLpNorm (fun x => f x - g x) 2 volume = 0 → eLpNorm f 2 volume = eLpNorm g 2 volume :=
    fun h => eLpNorm_congr_ae
      (((eLpNorm_eq_zero_iff two_ne_zero).1 h).mono fun x hx => sub_eq_zero.1 hx)
  have hF : eLpNorm X.F 2 volume = eLpNorm Y.F 2 volume := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [(eLpNorm_eq_zero_iff two_ne_zero).1 (h1.1.2.2 0 1),
      (eLpNorm_eq_zero_iff two_ne_zero).1 (h1.1.2.2 1 0)] with x h1 h2
    simp only [FEConfig.F, sub_eq_zero.1 h1, sub_eq_zero.1 h2]
  have hφ : eLpNorm (fun x => 1 - ‖X.φ x‖ ^ 2) 2 volume =
      eLpNorm (fun x => 1 - ‖Y.φ x‖ ^ 2) 2 volume :=
    eLpNorm_congr_ae (h.2.mono fun x hx => by simp only [hx])
  unfold MemE FEConfig.higgsEnergy at hX ⊢
  simpa only [fun j => he (h1.1.1.1 j), fun j => he (h1.1.1.2.2 j), hF, hφ] using hX

/-- A sequence of paths which is Cauchy in `dist_𝔈`, uniformly on `I`, and converges pointwise,
converges uniformly. -/
theorem tendsto_iSup_distE_of_cauchy {I : Set ℝ} {Z : ℕ → ℝ → FEConfig} {Y : ℝ → FEConfig}
    (h : Tendsto (fun p : ℕ × ℕ => ⨆ t ∈ I, distE (Z p.1 t) (Z p.2 t)) atTop (𝓝 0))
    (hY : ∀ t ∈ I, Tendsto (fun n => distE (Z n t) (Y t)) atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ t ∈ I, distE (Z n t) (Y t)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero] at h ⊢
  intro ε hε
  obtain ⟨⟨N, M⟩, hN⟩ := eventually_atTop.1 (h ε hε)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine iSup₂_le fun t ht => ?_
  have h1 : Tendsto (fun m => ε + distE (Z m t) (Y t)) atTop (𝓝 (ε + 0)) :=
    tendsto_const_nhds.add (hY t ht)
  rw [add_zero] at h1
  refine ge_of_tendsto h1 ?_
  filter_upwards [eventually_ge_atTop M] with m hm
  refine (distE_triangle _ (Z m t) _).trans (add_le_add_left ?_ _)
  exact (le_iSup₂ (f := fun t _ => distE (Z n t) (Z m t)) t ht).trans (hN (n, m) ⟨hn, hm⟩)

end Magnetic
