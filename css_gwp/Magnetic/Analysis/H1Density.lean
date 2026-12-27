module

public import css_gwp.Magnetic.Analysis.WeakPartial
public import css_gwp.Magnetic.Analysis.H1DensityAux
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Density of `C_c^∞` in `H¹(ℝ²)`

`h1_density`: if `u, ∂₀u, ∂₁u ∈ L²(ℝ²)` (weak derivatives, `HasWeakPartial`), then there are
`v n ∈ C_c^∞` with `v n → u` and `∂_j (v n) → ∂_j u` in `L²`.

Route: mollify (`ρ_ε ⋆ u` is smooth, `∂_j (ρ_ε ⋆ u) = ρ_ε ⋆ ∂_j u` by `fderiv_mollify_apply_e`,
and `ρ_ε ⋆ f → f` in `L²`), then cut off a smooth `H¹` function classically.
-/

public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff

namespace Magnetic

/-- A fixed smooth bump equal to `1` on the unit ball, supported in the ball of radius `2`. -/
noncomputable def cutoffBump : ContDiffBump (0 : Plane) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The cutoff `χ_n(x) = χ(x / (n+1))`. -/
noncomputable def cutoffFn (n : ℕ) (x : Plane) : ℝ := cutoffBump (((n : ℝ) + 1)⁻¹ • x)

theorem cutoffFn_contDiff (n : ℕ) : ContDiff ℝ ∞ (cutoffFn n) :=
  (cutoffBump.contDiff (n := ⊤)).comp (contDiff_id.const_smul _)

theorem cutoffFn_nonneg (n : ℕ) (x : Plane) : 0 ≤ cutoffFn n x := cutoffBump.nonneg

theorem cutoffFn_le_one (n : ℕ) (x : Plane) : cutoffFn n x ≤ 1 := cutoffBump.le_one

theorem cutoffFn_eq_one {n : ℕ} {x : Plane} (hx : ‖x‖ ≤ (n : ℝ) + 1) : cutoffFn n x = 1 := by
  apply cutoffBump.one_of_mem_closedBall
  have h0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp only [cutoffBump, mem_closedBall, dist_zero_right, norm_smul, norm_inv,
    Real.norm_of_nonneg h0.le]
  rw [inv_mul_le_iff₀ h0]
  linarith

theorem cutoffFn_hasCompactSupport (n : ℕ) : HasCompactSupport (cutoffFn n) := by
  have h0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane) (2 * ((n : ℝ) + 1))) ?_
  intro x hx
  apply cutoffBump.zero_of_le_dist
  simp only [mem_closedBall, dist_zero_right, not_le] at hx
  simp only [cutoffBump, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg h0.le]
  rw [le_inv_mul_iff₀ h0]
  linarith

/-- The cutoffs have gradients of size `O(1/n)`. -/
theorem exists_norm_fderiv_cutoffFn_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : Plane), ‖fderiv ℝ (cutoffFn n) x‖ ≤ C / ((n : ℝ) + 1) := by
  obtain ⟨C, hC⟩ := ((cutoffBump.contDiff (n := ⊤)).continuous_fderiv (by simp)).bounded_above_of_compact_support
    (cutoffBump.hasCompactSupport.fderiv ℝ)
  refine ⟨max C 0, le_max_right _ _, fun n x => ?_⟩
  have h0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hin : HasFDerivAt (fun y : Plane => ((n : ℝ) + 1)⁻¹ • y)
      (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ Plane) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).const_smul (((n : ℝ) + 1)⁻¹)
  have hd : HasFDerivAt (cutoffFn n) ((fderiv ℝ cutoffBump (((n : ℝ) + 1)⁻¹ • x)).comp
      (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ Plane)) x :=
    ((cutoffBump.contDiff (n := ⊤)).differentiable (by simp) _).hasFDerivAt.comp x hin
  rw [hd.fderiv]
  calc _ ≤ ‖fderiv ℝ cutoffBump (((n : ℝ) + 1)⁻¹ • x)‖ *
        ‖((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ Plane‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ max C 0 * ((n : ℝ) + 1)⁻¹ := by
        gcongr
        · exact (hC _).trans (le_max_left _ _)
        · refine (norm_smul_le (((n : ℝ) + 1)⁻¹) (ContinuousLinearMap.id ℝ Plane)).trans ?_
          simp only [norm_inv, Real.norm_of_nonneg h0.le]
          calc _ ≤ ((n : ℝ) + 1)⁻¹ * 1 := by
                gcongr; exact ContinuousLinearMap.norm_id_le
            _ = _ := mul_one _
    _ = _ := by ring

private lemma norm_e (j : Fin 2) : ‖e j‖ = 1 := by simp [e]

private lemma eventually_cutoffFn_eq_one (x : Plane) : ∀ᶠ n : ℕ in atTop, cutoffFn n x = 1 := by
  filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with n hn
  apply cutoffFn_eq_one
  have h1 : ‖x‖ ≤ (⌈‖x‖⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈‖x‖⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- **Cutoff approximation** of a smooth `H¹` function: `χ_n v → v` with `∂_j (χ_n v) → ∂_j v`
in `L²` (classical derivatives). -/
theorem exists_cutoff_approx {v : Plane → ℂ} (hv : ContDiff ℝ ∞ v) (hv2 : MemLp v 2 volume)
    (hdv : ∀ j, MemLp (fun x => fderiv ℝ v x (e j)) 2 volume) :
    ∃ w : ℕ → Plane → ℂ, (∀ n, ContDiff ℝ ∞ (w n) ∧ HasCompactSupport (w n)) ∧
      Tendsto (fun n => eLpNorm (w n - v) 2 volume) atTop (𝓝 0) ∧
      ∀ j, Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (w n) x (e j) - fderiv ℝ v x (e j)) 2
        volume) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_fderiv_cutoffFn_le
  have hsm : ∀ n, ContDiff ℝ ∞ (fun x => cutoffFn n x • v x) := fun n =>
    (cutoffFn_contDiff n).smul hv
  have hder : ∀ n x j, fderiv ℝ (fun x => cutoffFn n x • v x) x (e j) =
      cutoffFn n x • fderiv ℝ v x (e j) + fderiv ℝ (cutoffFn n) x (e j) • v x := by
    intro n x j
    have : HasFDerivAt (fun x => cutoffFn n x • v x) _ x :=
      (((cutoffFn_contDiff n).differentiable (by simp)) x).hasFDerivAt.smul
        ((hv.differentiable (by simp)) x).hasFDerivAt
    rw [this.fderiv]
    simp
  have hgrad : ∀ n x j, ‖fderiv ℝ (cutoffFn n) x (e j)‖ ≤ C / ((n : ℝ) + 1) := fun n x j =>
    ((fderiv ℝ (cutoffFn n) x).le_opNorm (e j)).trans
      (by simpa [norm_e] using hC n x)
  have hc1 : ∀ n x, ‖cutoffFn n x - 1‖ ≤ 1 := fun n x => by
    have h1 := cutoffFn_nonneg n x
    have h2 := cutoffFn_le_one n x
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hsub : ∀ n x, cutoffFn n x • v x - v x = (cutoffFn n x - 1) • v x := fun n x => by
    rw [sub_smul, one_smul]
  have hlim0 : ∀ x : Plane, Tendsto (fun n : ℕ => C * (1 / ((n : ℝ) + 1)) * ‖v x‖) atTop (𝓝 0) :=
    fun x => by
      simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat).const_mul C).mul_const ‖v x‖
  refine ⟨fun n x => cutoffFn n x • v x, fun n => ⟨hsm n, ?_⟩, ?_, fun j => ?_⟩
  · exact (cutoffFn_hasCompactSupport n).smul_right
  · refine tendsto_eLpNorm_two_of_dominated (H := fun x => ‖v x‖) hv2.norm
      (fun n => ((hsm n).continuous.sub hv.continuous).aestronglyMeasurable)
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · simp only [Pi.sub_apply]
      rw [hsub, norm_smul]
      calc _ ≤ 1 * ‖v x‖ := by gcongr; exact hc1 n x
        _ = _ := one_mul _
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_cutoffFn_eq_one x] with n hn
      simp [hn]
  · have hF : ∀ n x, fderiv ℝ (fun x => cutoffFn n x • v x) x (e j) - fderiv ℝ v x (e j) =
        (cutoffFn n x - 1) • fderiv ℝ v x (e j) + fderiv ℝ (cutoffFn n) x (e j) • v x := by
      intro n x
      rw [hder, sub_smul, one_smul]; abel
    have hcont : ∀ n, Continuous fun x => fderiv ℝ (fun x => cutoffFn n x • v x) x (e j) -
        fderiv ℝ v x (e j) := fun n =>
      (((hsm n).continuous_fderiv (by simp)).clm_apply continuous_const).sub
        ((hv.continuous_fderiv (by simp)).clm_apply continuous_const)
    refine tendsto_eLpNorm_two_of_dominated (H := fun x => ‖fderiv ℝ v x (e j)‖ + C * ‖v x‖)
      ((hdv j).norm.add (hv2.norm.const_mul C))
      (fun n => (hcont n).aestronglyMeasurable)
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [hF]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      have h3 : ‖fderiv ℝ (cutoffFn n) x (e j)‖ ≤ C := (hgrad n x j).trans
        (div_le_self hC0 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
      gcongr
      · calc _ ≤ 1 * ‖fderiv ℝ v x (e j)‖ := by gcongr; exact hc1 n x
          _ = _ := one_mul _
    · refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ (hlim0 x)
      filter_upwards [eventually_cutoffFn_eq_one x] with n hn
      rw [hF, hn]
      simp only [sub_self, zero_smul, zero_add, norm_smul]
      calc _ ≤ (C / ((n : ℝ) + 1)) * ‖v x‖ := by gcongr; exact hgrad n x j
        _ = _ := by rw [mul_one_div]

/-- Normed mollifier bump with radius `1/(n+1)`. -/
private noncomputable def mollBump (n : ℕ) : ContDiffBump (0 : Plane) :=
  ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity,
    by
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ (by positivity) this]; nlinarith⟩

private lemma tendsto_mollBump_rOut : Tendsto (fun n => (mollBump n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma memLp_mollify {ρ : Plane → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (h0 : ∀ x, 0 ≤ ρ x) (h1 : ∫ x, ρ x = 1) {f : Plane → ℂ} (hf : MemLp f 2 volume) :
    MemLp (mollify ρ f) 2 volume :=
  (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2
    (lt_of_le_of_lt (eLpNorm_two_mollify_le hρ hc h0 h1 hf) hf.eLpNorm_lt_top)

private lemma exists_approx {u : Plane → ℂ} {g : Fin 2 → Plane → ℂ} (hu : MemLp u 2 volume)
    (hg : ∀ j, MemLp (g j) 2 volume) (hw : ∀ j, HasWeakPartial j u (g j)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : Plane → ℂ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      eLpNorm (v - u) 2 volume ≤ ENNReal.ofReal δ ∧
      ∀ j, eLpNorm (fun x => fderiv ℝ v x (e j) - g j x) 2 volume ≤ ENNReal.ofReal δ := by
  have hδ2 : 0 < δ / 2 := by positivity
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (δ / 2) := by simpa using hδ2
  have hu' := ENNReal.tendsto_nhds_zero.1
    (tendsto_eLpNorm_two_mollify_sub tendsto_mollBump_rOut hu) _ hpos
  have hg' := fun j => ENNReal.tendsto_nhds_zero.1
    (tendsto_eLpNorm_two_mollify_sub tendsto_mollBump_rOut (hg j)) _ hpos
  obtain ⟨n, hn0, hn1, hn2⟩ : ∃ n, _ ∧ _ ∧ _ := (hu'.and ((hg' 0).and (hg' 1))).exists
  have hgn : ∀ j, eLpNorm (mollify ((mollBump n).normed volume) (g j) - g j) 2 volume ≤
      ENNReal.ofReal (δ / 2) := fun j => by fin_cases j <;> assumption
  set ρ := (mollBump n).normed volume with hρ
  have hρs : ContDiff ℝ ∞ ρ := (mollBump n).contDiff_normed
  have hρc : HasCompactSupport ρ := (mollBump n).hasCompactSupport_normed
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => (mollBump n).nonneg_normed x
  have hρ1 : ∫ x, ρ x = 1 := (mollBump n).integral_normed
  set v₀ := mollify ρ u with hv₀
  have hv₀s : ContDiff ℝ ∞ v₀ := mollify_contDiff hρs hρc (hu.locallyIntegrable (by norm_num))
  have hder : ∀ j, (fun x => fderiv ℝ v₀ x (e j)) = mollify ρ (g j) := fun j =>
    funext fun x => fderiv_mollify_apply_e hρs hρc (hw j) x
  have hdv : ∀ j, MemLp (fun x => fderiv ℝ v₀ x (e j)) 2 volume := fun j => by
    rw [hder]; exact memLp_mollify hρs hρc hρ0 hρ1 (hg j)
  obtain ⟨w, hw1, hw2, hw3⟩ := exists_cutoff_approx hv₀s
    (memLp_mollify hρs hρc hρ0 hρ1 hu) hdv
  have hw2' := ENNReal.tendsto_nhds_zero.1 hw2 _ hpos
  have hw3' := fun j => ENNReal.tendsto_nhds_zero.1 (hw3 j) _ hpos
  obtain ⟨m, hm0, hm1, hm2⟩ : ∃ m, _ ∧ _ ∧ _ := (hw2'.and ((hw3' 0).and (hw3' 1))).exists
  have hwj : ∀ j, eLpNorm (fun x => fderiv ℝ (w m) x (e j) - fderiv ℝ v₀ x (e j)) 2 volume ≤
      ENNReal.ofReal (δ / 2) := fun j => by fin_cases j <;> assumption
  have hhalf : ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) = ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_add hδ2.le hδ2.le]; congr 1; ring
  refine ⟨w m, (hw1 m).1, (hw1 m).2, ?_, fun j => ?_⟩
  · calc eLpNorm (w m - u) 2 volume = eLpNorm ((w m - v₀) + (v₀ - u)) 2 volume := by
          congr 1; funext x; simp
      _ ≤ eLpNorm (w m - v₀) 2 volume + eLpNorm (v₀ - u) 2 volume := eLpNorm_add_le (by norm_num)
      _ ≤ _ := by rw [← hhalf]; gcongr
  · calc eLpNorm (fun x => fderiv ℝ (w m) x (e j) - g j x) 2 volume
        = eLpNorm ((fun x => fderiv ℝ (w m) x (e j) - fderiv ℝ v₀ x (e j)) +
            (mollify ρ (g j) - g j)) 2 volume := by
          rw [← hder j]; congr 1; funext x; simp
      _ ≤ _ := eLpNorm_add_le (by norm_num)
      _ ≤ _ := by rw [← hhalf]; gcongr; exact hwj j; exact hgn j

/-- **Density of `C_c^∞` in `H¹(ℝ²)`.** If `u, g₀, g₁ ∈ L²` with `g_j = ∂_j u` weakly, there are
smooth compactly supported `v n` with `v n → u` and `∂_j (v n) → g_j` in `L²`. -/
theorem h1_density {u : Plane → ℂ} {g : Fin 2 → Plane → ℂ} (hu : MemLp u 2 volume)
    (hg : ∀ j, MemLp (g j) 2 volume) (hw : ∀ j, HasWeakPartial j u (g j)) :
    ∃ v : ℕ → Plane → ℂ, (∀ n, ContDiff ℝ ∞ (v n) ∧ HasCompactSupport (v n)) ∧
      Tendsto (fun n => eLpNorm (v n - u) 2 volume) atTop (𝓝 0) ∧
      ∀ j, Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (v n) x (e j) - g j x) 2 volume)
        atTop (𝓝 0) := by
  have hex : ∀ n : ℕ, ∃ v : Plane → ℂ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      eLpNorm (v - u) 2 volume ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) ∧
      ∀ j, eLpNorm (fun x => fderiv ℝ v x (e j) - g j x) 2 volume ≤
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n =>
    exists_approx hu hg hw (by positivity)
  choose v h1 h2 h3 h4 using hex
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat)
  refine ⟨v, fun n => ⟨h1 n, h2 n⟩, ?_, fun j => ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => zero_le) h3
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => zero_le) (fun n => h4 n j)

end Magnetic
