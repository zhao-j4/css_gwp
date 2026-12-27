module

public import css_gwp.Magnetic.Analysis.WeakDeriv.Approx
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The product rule for weak derivatives

`HasWeakDeriv.bilin`: if `f, g` have weak derivatives `f', g'` in the direction `v` on `Ω` and
`f g`, `f' g`, `f g'` are locally integrable on `Ω`, then `∂_v (f g) = f' g + f g'` weakly. No
integrability exponents are involved: one applies the chain rule to the truncated products
`(y, z) ↦ T_n(y) T_n(z)`, whose derivatives are bounded, and lets `n → ∞` by dominated convergence.

`HasWeakDeriv.mul` is the case of scalar functions, and `HasWeakDeriv.mul_of_memLp` its version
with conjugate exponents.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff

public section

namespace Magnetic

section Truncation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Smooth truncation at scale `M`: the identity on the ball of radius `M`, and `0` off the ball of
radius `2 M`. -/
private noncomputable def trunc (M : ℝ) (z : F) : F :=
  (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : F)) (M⁻¹ • z) • z

private lemma contDiff_trunc (M : ℝ) : ContDiff ℝ ∞ (trunc M : F → F) :=
  ((ContDiffBump.contDiff _).comp (contDiff_const_smul _)).smul contDiff_id

private lemma norm_trunc_le (M : ℝ) (z : F) : ‖trunc M z‖ ≤ ‖z‖ := by
  rw [trunc, norm_smul, Real.norm_of_nonneg (ContDiffBump.nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (ContDiffBump.le_one _)

private lemma norm_trunc_le_two_mul {M : ℝ} (hM : 0 < M) (z : F) : ‖trunc M z‖ ≤ 2 * M := by
  by_cases hz : ‖z‖ ≤ 2 * M
  · exact (norm_trunc_le M z).trans hz
  · have : (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : F)) (M⁻¹ • z) = 0 := by
      refine ContDiffBump.zero_of_le_dist _ ?_
      rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hM.le, inv_mul_eq_div,
        le_div_iff₀ hM]
      exact (not_le.1 hz).le
    rw [trunc, this, zero_smul, norm_zero]
    positivity

private lemma trunc_eventuallyEq {M : ℝ} {z : F} (hz : ‖z‖ < M) :
    (trunc M : F → F) =ᶠ[𝓝 z] id := by
  have hM : 0 < M := (norm_nonneg _).trans_lt hz
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hy
  have : (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : F)) (M⁻¹ • y) = 1 := by
    refine ContDiffBump.one_of_mem_closedBall _ ?_
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hM.le, inv_mul_eq_div,
      div_le_one hM]
    exact le_of_lt hy
  rw [trunc, this, one_smul, id]

private lemma exists_fderiv_trunc_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, 0 < M → ∀ z : F, ‖fderiv ℝ (trunc M) z‖ ≤ C := by
  have hc : HasCompactSupport (trunc 1 : F → F) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : F) 2)
      fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    by_contra! hcon
    refine hz ?_
    rw [trunc, ContDiffBump.zero_of_le_dist _ (by simpa using hcon.le), zero_smul]
  obtain ⟨C, hC⟩ := ((contDiff_trunc 1).continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hc.fderiv ℝ)
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun M hM z => ?_⟩
  have h1 : (trunc M : F → F) = fun z => M • trunc 1 (M⁻¹ • z) := by
    funext z
    simp only [trunc, inv_one, one_smul]
    rw [smul_comm, smul_inv_smul₀ hM.ne']
  have h2 : HasFDerivAt (trunc M : F → F)
      (M • (fderiv ℝ (trunc 1) (M⁻¹ • z)).comp (M⁻¹ • ContinuousLinearMap.id ℝ F)) z := by
    rw [h1]
    exact (((contDiff_trunc 1).differentiable (by simp) _).hasFDerivAt.comp z
      ((hasFDerivAt_id z).const_smul M⁻¹)).const_smul M
  rw [h2.fderiv, ContinuousLinearMap.comp_smul, smul_inv_smul₀ hM.ne', ContinuousLinearMap.comp_id]
  exact hC _

end Truncation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure]
  {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] {Ω : Set E} {v : E}

omit [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure] in
/-- The weak derivative of a pair. -/
theorem HasWeakDeriv.prodMk [CompleteSpace F] [CompleteSpace G] {f f' : E → F} {g g' : E → G}
    (hf : HasWeakDeriv Ω v f f') (hg : HasWeakDeriv Ω v g g') :
    HasWeakDeriv Ω v (fun x => (f x, g x)) (fun x => (f' x, g' x)) := by
  simpa using (hf.clm_comp (ContinuousLinearMap.inl ℝ F G)).add
    (hg.clm_comp (ContinuousLinearMap.inr ℝ F G))

/-- **Product rule for weak derivatives**, for a continuous bilinear map `B`: if the products
`|f| |g|`, `|f'| |g|`, `|f| |g'|` are locally integrable on `Ω`, then
`∂_v B(f, g) = B(f', g) + B(f, g')` weakly on `Ω`. -/
theorem HasWeakDeriv.bilin [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (B : F →L[ℝ] G →L[ℝ] H) (hΩ : IsOpen Ω) {f f' : E → F} {g g' : E → G}
    (hf : HasWeakDeriv Ω v f f') (hg : HasWeakDeriv Ω v g g')
    (h0 : LocallyIntegrableOn (fun x => ‖f x‖ * ‖g x‖) Ω)
    (h1 : LocallyIntegrableOn (fun x => ‖f' x‖ * ‖g x‖) Ω)
    (h2 : LocallyIntegrableOn (fun x => ‖f x‖ * ‖g' x‖) Ω) :
    HasWeakDeriv Ω v (fun x => B (f x) (g x)) (fun x => B (f' x) (g x) + B (f x) (g' x)) := by
  have := FiniteDimensional.completeSpace ℝ F
  have := FiniteDimensional.completeSpace ℝ G
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_fderiv_trunc_bound (F := F)
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_fderiv_trunc_bound (F := G)
  have hB : ∀ y z, ‖B y z‖ ≤ ‖B‖ * ‖y‖ * ‖z‖ := B.le_opNorm₂
  -- the truncated products
  set S : ℕ → F × G → H := fun n q => B (trunc (n + 1) q.1) (trunc (n + 1) q.2) with hS
  have hn : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  have hSd : ∀ n q, HasFDerivAt (S n)
      ((B.precompR (F × G) (trunc (n + 1) q.1)
          ((fderiv ℝ (trunc (n + 1)) q.2).comp (ContinuousLinearMap.snd ℝ F G))) +
        (B.precompL (F × G) ((fderiv ℝ (trunc (n + 1)) q.1).comp (ContinuousLinearMap.fst ℝ F G))
          (trunc (n + 1) q.2))) q := by
    intro n q
    exact B.hasFDerivAt_of_bilinear
      (((contDiff_trunc _).differentiable (by simp) q.1).hasFDerivAt.comp q hasFDerivAt_fst)
      (((contDiff_trunc _).differentiable (by simp) q.2).hasFDerivAt.comp q hasFDerivAt_snd)
  have hSd' : ∀ n q w, fderiv ℝ (S n) q w =
      B (fderiv ℝ (trunc (n + 1)) q.1 w.1) (trunc (n + 1) q.2) +
        B (trunc (n + 1) q.1) (fderiv ℝ (trunc (n + 1)) q.2 w.2) := by
    intro n q w
    rw [(hSd n q).fderiv, add_comm]
    rfl
  have hSc : ∀ n, ContDiff ℝ 1 (S n) := fun n =>
    B.isBoundedBilinearMap.contDiff.comp
      ((((contDiff_trunc _).comp contDiff_fst).prodMk ((contDiff_trunc _).comp contDiff_snd)).of_le
        (by simp))
  have hSb : ∀ n q, ‖fderiv ℝ (S n) q‖ ≤
      ‖B‖ * C₁ * (2 * (n + 1)) + ‖B‖ * (2 * (n + 1)) * C₂ := by
    intro n q
    refine ContinuousLinearMap.opNorm_le_bound _ (by have := hn n; positivity) fun w => ?_
    rw [hSd']
    have e1 : ‖fderiv ℝ (trunc (n + 1)) q.1 w.1‖ ≤ C₁ * ‖w‖ :=
      ((fderiv ℝ _ _).le_of_opNorm_le (hC₁ _ (hn n) _) _).trans (by gcongr; exact norm_fst_le w)
    have e2 : ‖fderiv ℝ (trunc (n + 1)) q.2 w.2‖ ≤ C₂ * ‖w‖ :=
      ((fderiv ℝ _ _).le_of_opNorm_le (hC₂ _ (hn n) _) _).trans (by gcongr; exact norm_snd_le w)
    have hn' := hn n
    calc _ ≤ ‖B‖ * (C₁ * ‖w‖) * (2 * (n + 1)) + ‖B‖ * (2 * (n + 1)) * (C₂ * ‖w‖) := by
          refine (norm_add_le _ _).trans (add_le_add ((hB _ _).trans ?_) ((hB _ _).trans ?_))
          · gcongr
            exact norm_trunc_le_two_mul (hn n) _
          · gcongr
            exact norm_trunc_le_two_mul (hn n) _
      _ = _ := by ring
  have key := fun n => (hf.prodMk hg).comp_smooth hΩ (hSc n) (hSb n)
  simp only [hSd'] at key
  have hlarge : ∀ r : ℝ, ∀ᶠ n : ℕ in atTop, r < n + 1 := fun r => by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)] with n hn
    linarith
  refine HasWeakDeriv.of_tendsto_ae hΩ.measurableSet key (h0.smul ‖B‖)
    ((h1.smul (‖B‖ * C₁)).add (h2.smul (‖B‖ * C₂)))
    (fun n => Eventually.of_forall fun x => ?_) (fun n => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · simp only [hS, Pi.smul_apply, smul_eq_mul]
    refine (hB _ _).trans ?_
    rw [mul_assoc]
    gcongr <;> exact norm_trunc_le _ _
  · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have e1 : ‖fderiv ℝ (trunc (n + 1)) (f x) (f' x)‖ ≤ C₁ * ‖f' x‖ :=
      (fderiv ℝ _ _).le_of_opNorm_le (hC₁ _ (hn n) _) _
    have e2 : ‖fderiv ℝ (trunc (n + 1)) (g x) (g' x)‖ ≤ C₂ * ‖g' x‖ :=
      (fderiv ℝ _ _).le_of_opNorm_le (hC₂ _ (hn n) _) _
    calc _ ≤ ‖B‖ * (C₁ * ‖f' x‖) * ‖g x‖ + ‖B‖ * ‖f x‖ * (C₂ * ‖g' x‖) := by
          refine (norm_add_le _ _).trans (add_le_add ((hB _ _).trans ?_) ((hB _ _).trans ?_))
          · gcongr
            exact norm_trunc_le _ _
          · gcongr
            exact norm_trunc_le _ _
      _ = _ := by ring
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlarge ‖f x‖, hlarge ‖g x‖] with n h3 h4
    simp only [hS, (trunc_eventuallyEq h3).eq_of_nhds, (trunc_eventuallyEq h4).eq_of_nhds, id]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlarge ‖f x‖, hlarge ‖g x‖] with n h3 h4
    simp only [(trunc_eventuallyEq h3).fderiv_eq, (trunc_eventuallyEq h4).fderiv_eq,
      (trunc_eventuallyEq h3).eq_of_nhds, (trunc_eventuallyEq h4).eq_of_nhds, id, fderiv_id,
      ContinuousLinearMap.id_apply]

end Magnetic
