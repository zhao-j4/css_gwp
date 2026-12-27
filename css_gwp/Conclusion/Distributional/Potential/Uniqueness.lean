module

public import css_gwp.Conclusion.Distributional.Defs
import css_gwp.Magnetic.Heat.HeatOp
import css_gwp.Magnetic.Heat.HeatBounds
import css_gwp.Magnetic.Heat.Initial
import css_gwp.Magnetic.Parabolic.MaxPrincipleKernel
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniqueness for weak solutions of the heat equation with values in the dual of `L²`

A bounded, weakly continuous family `U s` of functionals on `L²(ℝ²)` with `U 0 = 0` and
`U σ ψ = ∫₀^σ U r (Δψ) dr` for test functions `ψ` vanishes.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff InnerProductSpace

namespace Magnetic

open Magnetic.Heat

noncomputable section

private abbrev L2P := Lp ℝ 2 (volume : Measure Plane)

/-- `e^{τΔ} f` as an element of `L²`, and `f` itself for `τ ≤ 0`. -/
private noncomputable def heatL2 {f : Plane → ℝ} (hf : MemLp f 2 volume) (τ : ℝ) : L2P :=
  if h : 0 < τ then (memLp_heat h one_le_two le_rfl hf).toLp _ else hf.toLp f

private lemma heatL2_pos {f : Plane → ℝ} (hf : MemLp f 2 volume) {τ : ℝ} (h : 0 < τ) :
    heatL2 hf τ =ᵐ[volume] heat τ f := by
  rw [heatL2, dite_eq_left h]
  exact MemLp.coeFn_toLp _

private lemma heatL2_zero {f : Plane → ℝ} (hf : MemLp f 2 volume) : heatL2 hf 0 = hf.toLp f := by
  simp [heatL2]

private lemma tendsto_heatL2_zero {f : Plane → ℝ} (hf : MemLp f 2 volume) :
    Tendsto (heatL2 hf) (𝓝[>] 0) (𝓝 (heatL2 hf 0)) := by
  have hfc : MemLp (fun x => (f x : ℂ)) 2 volume := hf.ofReal
  rw [tendsto_iff_edist_tendsto_0]
  refine (tendsto_eLpNorm_heat_sub hfc).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  rw [heatL2_zero, heatL2, dite_eq_left hτ, Lp.edist_toLp_toLp]
  have e : (heat τ (fun x => (f x : ℂ)) - fun x => (f x : ℂ)) =
      fun x => (((heat τ f - f) x : ℝ) : ℂ) := by
    funext x
    have h1 := heat_clm (heatAdm_of_memLp one_le_two hf) Complex.ofRealCLM hτ x
    simp only [Complex.ofRealCLM_apply] at h1
    simp only [Pi.sub_apply, Complex.ofReal_sub, h1]
  rw [e]
  have hm : AEStronglyMeasurable (heat τ f - f) volume :=
    (memLp_heat hτ one_le_two le_rfl hf).aestronglyMeasurable.sub hf.aestronglyMeasurable
  exact eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hm) hm
    (Eventually.of_forall fun x => Complex.norm_real _)

private lemma dist_heatL2_le {f : Plane → ℝ} (hf : MemLp f 2 volume) {τ r : ℝ} (hτ : 0 < τ)
    (hr : τ < r) : dist (heatL2 hf r) (heatL2 hf τ) ≤ dist (heatL2 hf (r - τ)) (heatL2 hf 0) := by
  have hd : 0 < r - τ := sub_pos.2 hr
  have h1 : MemLp (heat (r - τ) f) 2 volume := memLp_heat hd one_le_two le_rfl hf
  have h2 : MemLp (heat (r - τ) f - f) 2 volume := h1.sub hf
  have e : (heatL2 hf r : Plane → ℝ) - heatL2 hf τ =ᵐ[volume] heat τ (heat (r - τ) f - f) := by
    filter_upwards [heatL2_pos hf (hτ.trans hr), heatL2_pos hf hτ] with x hx hy
    rw [Pi.sub_apply, hx, hy, heat_sub (heatAdm_of_memLp one_le_two h1)
      (heatAdm_of_memLp one_le_two hf) hτ, heat_heat (heatAdm_of_memLp one_le_two hf) hτ hd]
    rw [add_sub_cancel]
  have e0 : (heatL2 hf (r - τ) : Plane → ℝ) - heatL2 hf 0 =ᵐ[volume] heat (r - τ) f - f := by
    rw [heatL2_zero]
    filter_upwards [heatL2_pos hf hd, hf.coeFn_toLp] with x hx hy
    simp only [Pi.sub_apply, hx, hy]
  rw [Lp.dist_def, Lp.dist_def, eLpNorm_congr_ae e, eLpNorm_congr_ae e0]
  exact ENNReal.toReal_mono h2.eLpNorm_ne_top
    (eLpNorm_heat_le_self h2.aestronglyMeasurable hτ one_le_two)

private lemma continuousOn_heatL2 {f : Plane → ℝ} (hf : MemLp f 2 volume) :
    ContinuousOn (heatL2 hf) (Ici 0) := by
  have h0 : Tendsto (fun d => dist (heatL2 hf d) (heatL2 hf 0)) (𝓝[≥] 0) (𝓝 0) := by
    have h : ContinuousWithinAt (heatL2 hf) (Ici 0) 0 := by
      rw [← continuousWithinAt_Ioi_iff_Ici]
      exact tendsto_heatL2_zero hf
    exact tendsto_iff_dist_tendsto_zero.1 h
  intro τ (hτ : 0 ≤ τ)
  rcases hτ.eq_or_lt with rfl | hτ
  · exact tendsto_iff_dist_tendsto_zero.2 h0
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  have hb : ∀ r, 0 < r → dist (heatL2 hf r) (heatL2 hf τ) ≤
      dist (heatL2 hf |r - τ|) (heatL2 hf 0) := by
    intro r hr
    rcases lt_trichotomy r τ with h | h | h
    · rw [dist_comm, abs_of_neg (sub_neg.2 h), neg_sub]
      exact dist_heatL2_le hf hr h
    · subst h
      simp
    · rw [abs_of_pos (sub_pos.2 h)]
      exact dist_heatL2_le hf hτ h
  have hlim : Tendsto (fun r => |r - τ|) (𝓝 τ) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun r => abs_nonneg _⟩
    have h : Continuous fun r : ℝ => |r - τ| := by fun_prop
    simpa using h.tendsto τ
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    ((h0.comp hlim).mono_left nhdsWithin_le_nhds)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hτ)] with r hr
  exact hb r hr

/-- A uniformly bounded, strongly continuous family of functionals applied to a continuous path. -/
private lemma continuousOn_apply_path {A : Set ℝ} {U : ℝ → L2P →L[ℝ] ℝ} {C : ℝ}
    (hC : ∀ s ∈ A, ‖U s‖ ≤ C) (hU : ∀ f, ContinuousOn (fun s => U s f) A) {v : ℝ → L2P}
    (hv : ContinuousOn v A) : ContinuousOn (fun s => U s (v s)) A := by
  intro s hs
  have h1 : Tendsto (fun r => U r (v r - v s)) (𝓝[A] s) (𝓝 0) := by
    have h2 : Tendsto (fun r => C * ‖v r - v s‖) (𝓝[A] s) (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 (hv s hs)).const_mul C
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (U r).le_of_opNorm_le (hC r hr) _
  have h3 := h1.add (hU (v s) s hs)
  rw [zero_add] at h3
  refine h3.congr fun r => ?_
  rw [map_sub, sub_add_cancel]

section Unique

variable {S C : ℝ} {U : ℝ → L2P →L[ℝ] ℝ}

/-- The equation extends from test functions to smooth functions with `f, ∂f, Δf ∈ L²`. -/
private lemma weakHeat_extend (hC : ∀ s ∈ Icc 0 S, ‖U s‖ ≤ C)
    (hcont : ∀ f, ContinuousOn (fun s => U s f) (Icc 0 S))
    (heq : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ (hψ : MemLp ψ 2 volume)
      (hΔ : MemLp (planeLap ψ) 2 volume), ∀ σ ∈ Icc 0 S,
        U σ (hψ.toLp ψ) = ∫ r in (0 : ℝ)..σ, U r (hΔ.toLp _))
    {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : MemLp f 2 volume)
    (h1 : ∀ j, MemLp (fun x => fderiv ℝ f x (e j)) 2 volume) (hΔ : MemLp (planeLap f) 2 volume)
    {σ : ℝ} (hσ : σ ∈ Icc 0 S) :
    U σ (h0.toLp f) = ∫ r in (0 : ℝ)..σ, U r (hΔ.toLp _) := by
  obtain ⟨χ, K, hK, hχ⟩ := exists_spaceCutoff
  have hsm : ∀ n, ContDiff ℝ ∞ (fun x => χ n x * f x) := fun n => (hχ n).1.mul hf
  have hcs : ∀ n, HasCompactSupport (fun x => χ n x * f x) := fun n => (hχ n).2.1.mul_right
  have hd : ∀ (g : Plane → ℝ), ContDiff ℝ ∞ g → ∀ j,
      ContDiff ℝ ∞ (fun x => fderiv ℝ g x (e j)) := fun g hg j =>
    (hg.fderiv_right (by simp)).clm_apply contDiff_const
  have hlapc : ∀ (g : Plane → ℝ), ContDiff ℝ ∞ g → Continuous (planeLap g) := fun g hg =>
    continuous_finsetSum _ fun l _ => (hd _ (hd g hg l) l).continuous
  have hχ1 : ∀ x : Plane, ∀ᶠ n in atTop, χ n x = 1 := by
    intro x
    obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hn
    refine (hχ n).2.2.2.2.1 x (hN.trans ?_)
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have habs : ∀ n x, |χ n x| ≤ 1 := fun n x => by
    rw [abs_of_nonneg ((hχ n).2.2.1 x)]
    exact (hχ n).2.2.2.1 x
  -- dominated convergence in `L²`
  have hL2 : ∀ (g : ℕ → Plane → ℝ) (g0 G : Plane → ℝ), (∀ n, Continuous (g n)) →
      (∀ n, MemLp (g n) 2 volume) → ∀ (hg0 : MemLp g0 2 volume), MemLp G 2 volume →
      (∀ n x, ‖g n x‖ ≤ G x) → (∀ x, Tendsto (fun n => g n x) atTop (𝓝 (g0 x))) →
      ∀ hg : ∀ n, MemLp (g n) 2 volume,
        Tendsto (fun n => (hg n).toLp (g n)) atTop (𝓝 (hg0.toLp g0)) := by
    intro g g0 G hgc _ hg0 hG hb hlim hg
    have e : ∀ n, ‖(hg n).toLp (g n) - hg0.toLp g0‖ ^ 2 = ∫ x, (g n x - g0 x) ^ 2 := by
      intro n
      rw [← MemLp.toLp_sub, ← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [((hg n).sub hg0).coeFn_toLp] with x hx
      rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Pi.sub_apply]
    have h1 : Tendsto (fun n => ∫ x, (g n x - g0 x) ^ 2) atTop (𝓝 (∫ _ : Plane, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun x => (G x + ‖g0 x‖) ^ 2)
        (fun n => ?_) (hG.add hg0.norm).integrable_sq (fun n => Eventually.of_forall fun x => ?_)
        (Eventually.of_forall fun x => ?_)
      · exact (((hgc n).aestronglyMeasurable.sub hg0.aestronglyMeasurable).pow 2)
      · rw [norm_pow]
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add (hb n x) le_rfl)
      · have h := ((hlim x).sub_const (g0 x)).pow 2
        rwa [sub_self, zero_pow two_ne_zero] at h
    rw [integral_zero] at h1
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 := h1.sqrt
    rw [Real.sqrt_zero] at h2
    refine h2.congr fun n => ?_
    rw [← e n, Real.sqrt_sq (norm_nonneg _)]
  have hmem : ∀ n, MemLp (fun x => χ n x * f x) 2 volume := fun n =>
    (hsm n).continuous.memLp_of_hasCompactSupport (hcs n)
  have hmemΔ : ∀ n, MemLp (planeLap fun x => χ n x * f x) 2 volume := fun n => by
    refine (hlapc _ (hsm n)).memLp_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (hcs n) fun x hx => ?_
    refine Finset.sum_eq_zero fun l _ => ?_
    have h : (fun y => fderiv ℝ (fun x => χ n x * f x) y (e l)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 hx).fderiv (𝕜 := ℝ)] with y hy
      rw [hy]
      simp
    rw [h.fderiv_eq]
    simp
  have hlim0 : Tendsto (fun n => (hmem n).toLp _) atTop (𝓝 (h0.toLp f)) := by
    refine hL2 _ f (fun x => ‖f x‖) (fun n => (hsm n).continuous) hmem h0 h0.norm ?_ ?_ hmem
    · intro n x
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (habs n x)
    · intro x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hχ1 x] with n hn using by rw [hn, one_mul]
  have hlap : ∀ n x, planeLap (fun x => χ n x * f x) x = χ n x * planeLap f x +
      ∑ l, (2 * (fderiv ℝ (χ n) x (e l) * fderiv ℝ f x (e l)) +
        fderiv ℝ (fun y => fderiv ℝ (χ n) y (e l)) x (e l) * f x) := by
    intro n x
    unfold planeLap
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hdiff : ∀ (g : Plane → ℝ), ContDiff ℝ ∞ g → Differentiable ℝ g := fun g hg =>
      hg.differentiable (by simp)
    have h1 : (fun y => fderiv ℝ (fun x => χ n x * f x) y (e l)) = fun y =>
        χ n y * fderiv ℝ f y (e l) + fderiv ℝ (χ n) y (e l) * f y := by
      funext y
      rw [fderiv_fun_mul (hdiff _ (hχ n).1 y) (hdiff _ hf y)]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
      ring
    have a1 := hdiff _ (hχ n).1 x
    have a2 := hdiff _ (hd f hf l) x
    have a3 := hdiff _ (hd _ (hχ n).1 l) x
    have a4 := hdiff _ hf x
    rw [h1, fderiv_fun_add (a1.fun_mul a2) (a3.fun_mul a4), fderiv_fun_mul a1 a2,
      fderiv_fun_mul a3 a4]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  have hdec : Tendsto (fun n : ℕ => K / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hKn : ∀ n : ℕ, K / ((n : ℝ) + 1) ≤ K := fun n =>
    div_le_self hK (by have := n.cast_nonneg (α := ℝ); linarith)
  have hlimΔ : Tendsto (fun n => (hmemΔ n).toLp _) atTop (𝓝 (hΔ.toLp _)) := by
    refine hL2 _ (planeLap f) (fun x => ‖planeLap f x‖ +
      ∑ l, (2 * (K * ‖fderiv ℝ f x (e l)‖) + K * ‖f x‖)) (fun n => hlapc _ (hsm n)) hmemΔ hΔ
      ?_ ?_ ?_ hmemΔ
    · refine hΔ.norm.add (memLp_finsetSum _ fun l _ => ?_)
      exact (((h1 l).norm.const_mul K).const_mul 2).add (h0.norm.const_mul K)
    · intro n x
      rw [hlap]
      refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun l _ => (norm_add_le _ _).trans (add_le_add ?_ ?_))))
      · rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (habs n x)
      · rw [norm_mul, norm_mul, Real.norm_two]
        gcongr
        exact ((hχ n).2.2.2.2.2.1 l x).trans (hKn n)
      · rw [norm_mul]
        gcongr
        exact ((hχ n).2.2.2.2.2.2 l x).trans (hKn n)
    · intro x
      have h2 : Tendsto (fun n => χ n x * planeLap f x) atTop (𝓝 (planeLap f x)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hχ1 x] with n hn using by rw [hn, one_mul]
      have h3 : ∀ l : Fin 2, Tendsto (fun n => fderiv ℝ (χ n) x (e l)) atTop (𝓝 0) := fun l =>
        squeeze_zero_norm (fun n => (hχ n).2.2.2.2.2.1 l x) hdec
      have h4 : ∀ l : Fin 2, Tendsto
          (fun n => fderiv ℝ (fun y => fderiv ℝ (χ n) y (e l)) x (e l)) atTop (𝓝 0) := fun l =>
        squeeze_zero_norm (fun n => (hχ n).2.2.2.2.2.2 l x) hdec
      have h5 := h2.add (tendsto_finsetSum Finset.univ fun l _ =>
        (((h3 l).mul_const (fderiv ℝ f x (e l))).const_mul 2).add ((h4 l).mul_const (f x)))
      simp only [zero_mul, mul_zero, add_zero, Finset.sum_const_zero] at h5
      exact h5.congr fun n => (hlap n x).symm
  have hA : Tendsto (fun n => U σ ((hmem n).toLp _)) atTop (𝓝 (U σ (h0.toLp f))) :=
    ((U σ).continuous.tendsto _).comp hlim0
  have hsub : uIoc 0 σ ⊆ Icc 0 S := by
    rw [uIoc_of_le hσ.1]
    exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hσ.2)
  have hB : Tendsto (fun n => ∫ r in (0 : ℝ)..σ, U r ((hmemΔ n).toLp _)) atTop
      (𝓝 (∫ r in (0 : ℝ)..σ, U r (hΔ.toLp _))) := by
    obtain ⟨M, hM⟩ := (hlimΔ.norm).bddAbove_range
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C * M)
      (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
      intervalIntegrable_const (Eventually.of_forall fun r _ => ?_)
    · exact ((hcont _).mono hsub).aestronglyMeasurable measurableSet_uIoc
    · refine Eventually.of_forall fun r hr => ?_
      refine ((U r).le_of_opNorm_le (hC r (hsub hr)) _).trans ?_
      exact mul_le_mul_of_nonneg_left (hM ⟨n, rfl⟩) ((norm_nonneg _).trans (hC r (hsub hr)))
    · exact ((U r).continuous.tendsto _).comp hlimΔ
  refine tendsto_nhds_unique hA (hB.congr fun n => ?_)
  exact (heq _ (hsm n) (hcs n) (hmem n) (hmemΔ n) σ hσ).symm

end Unique

/-- `∂_τ e^{τΔ}ψ = e^{τΔ}Δψ` in `L²`, for a test function `ψ`. -/
private lemma hasDerivAt_heatL2 {ψ φ : Plane → ℝ} (hψ : MemLp ψ 2 volume)
    (hφ : MemLp φ 2 volume)
    (hder : ∀ t, 0 < t → ∀ x, HasDerivAt (fun r => heat r ψ x) (heat t φ x) t) {τ : ℝ}
    (hτ : 0 < τ) : HasDerivAt (heatL2 hψ) (heatL2 hφ τ) τ := by
  have hcφ : ContinuousOn (fun p : ℝ × Plane => heat p.1 φ p.2) (Ioi 0 ×ˢ univ) :=
    (contDiffOn_heat (heatAdm_of_memLp one_le_two hφ)).continuousOn
  have hcont : ContinuousOn (heatL2 hφ) (Ioi 0) :=
    (continuousOn_heatL2 hφ).mono Ioi_subset_Ici_self
  have key : ∀ r, 0 < r → heatL2 hψ r - heatL2 hψ τ = ∫ t in τ..r, heatL2 hφ t := by
    intro r hr
    have hsub : uIcc τ r ⊆ Ioi 0 := fun t ht => (lt_min hτ hr).trans_le ht.1
    have hsub' : uIoc τ r ⊆ Ioi 0 := uIoc_subset_uIcc.trans hsub
    have hii : IntervalIntegrable (heatL2 hφ) volume τ r := (hcont.mono hsub).intervalIntegrable
    refine ext_inner_left ℝ fun g => ?_
    have hg : MemLp g 2 volume := Lp.memLp g
    have hinn : ∀ (h : L2P) (u : Plane → ℝ), h =ᵐ[volume] u → ⟪g, h⟫_ℝ = ∫ x, g x * u x := by
      intro h u hu
      rw [L2.inner_def]
      refine integral_congr_ae (hu.mono fun x hx => ?_)
      change h x * g x = g x * u x
      rw [hx, mul_comm]
    have hr' : ⟪g, ∫ t in τ..r, heatL2 hφ t⟫_ℝ = ∫ t in τ..r, ∫ x, g x * heat t φ x := by
      have h := (innerSL ℝ g).intervalIntegral_comp_comm hii
      simp only [innerSL_apply_apply] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun t ht => ?_
      exact hinn _ _ (heatL2_pos hφ (hsub ht))
    have hint : Integrable (Function.uncurry fun t x => g x * heat t φ x)
        ((volume.restrict (uIoc τ r)).prod volume) := by
      have hm : AEStronglyMeasurable (Function.uncurry fun t x => g x * heat t φ x)
          ((volume.restrict (uIoc τ r)).prod volume) := by
        refine (hg.aestronglyMeasurable.comp_snd).mul ?_
        have h1 : AEStronglyMeasurable (fun p : ℝ × Plane => heat p.1 φ p.2)
            ((volume.prod volume).restrict (uIoc τ r ×ˢ univ)) :=
          (hcφ.mono (prod_mono hsub' Subset.rfl)).aestronglyMeasurable
            (measurableSet_uIoc.prod MeasurableSet.univ)
        rwa [← Measure.prod_restrict, Measure.restrict_univ] at h1
      have hfin : IsFiniteMeasure (volume.restrict (uIoc τ r)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      rw [integrable_prod_iff hm]
      have hih : ∀ t, 0 < t → Integrable (fun x => g x * heat t φ x) volume := fun t ht =>
        hg.integrable_mul (memLp_heat ht one_le_two le_rfl hφ)
      refine ⟨(ae_restrict_mem measurableSet_uIoc).mono fun t ht => hih t (hsub' ht), ?_⟩
      refine Integrable.mono' (integrable_const
        ((eLpNorm g 2 volume).toReal * (eLpNorm φ 2 volume).toReal))
        (hm.norm.integral_prod_right') ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      have ht0 : 0 < t := hsub' ht
      have hh := memLp_heat (F := ℝ) ht0 one_le_two le_rfl hφ
      simp only [Function.uncurry_apply_pair]
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have h1 : ∫ x, ‖g x * heat t φ x‖ = ⟪(hg.norm).toLp _, (hh.norm).toLp _⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hg.norm.coeFn_toLp, hh.norm.coeFn_toLp] with x hx hy
        change ‖g x * heat t φ x‖ = ((hh.norm).toLp _) x * ((hg.norm).toLp _) x
        rw [hx, hy, norm_mul, mul_comm]
      rw [h1]
      refine (real_inner_le_norm _ _).trans ?_
      rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm _ hg.aestronglyMeasurable,
        eLpNorm_norm _ hh.aestronglyMeasurable]
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hφ.eLpNorm_ne_top
        (eLpNorm_heat_le_self hφ.aestronglyMeasurable ht0 one_le_two)) ENNReal.toReal_nonneg
    rw [hr', inner_sub_right, hinn _ _ (heatL2_pos hψ hr), hinn _ _ (heatL2_pos hψ hτ),
      intervalIntegral_integral_swap hint]
    have hh : ∀ t, 0 < t → Integrable (fun x => g x * heat t ψ x) volume := fun t ht =>
      hg.integrable_mul (memLp_heat ht one_le_two le_rfl hψ)
    rw [← integral_sub (hh r hr) (hh τ hτ)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => heat t ψ x)
        (fun t ht => hder t (hsub ht) x), mul_sub]
    refine ContinuousOn.intervalIntegrable (ContinuousOn.mono ?_ hsub)
    exact hcφ.comp (by fun_prop : Continuous fun t : ℝ => (t, x)).continuousOn
      fun t ht => ⟨ht, mem_univ _⟩
  have h1 : HasDerivAt (fun r => ∫ t in τ..r, heatL2 hφ t) (heatL2 hφ τ) τ :=
    intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl
      (hcont.stronglyMeasurableAtFilter isOpen_Ioi τ hτ) (hcont.continuousAt (Ioi_mem_nhds hτ))
  refine (h1.add_const (heatL2 hψ τ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hτ] with r hr
  rw [← key r hr, sub_add_cancel]

/-- **Uniqueness for the heat equation in the dual of `L²`.** A bounded family `U s`, `s ∈ [0, S]`,
of functionals on `L²(ℝ²)`, weakly continuous in `s`, with `U 0 = 0` and
`U σ ψ = ∫₀^σ U r (Δψ) dr` for all test functions `ψ`, vanishes on every test function. -/
public theorem elecPot_weakHeat_unique {S C : ℝ} {U : ℝ → Lp ℝ 2 (volume : Measure Plane) →L[ℝ] ℝ}
    (hC : ∀ s ∈ Icc 0 S, ‖U s‖ ≤ C) (hcont : ∀ f, ContinuousOn (fun s => U s f) (Icc 0 S))
    (h0 : U 0 = 0)
    (heq : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ (hψ : MemLp ψ 2 volume)
      (hΔ : MemLp (planeLap ψ) 2 volume), ∀ σ ∈ Icc 0 S,
        U σ (hψ.toLp ψ) = ∫ r in (0 : ℝ)..σ, U r (hΔ.toLp _))
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hmem : MemLp ψ 2 volume)
    {σ : ℝ} (hσ : σ ∈ Icc 0 S) : U σ (hmem.toLp ψ) = 0 := by
  have hd : ∀ (g : Plane → ℝ), ContDiff ℝ ∞ g → ∀ j,
      ContDiff ℝ ∞ (fun x => fderiv ℝ g x (e j)) := fun g hg j =>
    (hg.fderiv_right (by simp)).clm_apply contDiff_const
  have hdc : ∀ (g : Plane → ℝ), HasCompactSupport g → ∀ j,
      HasCompactSupport (fun x => fderiv ℝ g x (e j)) := fun g hg j => hg.fderiv_apply ℝ (e j)
  have hmemc : ∀ (g : Plane → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g → MemLp g 2 volume :=
    fun g hg hgc => hg.continuous.memLp_of_hasCompactSupport hgc
  have hlaps : ContDiff ℝ ∞ (planeLap ψ) := ContDiff.sum fun l _ => hd _ (hd ψ hψ l) l
  have hlapc : HasCompactSupport (planeLap ψ) := by
    refine HasCompactSupport.intro (K := tsupport ψ) hc fun x hx => ?_
    refine Finset.sum_eq_zero fun l _ => ?_
    have h : x ∉ tsupport (fun y => fderiv ℝ ψ y (e l)) := fun h =>
      hx (tsupport_fderiv_apply_subset ℝ (e l) h)
    rw [fderiv_of_notMem_tsupport ℝ h]
    simp
  have hφ := hmemc _ hlaps hlapc
  -- derivatives pass to the data
  have htr : ∀ (g : Plane → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g → ∀ t, 0 < t → ∀ j,
      (fun x => fderiv ℝ (heat t g) x (e j)) = heat t (fun y => fderiv ℝ g y (e j)) := by
    intro g hg hgc t ht j
    obtain ⟨K, hK⟩ := hgc.exists_bound_of_continuous hg.continuous
    obtain ⟨K', hK'⟩ := (hgc.fderiv ℝ).exists_bound_of_continuous
      (hg.continuous_fderiv (by simp))
    funext x
    exact fderiv_heat_of_contDiff (contDiff_infty.1 hg 1) hK hK' ht x j
  have hlapheat : ∀ t, 0 < t → planeLap (heat t ψ) = heat t (planeLap ψ) := by
    intro t ht
    funext x
    have h1 : ∀ l : Fin 2, fderiv ℝ (fun y => fderiv ℝ (heat t ψ) y (e l)) x (e l) =
        heat t (fun y => fderiv ℝ (fun z => fderiv ℝ ψ z (e l)) y (e l)) x := by
      intro l
      rw [htr ψ hψ hc t ht l]
      exact congrFun (htr _ (hd ψ hψ l) (hdc ψ hc l) t ht l) x
    have hadm : ∀ l : Fin 2, HeatAdm (fun y => fderiv ℝ (fun z => fderiv ℝ ψ z (e l)) y (e l)) :=
      fun l => heatAdm_of_memLp one_le_two
        (hmemc _ (hd _ (hd ψ hψ l) l) (hdc _ (hdc ψ hc l) l))
    unfold planeLap
    rw [Fin.sum_univ_two, h1, h1, ← heat_add (hadm 0) (hadm 1) ht]
    congr 1
    funext y
    simp [Fin.sum_univ_two]
  have hder : ∀ t, 0 < t → ∀ x, HasDerivAt (fun r => heat r ψ x) (heat t (planeLap ψ) x) t := by
    intro t ht x
    have h := hasDerivAt_heat_time (heatAdm_of_memLp one_le_two hmem) ht x
    rw [← hlapheat t ht]
    exact h
  -- the equation at `e^{τΔ}ψ`
  have hstep : ∀ τ, 0 < τ → ∀ s ∈ Icc 0 S,
      U s (heatL2 hmem τ) = ∫ r in (0 : ℝ)..s, U r (heatL2 hφ τ) := by
    intro τ hτ s hs
    have hsm : ContDiff ℝ ∞ (heat τ ψ) := contDiff_heat (heatAdm_of_memLp one_le_two hmem) hτ
    have m0 : MemLp (heat τ ψ) 2 volume := memLp_heat hτ one_le_two le_rfl hmem
    have m1 : ∀ j, MemLp (fun x => fderiv ℝ (heat τ ψ) x (e j)) 2 volume := fun j => by
      rw [htr ψ hψ hc τ hτ j]
      exact memLp_heat hτ one_le_two le_rfl (hmemc _ (hd ψ hψ j) (hdc ψ hc j))
    have mΔ : MemLp (planeLap (heat τ ψ)) 2 volume := by
      rw [hlapheat τ hτ]
      exact memLp_heat hτ one_le_two le_rfl hφ
    have h := weakHeat_extend hC hcont heq hsm m0 m1 mΔ hs
    have e0 : m0.toLp _ = heatL2 hmem τ :=
      Lp.ext (m0.coeFn_toLp.trans (heatL2_pos hmem hτ).symm)
    have eΔ : mΔ.toLp _ = heatL2 hφ τ := by
      refine Lp.ext (mΔ.coeFn_toLp.trans ?_)
      rw [hlapheat τ hτ]
      exact (heatL2_pos hφ hτ).symm
    rwa [e0, eΔ] at h
  rcases hσ.1.eq_or_lt with h | hσ0
  · rw [← h, h0]
    simp
  set G : ℝ → ℝ := fun s => U s (heatL2 hmem (σ - s)) with hG
  have hsub : Icc 0 σ ⊆ Icc 0 S := Icc_subset_Icc_right hσ.2
  have hmaps : MapsTo (fun s => σ - s) (Icc 0 σ) (Ici 0) := fun s hs => sub_nonneg.2 hs.2
  have hGc : ContinuousOn G (Icc 0 σ) :=
    continuousOn_apply_path (fun s hs => hC s (hsub hs)) (fun f => (hcont f).mono hsub)
      ((continuousOn_heatL2 hmem).comp (by fun_prop) hmaps)
  have hGd : ∀ s ∈ Ioo 0 σ, HasDerivAt G 0 s := by
    intro s hs
    have hsS : s ∈ Ioo 0 S := ⟨hs.1, hs.2.trans_le hσ.2⟩
    have hτ : 0 < σ - s := sub_pos.2 hs.2
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC s (Ioo_subset_Icc_self hsS))
    have hK : HasDerivAt (fun r => heatL2 hmem (σ - r)) (-heatL2 hφ (σ - s)) s := by
      have h := (hasDerivAt_heatL2 hmem hφ hder hτ).scomp s ((hasDerivAt_id s).const_sub σ)
      simpa [Function.comp_def] using h
    have h2 : Tendsto (fun r => U s (slope (fun r => heatL2 hmem (σ - r)) s r)) (𝓝[≠] s)
        (𝓝 (U s (-heatL2 hφ (σ - s)))) :=
      ((U s).continuous.tendsto _).comp (hasDerivAt_iff_tendsto_slope.1 hK)
    have hint : ∀ f, ∀ a b, a ∈ Icc 0 S → b ∈ Icc 0 S →
        IntervalIntegrable (fun r => U r f) volume a b := fun f a b ha hb =>
      ((hcont f).mono (uIcc_subset_Icc ha hb)).intervalIntegrable
    have hat : ∀ f, ContinuousAt (fun r => U r f) s := fun f =>
      (hcont f).continuousAt (Icc_mem_nhds hsS.1 hsS.2)
    have hF : HasDerivAt (fun r => ∫ t in s..r, U t (heatL2 hφ (σ - s)))
        (U s (heatL2 hφ (σ - s))) s :=
      intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl
        (((hcont _).mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hsS)
        (hat _)
    have h1 : Tendsto (fun r => (r - s)⁻¹ * (U r (heatL2 hmem (σ - r)) -
        U s (heatL2 hmem (σ - r)))) (𝓝[≠] s) (𝓝 (U s (heatL2 hφ (σ - s)))) := by
      have hsl := hasDerivAt_iff_tendsto_slope.1 hF
      have hφc : Tendsto (fun r => heatL2 hφ (σ - r)) (𝓝 s) (𝓝 (heatL2 hφ (σ - s))) := by
        have h := (continuousOn_heatL2 hφ).continuousAt (Ici_mem_nhds hτ)
        exact h.tendsto.comp ((by fun_prop : Continuous fun r : ℝ => σ - r).tendsto s)
      have herr : Tendsto (fun r => (r - s)⁻¹ * (U r (heatL2 hmem (σ - r)) -
          U s (heatL2 hmem (σ - r))) - slope (fun r => ∫ t in s..r, U t (heatL2 hφ (σ - s))) s r)
          (𝓝[≠] s) (𝓝 0) := by
        have hb : Tendsto (fun r => C * ‖heatL2 hφ (σ - r) - heatL2 hφ (σ - s)‖) (𝓝[≠] s)
            (𝓝 0) := by
          simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 hφc).const_mul C).mono_left
            nhdsWithin_le_nhds
        refine squeeze_zero_norm' ?_ hb
        have hIoo : Ioo 0 σ ∈ 𝓝[≠] s := mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hs.1 hs.2)
        filter_upwards [hIoo, self_mem_nhdsWithin] with r hr (hrs : r ≠ s)
        have hrS : r ∈ Icc 0 S := ⟨hr.1.le, hr.2.le.trans hσ.2⟩
        have hsS' : s ∈ Icc 0 S := Ioo_subset_Icc_self hsS
        have hτr : 0 < σ - r := sub_pos.2 hr.2
        have e1 : U r (heatL2 hmem (σ - r)) - U s (heatL2 hmem (σ - r)) =
            ∫ t in s..r, U t (heatL2 hφ (σ - r)) := by
          rw [hstep _ hτr r hrS, hstep _ hτr s hsS',
            intervalIntegral.integral_interval_sub_left (hint _ _ _ ⟨le_rfl, hrS.1.trans hrS.2⟩
              hrS) (hint _ _ _ ⟨le_rfl, hrS.1.trans hrS.2⟩ hsS')]
        have e2 : (r - s)⁻¹ * (U r (heatL2 hmem (σ - r)) - U s (heatL2 hmem (σ - r))) -
            slope (fun r => ∫ t in s..r, U t (heatL2 hφ (σ - s))) s r = (r - s)⁻¹ *
            ∫ t in s..r, U t (heatL2 hφ (σ - r) - heatL2 hφ (σ - s)) := by
          rw [e1, slope_def_module, intervalIntegral.integral_same, sub_zero, smul_eq_mul,
            ← mul_sub, ← intervalIntegral.integral_sub (hint _ _ _ hsS' hrS)
              (hint _ _ _ hsS' hrS)]
          simp only [map_sub]
        rw [e2, norm_mul, norm_inv]
        have h3 : ‖∫ t in s..r, U t (heatL2 hφ (σ - r) - heatL2 hφ (σ - s))‖ ≤
            C * ‖heatL2 hφ (σ - r) - heatL2 hφ (σ - s)‖ * |r - s| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
          exact (U t).le_of_opNorm_le (hC t (uIcc_subset_Icc hsS' hrS (uIoc_subset_uIcc ht))) _
        have h4 : 0 < ‖r - s‖ := norm_pos_iff.2 (sub_ne_zero.2 hrs)
        rw [inv_mul_le_iff₀ h4, Real.norm_eq_abs (r - s), mul_comm]
        exact h3
      have h := herr.add hsl
      rw [zero_add] at h
      exact h.congr fun r => sub_add_cancel _ _
    have h := h1.add h2
    rw [map_neg, add_neg_cancel] at h
    rw [hasDerivAt_iff_tendsto_slope]
    refine h.congr fun r => ?_
    simp only [hG, slope_def_module, map_smul, map_sub, smul_eq_mul]
    ring
  have hconst : G σ = G 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hσ0.le hGc hGd
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at h
    exact sub_eq_zero.1 h.symm
  have hG0 : G 0 = 0 := by simp [hG, h0]
  have hGσ : G σ = U σ (hmem.toLp ψ) := by simp [hG, heatL2_zero]
  rw [← hGσ, hconst, hG0]

end

end Magnetic
