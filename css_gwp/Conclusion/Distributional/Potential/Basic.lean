module

public import css_gwp.Conclusion.Distributional.Defs
import css_gwp.Conclusion.Distributional.ElecField
import css_gwp.Conclusion.Distributional.HeatDivPot
import css_gwp.Conclusion.Distributional.HeatDivPot.Basic
import css_gwp.Conclusion.Distributional.HeatDivPot.Pairing
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Pairings of the electric potential and the electric field

Continuity of `(X, s) ↦ A_t(s) ∈ L²` and of `X ↦ ∫ F_{tj}φ` for the metric `dist_𝔈`, the
`s`-derivative of `∫ A_t(s) ψ`, and two integration by parts lemmas on the line.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

public section

namespace Magnetic

/-! ### Calculus on the line -/

/-- Integration by parts against a test function supported in an open interval. -/
theorem elecPot_line_ibp {α β : ℝ} {b V V' : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (hc : HasCompactSupport b) (hs : tsupport b ⊆ Ioo α β)
    (hV : ∀ s ∈ Ioo α β, HasDerivAt V (V' s) s) (hV' : ContinuousOn V' (Ioo α β)) :
    ∫ s, (deriv b s * V s + b s * V' s) = 0 := by
  have hb' : Continuous (deriv b) := hb.continuous_deriv (by simp)
  have hVc : ContinuousOn V (Ioo α β) := fun s hs => (hV s hs).continuousAt.continuousWithinAt
  have hsd : tsupport (deriv b) ⊆ tsupport b := tsupport_deriv_subset
  have c1 : Continuous fun s => b s * V s :=
    (hb.continuous.continuousOn.mul hVc).continuous_of_tsupport_subset isOpen_Ioo
      ((tsupport_mul_subset_left).trans hs)
  have c2 : Continuous fun s => deriv b s * V s :=
    (hb'.continuousOn.mul hVc).continuous_of_tsupport_subset isOpen_Ioo
      ((tsupport_mul_subset_left).trans (hsd.trans hs))
  have c3 : Continuous fun s => b s * V' s :=
    (hb.continuous.continuousOn.mul hV').continuous_of_tsupport_subset isOpen_Ioo
      ((tsupport_mul_subset_left).trans hs)
  refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun s => b s * V s) (fun s => ?_)
    ((c2.add c3).integrable_of_hasCompactSupport (hc.deriv.mul_right.add hc.mul_right))
    (c1.integrable_of_hasCompactSupport hc.mul_right)
  by_cases h : s ∈ tsupport b
  · exact ((hb.differentiable (by simp) s).hasDerivAt).mul (hV s (hs h))
  have h0 : b s = 0 := image_eq_zero_of_notMem_tsupport h
  have h1 : deriv b s = 0 := image_eq_zero_of_notMem_tsupport fun h' => h (hsd h')
  rw [h0, h1, zero_mul, zero_mul, add_zero]
  refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h] with y hy
  rw [hy, Pi.zero_apply, zero_mul]

/-- **du Bois-Reymond.** If `U' = V` in the sense of distributions on `(0, S)`, with `U` and `V`
continuous on `[0, S]` and `U 0 = 0`, then `U σ = ∫₀^σ V`. -/
theorem elecPot_line_duBois {S : ℝ} (hS : 0 < S) {U V : ℝ → ℝ} (hU : ContinuousOn U (Icc 0 S))
    (hV : ContinuousOn V (Icc 0 S)) (h0 : U 0 = 0)
    (h : ∀ b : ℝ → ℝ, ContDiff ℝ ∞ b → HasCompactSupport b → tsupport b ⊆ Ioo 0 S →
      ∫ s, (deriv b s * U s + b s * V s) = 0) :
    ∀ σ ∈ Icc 0 S, U σ = ∫ r in (0 : ℝ)..σ, V r := by
  set F : ℝ → ℝ := fun s => U s - ∫ r in (0 : ℝ)..s, V r with hF
  set P : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, V r with hP
  have hVi : IntegrableOn V (uIcc 0 S) := by
    rw [uIcc_of_le hS.le]
    exact hV.integrableOn_Icc
  have hPc : ContinuousOn P (Icc 0 S) := by
    rw [← uIcc_of_le hS.le]
    exact intervalIntegral.continuousOn_primitive_interval hVi
  have hFc : ContinuousOn F (Icc 0 S) := hU.sub hPc
  have hVo : ContinuousOn V (Ioo 0 S) := hV.mono Ioo_subset_Icc_self
  have hPd : ∀ s ∈ Ioo 0 S, HasDerivAt P (V s) s := fun s hs =>
    intervalIntegral.integral_hasDerivAt_right
      ((hV.mono (by
        rw [uIcc_of_le hs.1.le]
        exact Icc_subset_Icc_right hs.2.le)).intervalIntegrable)
      (hVo.stronglyMeasurableAtFilter isOpen_Ioo s hs) (hVo.continuousAt (isOpen_Ioo.mem_nhds hs))
  have hmul : ∀ (g W : ℝ → ℝ), Continuous g → tsupport g ⊆ Ioo 0 S →
      HasCompactSupport g → ContinuousOn W (Icc 0 S) → Integrable fun s => g s * W s := by
    intro g W hg hgs hgc hW
    exact ((hg.continuousOn.mul (hW.mono Ioo_subset_Icc_self)).continuous_of_tsupport_subset
      isOpen_Ioo (tsupport_mul_subset_left.trans hgs)).integrable_of_hasCompactSupport
      hgc.mul_right
  have hF0 : ∀ b : ℝ → ℝ, ContDiff ℝ ∞ b → HasCompactSupport b → tsupport b ⊆ Ioo 0 S →
      ∫ s, deriv b s * F s = 0 := by
    intro b hb hc hs
    have hb' : Continuous (deriv b) := hb.continuous_deriv (by simp)
    have i1 := hmul _ U hb' (tsupport_deriv_subset.trans hs) hc.deriv hU
    have i2 := hmul _ P hb' (tsupport_deriv_subset.trans hs) hc.deriv hPc
    have i3 := hmul _ V hb.continuous hs hc hV
    have a := h b hb hc hs
    have c := elecPot_line_ibp hb hc hs hPd hVo
    rw [integral_add i1 i3] at a
    rw [integral_add i2 i3] at c
    have e : (fun s => deriv b s * F s) = fun s => deriv b s * U s - deriv b s * P s := by
      funext s
      simp only [hF, hP, mul_sub]
    rw [e, integral_sub i1 i2]
    linarith
  -- `F` is constant
  let bump : ContDiffBump (S / 2) := ⟨S / 8, S / 4, by positivity, by linarith⟩
  set θ : ℝ → ℝ := bump.normed volume with hθ
  have hθs : ContDiff ℝ ∞ θ := bump.contDiff_normed
  have hθc : HasCompactSupport θ := bump.hasCompactSupport_normed
  have hθt : tsupport θ ⊆ Ioo 0 S := by
    rw [hθ, bump.tsupport_normed_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    change -(S / 4) ≤ x - S / 2 ∧ x - S / 2 ≤ S / 4 at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hθ1 : ∫ s, θ s = 1 := bump.integral_normed
  set κ : ℝ := ∫ s, θ s * F s with hκ
  have hzero : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo 0 S →
      ∫ s, g s • (F s - κ) = 0 := by
    intro g hg hgc hgs
    set I : ℝ := ∫ s, g s with hI
    set k : ℝ → ℝ := fun s => g s - I * θ s with hk
    have hks : ContDiff ℝ ∞ k := hg.sub (contDiff_const.mul hθs)
    have hkc : HasCompactSupport k := hgc.sub (hθc.mul_left)
    have hkt : tsupport k ⊆ Ioo 0 S := by
      refine (closure_minimal ?_ ((isClosed_tsupport g).union (isClosed_tsupport θ))).trans
        (union_subset hgs hθt)
      intro x hx
      by_contra hx'
      rw [mem_union, not_or] at hx'
      apply hx
      simp [hk, image_eq_zero_of_notMem_tsupport hx'.1, image_eq_zero_of_notMem_tsupport hx'.2]
    have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgc
    have hθi : Integrable θ := hθs.continuous.integrable_of_hasCompactSupport hθc
    have hk0 : ∫ s, k s = 0 := by
      rw [hk, integral_sub hgi (hθi.const_mul I), integral_const_mul, hθ1, mul_one, hI, sub_self]
    -- a primitive of `k` which is a test function
    obtain ⟨c, d, hc0, hcd, hdS, hsub⟩ :
        ∃ c d : ℝ, 0 < c ∧ c < d ∧ d < S ∧ tsupport k ⊆ Ioo c d := by
      rcases (tsupport k).eq_empty_or_nonempty with he | hne
      · exact ⟨S / 3, S / 2, by positivity, by linarith, by linarith, by simp [he]⟩
      obtain ⟨m, hm, hmin⟩ := hkc.exists_isLeast hne
      obtain ⟨M, hM, hmax⟩ := hkc.exists_isGreatest hne
      have h1 := hkt hm
      have h2 := hkt hM
      refine ⟨m / 2, (M + S) / 2, by linarith [h1.1], ?_, by linarith [h2.2], fun x hx => ?_⟩
      · linarith [hmin hM, h1.1, h2.2]
      · exact ⟨by linarith [hmin hx, h1.1], by linarith [hmax hx, h2.2]⟩
    have hout : ∀ x, x ∉ Ioc c d → k x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h' => hx (Ioo_subset_Ioc_self (hsub h'))
    set b : ℝ → ℝ := fun s => ∫ r in c..s, k r with hb
    have hbd : ∀ s, HasDerivAt b (k s) s := fun s =>
      hks.continuous.integral_hasStrictDerivAt c s |>.hasDerivAt
    have hbdd : deriv b = k := funext fun s => (hbd s).deriv
    have hbs : ContDiff ℝ ∞ b := by
      refine contDiff_infty_iff_deriv.2 ⟨fun s => (hbd s).differentiableAt, ?_⟩
      rwa [hbdd]
    have hleft : ∀ s ≤ c, b s = 0 := fun s hs => by
      refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun x hx => ?_)
      rw [uIoc_of_ge hs] at hx
      exact hout x fun h' => absurd h'.1 (not_lt.2 hx.2)
    have hright : ∀ s, d ≤ s → b s = 0 := fun s hs => by
      have h1 : ∫ r in c..s, k r = ∫ r, k r := by
        refine intervalIntegral.integral_eq_integral_of_support_subset fun x hx => ?_
        by_contra h'
        exact hx (hout x fun h'' => h' ⟨h''.1, h''.2.trans hs⟩)
      simp only [hb, h1, hk0]
    have hbt : tsupport b ⊆ Icc c d := by
      refine closure_minimal (fun x hx => ?_) isClosed_Icc
      by_contra h'
      rcases not_and_or.1 h' with h' | h'
      · exact hx (hleft x (not_le.1 h').le)
      · exact hx (hright x (not_le.1 h').le)
    have hbc : HasCompactSupport b :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport b) hbt
    have h1 := hF0 b hbs hbc (hbt.trans fun x hx => ⟨hc0.trans_le hx.1, hx.2.trans_lt hdS⟩)
    rw [hbdd] at h1
    have i1 := hmul _ F hg.continuous hgs hgc hFc
    have i2 := hmul _ F hθs.continuous hθt hθc hFc
    have e : (fun s => k s * F s) = fun s => g s * F s - I * (θ s * F s) := by
      funext s
      simp only [hk]
      ring
    rw [e, integral_sub i1 (i2.const_mul I), integral_const_mul, ← hκ] at h1
    have e2 : (fun s => g s • (F s - κ)) = fun s => g s * F s - g s * κ := by
      funext s
      rw [smul_eq_mul, mul_sub]
    rw [e2, integral_sub i1 (hgi.mul_const κ), integral_mul_const, ← hI]
    linarith
  have hae : ∀ᵐ s, s ∈ Ioo 0 S → F s - κ = 0 :=
    isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((hFc.sub continuousOn_const).mono Ioo_subset_Icc_self).locallyIntegrableOn
        measurableSet_Ioo) hzero
  have hIoo : EqOn F (fun _ => κ) (Ioo 0 S) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo
      (hFc.mono Ioo_subset_Icc_self) continuousOn_const
    refine (ae_restrict_iff' measurableSet_Ioo).2 (hae.mono fun x hx hxm => ?_)
    exact sub_eq_zero.1 (hx hxm)
  have hIcc : EqOn F (fun _ => κ) (Icc 0 S) :=
    hIoo.of_subset_closure hFc continuousOn_const Ioo_subset_Icc_self
      (closure_Ioo hS.ne).symm.subset
  have hκ0 : κ = 0 := by
    have h1 := hIcc (left_mem_Icc.2 hS.le)
    simp only [hF, h0, intervalIntegral.integral_same, sub_self] at h1
    exact h1.symm
  intro σ hσ
  have h1 := hIcc hσ
  rw [hκ0] at h1
  exact sub_eq_zero.1 h1

/-! ### The electric field -/

theorem elecPot_integrable_elecField_mul (X : FEConfig) (j : Fin 2) {φ : Plane → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable fun x => X.elecField j x * φ x := by
  obtain ⟨g, hg, hh⟩ := exists_split_of_normSum_lt_top (X.normSum_elecField_lt_top j)
  have h1 : Integrable fun x => g x * φ x :=
    (hg.locallyIntegrable one_le_two).integrable_smul_right_of_hasCompactSupport hφ hc
  have h2 : Integrable fun x => (X.elecField j x - g x) * φ x :=
    (hh.locallyIntegrable one_le_six_div_five).integrable_smul_right_of_hasCompactSupport hφ hc
  refine (h1.add h2).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply]
  ring

/-! ### The electric potential -/

theorem elecPot_memLp {S s : ℝ} (hS : 0 < S) (X : FEConfig) (hs : s ∈ Icc 0 S) :
    MemLp (X.elecPot S s) 2 volume := by
  obtain ⟨C, hC⟩ := heatDivPot_sub_le hS
  exact (hC _ _ X.normSum_elecField_lt_top X.normSum_elecField_lt_top s hs).1

/-- `(X, s) ↦ A_t(s) ∈ L²` is continuous. -/
theorem elecPot_tendsto_eLpNorm {S s : ℝ} (hS : 0 < S) {ι : Type*} {l : Filter ι}
    {X : ι → FEConfig} {Y : FEConfig} (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0))
    {σ : ι → ℝ} (hσ : Tendsto σ l (𝓝[Icc 0 S] s)) (hs : s ∈ Icc 0 S) :
    Tendsto (fun i => eLpNorm (fun x => (X i).elecPot S (σ i) x - Y.elecPot S s x) 2 volume)
      l (𝓝 0) := by
  obtain ⟨C, hC⟩ := heatDivPot_sub_le hS
  have h1 : Tendsto (fun i => (C : ℝ≥0∞) * ∑ j : Fin 2,
      normSum 2 (6 / 5) (fun x => (X i).elecField j x - Y.elecField j x)) l (𝓝 0) := by
    have h0 := tendsto_finsetSum (Finset.univ : Finset (Fin 2))
      fun j _ => tendsto_distE_elecField h j
    simp only [Finset.sum_const_zero] at h0
    have := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) h0 (Or.inr ENNReal.coe_ne_top)
    rwa [mul_zero] at this
  have h2 := (tendsto_heatDivPot hS Y.normSum_elecField_lt_top hs).comp hσ
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hσ.eventually self_mem_nhdsWithin] with i hi
  have hm := fun (Z : FEConfig) (r : ℝ) (hr : r ∈ Icc 0 S) => elecPot_memLp hS Z hr
  have e : (fun x => (X i).elecPot S (σ i) x - Y.elecPot S s x) =
      (fun x => (X i).elecPot S (σ i) x - Y.elecPot S (σ i) x) +
        fun x => Y.elecPot S (σ i) x - Y.elecPot S s x := by
    funext x
    simp
  rw [e]
  exact (eLpNorm_add_le one_le_two).trans (add_le_add
    (hC _ _ (X i).normSum_elecField_lt_top Y.normSum_elecField_lt_top _ hi).2 le_rfl)

/-- `(X, s) ↦ ∫ A_t(s) ψ` is continuous, for `ψ ∈ L²`. -/
theorem elecPot_tendsto_pairing {S s : ℝ} (hS : 0 < S) {ι : Type*} {l : Filter ι}
    {X : ι → FEConfig} {Y : FEConfig} (h : Tendsto (fun i => distE (X i) Y) l (𝓝 0))
    {σ : ι → ℝ} (hσ : Tendsto σ l (𝓝[Icc 0 S] s)) (hs : s ∈ Icc 0 S) {ψ : Plane → ℝ}
    (hψ : MemLp ψ 2 volume) :
    Tendsto (fun i => ∫ x, (X i).elecPot S (σ i) x * ψ x) l
      (𝓝 (∫ x, Y.elecPot S s x * ψ x)) := by
  have hinner : ∀ (u : Plane → ℝ) (hu : MemLp u 2 volume),
      inner ℝ (hψ.toLp ψ) (hu.toLp u) = ∫ x, u x * ψ x := by
    intro u hu
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hψ.coeFn_toLp] with x h1 h2
    rw [h1, h2]
    rfl
  have hm := elecPot_memLp hS Y hs
  -- off `[0, S]` the path is replaced by the limit
  classical
  set F : ι → Lp ℝ 2 (volume : Measure Plane) := fun i =>
    if hi : σ i ∈ Icc 0 S then (elecPot_memLp hS (X i) hi).toLp _ else hm.toLp _ with hF
  have hev : ∀ᶠ i in l, σ i ∈ Icc 0 S := hσ.eventually self_mem_nhdsWithin
  have hFt : Tendsto F l (𝓝 (hm.toLp _)) := by
    rw [tendsto_iff_edist_tendsto_0]
    refine (elecPot_tendsto_eLpNorm hS h hσ hs).congr' ?_
    filter_upwards [hev] with i hi
    simp only [hF, dite_eq_left hi]
    rw [Lp.edist_toLp_toLp]
    rfl
  have h1 := (tendsto_const_nhds (x := hψ.toLp ψ)).inner (𝕜 := ℝ) hFt
  rw [hinner _ hm] at h1
  refine h1.congr' ?_
  filter_upwards [hev] with i hi
  simp only [hF, dite_eq_left hi]
  exact hinner _ _

/-- `(t, s) ↦ ∫ A_t(t, s) ψ` is continuous on `I × [0, S]` if `X` is continuous on `I` for
`dist_𝔈`. -/
theorem elecPot_continuousOn_pairing {S : ℝ} (hS : 0 < S) {I : Set ℝ} {X : ℝ → FEConfig}
    (hX : ∀ t ∈ I, Tendsto (fun r => distE (X r) (X t)) (𝓝[I] t) (𝓝 0)) {ψ : Plane → ℝ}
    (hψ : MemLp ψ 2 volume) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ x, (X p.1).elecPot S p.2 x * ψ x) (I ×ˢ Icc 0 S) := by
  intro p hp
  have h1 : Tendsto Prod.fst (𝓝[I ×ˢ Icc 0 S] p) (𝓝[I] p.1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_fst.continuousWithinAt) (eventually_mem_nhdsWithin.mono fun q hq => hq.1)
  have h2 : Tendsto Prod.snd (𝓝[I ×ˢ Icc 0 S] p) (𝓝[Icc 0 S] p.2) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_snd.continuousWithinAt) (eventually_mem_nhdsWithin.mono fun q hq => hq.2)
  exact elecPot_tendsto_pairing (X := fun q : ℝ × ℝ => X q.1) (σ := Prod.snd) hS
    ((hX p.1 hp.1).comp h1) h2 hp.2 hψ

/-- `∑_j ∫ e^{SΔ}F_{tj} ∂_jψ`. -/
@[expose] noncomputable def elecPotDrift (S : ℝ) (X : FEConfig) (ψ : Plane → ℝ) : ℝ :=
  ∑ j, ∫ x, heat S (X.elecField j) x * fderiv ℝ ψ x (e j)

private theorem elecPot_integrable_heat_mul {s : ℝ} (hs : 0 < s) (X : FEConfig) (j : Fin 2)
    {φ : Plane → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable fun x => heat s (X.elecField j) x * φ x :=
  ((Heat.continuous_heat (heatAdm_of_normSum_lt_top (X.normSum_elecField_lt_top j)) hs).mul
    hφ).integrable_of_hasCompactSupport hc.mul_left

/-- `∂_s ∫ A_t(s) ψ = ∫ A_t(s) Δψ + ∑_j ∫ e^{SΔ}F_{tj} ∂_jψ`. -/
theorem elecPot_hasDerivAt {S s : ℝ} (hs : s ∈ Ioo 0 S) (X : FEConfig) {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    HasDerivAt (fun r => ∫ x, X.elecPot S r x * ψ x)
      ((∫ x, X.elecPot S s x * planeLap ψ x) + elecPotDrift S X ψ) s := by
  have h1 := hasDerivAt_heatDivPot X.normSum_elecField_lt_top hψ hc hs
  have h2 := heatDivPot_planeLap X.normSum_elecField_lt_top hψ hc hs
  have hd : ∀ j, Continuous fun x => fderiv ℝ ψ x (e j) := fun j =>
    (contDiff_dirDeriv hψ (e j)).continuous
  have hdc : ∀ j, HasCompactSupport fun x => fderiv ℝ ψ x (e j) := fun j =>
    hc.fderiv_apply ℝ (e j)
  refine h1.congr_deriv ?_
  unfold FEConfig.elecPot elecPotDrift
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have i1 := elecPot_integrable_heat_mul hs.1 X j (hd j) (hdc j)
  have i2 := elecPot_integrable_heat_mul (hs.1.trans hs.2) X j (hd j) (hdc j)
  simp only [sub_mul]
  rw [integral_sub i1 i2]
  ring

/-- `∫ A_t(0) Δψ = ∑_j ∫ F_{tj} ∂_jψ - ∑_j ∫ e^{SΔ}F_{tj} ∂_jψ`. -/
theorem elecPot_zero_planeLap {S : ℝ} (hS : 0 < S) (X : FEConfig) {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∫ x, X.elecPot S 0 x * planeLap ψ x =
      (∑ j, ∫ x, X.elecField j x * fderiv ℝ ψ x (e j)) - elecPotDrift S X ψ := by
  have h := heatDivPot_zero_planeLap hS X.normSum_elecField_lt_top hψ hc
  unfold FEConfig.elecPot elecPotDrift
  rw [h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd : Continuous fun x => fderiv ℝ ψ x (e j) := (contDiff_dirDeriv hψ (e j)).continuous
  simp only [sub_mul]
  rw [integral_sub (elecPot_integrable_elecField_mul X j hd (hc.fderiv_apply ℝ (e j)))
    (elecPot_integrable_heat_mul hS X j hd (hc.fderiv_apply ℝ (e j)))]

end Magnetic
