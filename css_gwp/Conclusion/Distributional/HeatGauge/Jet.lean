module

public import css_gwp.Magnetic.Heat.Smoothing
public import css_gwp.Magnetic.Analysis.WeakDeriv
public import css_gwp.Magnetic.Defs
import css_gwp.Magnetic.Heat.Initial
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The heat propagator and its derivatives as operators on `L²(ℝ²)`
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic.HeatGaugeAux

open Magnetic.Heat

/-- `L²(ℝ²)`, real valued. -/
noncomputable abbrev L2 := Lp ℝ 2 (volume : Measure Plane)

private lemma iterD_eq_heatOp (J : List (Fin 2)) {u : Plane → ℝ} (hu : MemLp u 2 volume)
    {τ : ℝ} (hτ : 0 < τ) : iterD e J (heat τ u) = heatOp (kernWord J) u τ :=
  iterD_heat_eq (heatAdm_of_memLp one_le_two hu) hτ J

lemma iterD_heat_congr (J : List (Fin 2)) {u v : Plane → ℝ} (hu : MemLp u 2 volume)
    (h : u =ᵐ[volume] v) {τ : ℝ} (hτ : 0 < τ) : iterD e J (heat τ u) = iterD e J (heat τ v) := by
  rw [iterD_eq_heatOp J hu hτ, iterD_eq_heatOp J (hu.ae_eq h) hτ]
  funext x
  refine integral_congr_ae (h.mono fun y hy => ?_)
  simp only [hy]

private lemma iterD_heat_add' (J : List (Fin 2)) {u v : Plane → ℝ} (hu : MemLp u 2 volume)
    (hv : MemLp v 2 volume) {τ : ℝ} (hτ : 0 < τ) (x : Plane) :
    iterD e J (heat τ (u + v)) x = iterD e J (heat τ u) x + iterD e J (heat τ v) x := by
  rw [iterD_eq_heatOp J (hu.add hv) hτ, iterD_eq_heatOp J hu hτ, iterD_eq_heatOp J hv hτ]
  unfold heatOp
  simp only [Pi.add_apply, smul_add]
  exact integral_add (integrable_kern_smul (heatAdm_of_memLp one_le_two hu) _ hτ x)
    (integrable_kern_smul (heatAdm_of_memLp one_le_two hv) _ hτ x)

private lemma iterD_heat_smul' (J : List (Fin 2)) {u : Plane → ℝ} (hu : MemLp u 2 volume)
    (c : ℝ) {τ : ℝ} (hτ : 0 < τ) (x : Plane) :
    iterD e J (heat τ (c • u)) x = c • iterD e J (heat τ u) x := by
  rw [iterD_eq_heatOp J (hu.const_smul c) hτ, iterD_eq_heatOp J hu hτ]
  unfold heatOp
  rw [← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma memW (J : List (Fin 2)) (v : L2) {τ : ℝ} (hτ : 0 < τ) :
    MemLp (iterD e J (heat τ v)) 2 volume :=
  memLp_iterD_heat J one_le_two le_rfl (Lp.memLp v) hτ

private noncomputable def opLin (J : List (Fin 2)) {τ : ℝ} (hτ : 0 < τ) : L2 →ₗ[ℝ] L2 where
  toFun v := (memW J v hτ).toLp _
  map_add' v w := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
    rw [iterD_heat_congr J (Lp.memLp _) (Lp.coeFn_add v w) hτ,
      iterD_heat_add' J (Lp.memLp v) (Lp.memLp w) hτ]
    rfl
  map_smul' c v := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
    rw [iterD_heat_congr J (Lp.memLp _) (Lp.coeFn_smul c v) hτ,
      iterD_heat_smul' J (Lp.memLp v) c hτ]
    rfl

private lemma opLin_bound (n : ℕ) : ∃ C : ℝ≥0, ∀ (J : List (Fin 2)), J.length = n →
    ∀ (τ : ℝ) (hτ : 0 < τ) (v : L2), ‖opLin J hτ v‖ ≤ C * τ ^ (-(n / 2 : ℝ)) * ‖v‖ := by
  obtain ⟨C, hC⟩ := eLpNorm_iterD_heat_le (F := ℝ) n
  refine ⟨C, fun J hJ τ hτ v => ?_⟩
  have h := hC J hJ 2 2 v τ one_le_two le_rfl (Lp.memLp v) hτ
  rw [sub_self, neg_zero, zero_sub] at h
  have h2 := ENNReal.toReal_mono (by
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
      (Lp.eLpNorm_ne_top v)) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hτ.le _)] at h2
  refine le_trans (le_of_eq ?_) h2
  exact Lp.norm_toLp _ (memW J v hτ)

/-- `v ↦ ∂_J e^{τΔ} v` on `L²`, for `τ > 0` (and `0` for `τ ≤ 0`). -/
noncomputable def op (J : List (Fin 2)) (τ : ℝ) : L2 →L[ℝ] L2 :=
  if hτ : 0 < τ then
    (opLin J hτ).mkContinuousOfExistsBound
      (by
        obtain ⟨C, hC⟩ := opLin_bound J.length
        exact ⟨_, fun v => hC J rfl τ hτ v⟩)
  else 0

lemma op_ae (J : List (Fin 2)) {τ : ℝ} (hτ : 0 < τ) (v : L2) :
    op J τ v =ᵐ[volume] iterD e J (heat τ v) := by
  rw [op, dite_eq_left hτ]
  exact MemLp.coeFn_toLp (memW J v hτ)

lemma op_norm_le (n : ℕ) : ∃ C : ℝ≥0, ∀ (J : List (Fin 2)), J.length = n →
    ∀ τ : ℝ, 0 < τ → ∀ v : L2, ‖op J τ v‖ ≤ C * τ ^ (-(n / 2 : ℝ)) * ‖v‖ := by
  obtain ⟨C, hC⟩ := opLin_bound n
  refine ⟨C, fun J hJ τ hτ v => ?_⟩
  rw [op, dite_eq_left hτ]
  exact hC J hJ τ hτ v

lemma op_nil_norm_le (τ : ℝ) (v : L2) : ‖op [] τ v‖ ≤ ‖v‖ := by
  by_cases hτ : 0 < τ
  · rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top v) ?_
    rw [eLpNorm_congr_ae (op_ae [] hτ v)]
    exact eLpNorm_heat_le_self (Lp.aestronglyMeasurable v) hτ one_le_two
  · simp [op, dite_eq_right hτ]

/-- `∂_J e^{(a+b)Δ} = ∂_J e^{aΔ} e^{bΔ}`. -/
lemma op_add (J : List (Fin 2)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (v : L2) :
    op J (a + b) v = op J a (op [] b v) := by
  refine Lp.ext ?_
  have h1 : heat a (op [] b v) = heat (a + b) v := by
    have h := iterD_heat_congr [] (Lp.memLp _) (op_ae [] hb v) ha
    change heat a (op [] b v) = heat a (heat b v) at h
    rw [h, heat_heat (heatAdm_of_memLp one_le_two (Lp.memLp v)) ha hb]
  filter_upwards [op_ae J (add_pos ha hb) v, op_ae J ha (op [] b v)] with x h2 h3
  rw [h2, h3, h1]

attribute [local irreducible] op

/-- The heat semigroup on `L²`, with the value `v` for `τ ≤ 0`. -/
noncomputable def P (τ : ℝ) (v : L2) : L2 := if 0 < τ then op [] τ v else v

lemma P_of_pos {τ : ℝ} (hτ : 0 < τ) (v : L2) : P τ v = op [] τ v := ite_eq_left hτ

lemma P_zero (v : L2) : P 0 v = v := ite_eq_right (lt_irrefl _)

lemma tendsto_P_zero (v : L2) : Tendsto (fun τ => P τ v) (𝓝 0) (𝓝 v) := by
  have h1 : Tendsto (fun τ => op [] τ v) (𝓝[>] 0) (𝓝 v) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hm : MemLp (fun x => (v x : ℂ)) 2 volume :=
      Complex.ofRealCLM.comp_memLp' (Lp.memLp v)
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_eLpNorm_heat_sub hm)
    rw [ENNReal.toReal_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτ' : (0 : ℝ) < τ := hτ
    rw [Function.comp_apply, Lp.norm_def]
    congr 1
    have hc : heat τ (fun x => (v x : ℂ)) = fun x => ((heat τ v x : ℝ) : ℂ) := by
      funext x
      exact heat_clm (heatAdm_of_memLp one_le_two (Lp.memLp v)) Complex.ofRealCLM hτ' x
    have hae : (fun x => (((op [] τ v - v : L2) x : ℝ) : ℂ)) =ᵐ[volume]
        (heat τ (fun x => (v x : ℂ)) - fun x => (v x : ℂ)) := by
      filter_upwards [Lp.coeFn_sub (op [] τ v) v, op_ae [] hτ' v] with x h2 h3
      rw [h2, Pi.sub_apply, h3, Pi.sub_apply, hc]
      simp [iterD]
    rw [← eLpNorm_congr_ae hae]
    exact eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable _)) (Lp.aestronglyMeasurable _)
      (Eventually.of_forall fun x => Complex.norm_real _)
  rw [tendsto_def]
  intro s hs
  have h2 := h1 hs
  rw [mem_map, mem_nhdsWithin_iff_eventually] at h2
  filter_upwards [h2] with τ hτ
  by_cases hτ0 : 0 < τ
  · rw [mem_preimage, P_of_pos hτ0]
    exact hτ hτ0
  · rw [mem_preimage, P, ite_eq_right hτ0]
    exact mem_of_mem_nhds hs

private lemma P_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (v : L2) :
    ‖P a v - P b v‖ ≤ ‖P |a - b| v - v‖ := by
  wlog hab : b ≤ a generalizing a b
  · rw [norm_sub_rev, abs_sub_comm]
    exact this hb ha (le_of_not_ge hab)
  rcases hab.eq_or_lt with rfl | hab
  · simp
  rw [abs_of_pos (sub_pos.2 hab)]
  rcases hb.eq_or_lt with rfl | hb
  · rw [P_zero, sub_zero]
  have h : P a v = op [] b (P (a - b) v) := by
    rw [P_of_pos (hb.trans hab), P_of_pos (sub_pos.2 hab), ← op_add [] hb (sub_pos.2 hab),
      add_sub_cancel]
  rw [h, P_of_pos hb, ← map_sub]
  exact op_nil_norm_le _ _

lemma continuous_P : Continuous fun p : ℝ × L2 => P p.1 p.2 := by
  have hmax : ∀ (τ : ℝ) (v : L2), P τ v = P (max τ 0) v := by
    intro τ v
    rcases le_total 0 τ with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, P_zero, P, ite_eq_right (not_lt.2 h)]
  rw [continuous_iff_continuousAt]
  rintro ⟨τ0, v0⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hbd : ∀ p : ℝ × L2, ‖P p.1 p.2 - P τ0 v0‖ ≤
      ‖p.2 - v0‖ + ‖P |max p.1 0 - max τ0 0| v0 - v0‖ := by
    rintro ⟨τ, v⟩
    have h1 : ‖P τ v - P τ v0‖ ≤ ‖v - v0‖ := by
      by_cases hτ : 0 < τ
      · rw [P_of_pos hτ, P_of_pos hτ, ← map_sub]
        exact op_nil_norm_le _ _
      · rw [P, P, ite_eq_right hτ, ite_eq_right hτ]
    have h2 : ‖P τ v0 - P τ0 v0‖ ≤ ‖P |max τ 0 - max τ0 0| v0 - v0‖ := by
      rw [hmax τ, hmax τ0]
      exact P_sub_le (le_max_right _ _) (le_max_right _ _) v0
    exact (norm_sub_le_norm_sub_add_norm_sub _ (P τ v0) _).trans (add_le_add h1 h2)
  refine squeeze_zero (fun _ => norm_nonneg _) hbd ?_
  have h1 : Tendsto (fun p : ℝ × L2 => ‖p.2 - v0‖) (𝓝 (τ0, v0)) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 (continuous_snd.tendsto (τ0, v0))
  have h2 : Tendsto (fun p : ℝ × L2 => |max p.1 0 - max τ0 0|) (𝓝 (τ0, v0)) (𝓝 0) := by
    have hc : Continuous fun p : ℝ × L2 => |max p.1 0 - max τ0 0| := by fun_prop
    simpa using hc.tendsto (τ0, v0)
  have h3 := tendsto_iff_norm_sub_tendsto_zero.1 ((tendsto_P_zero v0).comp h2)
  simpa using h1.add h3

/-- `(τ, v) ↦ ∂_J e^{τΔ} v` is continuous on `τ > 0`. -/
lemma continuousOn_op (J : List (Fin 2)) :
    ContinuousOn (fun p : ℝ × L2 => op J p.1 p.2) (Ioi 0 ×ˢ univ) := by
  rintro ⟨τ0, v0⟩ ⟨hτ0, -⟩
  have hτ0' : (0 : ℝ) < τ0 := hτ0
  have ha : 0 < τ0 / 2 := by positivity
  have h : Continuous fun p : ℝ × L2 => op J (τ0 / 2) (P (p.1 - τ0 / 2) p.2) :=
    (op J (τ0 / 2)).continuous.comp (continuous_P.comp
      ((continuous_fst.sub continuous_const).prodMk continuous_snd))
  refine h.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
  · have : ∀ᶠ p : ℝ × L2 in 𝓝 (τ0, v0), τ0 / 2 < p.1 :=
      continuous_fst.tendsto (τ0, v0) (Ioi_mem_nhds (by change τ0 / 2 < τ0; linarith))
    refine mem_nhdsWithin_of_mem_nhds (this.mono fun p hp => ?_)
    change op J p.1 p.2 = op J (τ0 / 2) (P (p.1 - τ0 / 2) p.2)
    rw [P_of_pos (sub_pos.2 hp), ← op_add J ha (sub_pos.2 hp), add_sub_cancel]
  · change op J τ0 v0 = op J (τ0 / 2) (P (τ0 - τ0 / 2) v0)
    have h2 : 0 < τ0 - τ0 / 2 := by linarith
    rw [P_of_pos h2, ← op_add J ha h2, add_sub_cancel]

/-! ### The equation `∂_τ e^{τΔ} v = Δ e^{τΔ} v` in `L²` -/

/-- `Δ e^{τΔ}`. -/
noncomputable def lapOp (τ : ℝ) : L2 →L[ℝ] L2 := op [0, 0] τ + op [1, 1] τ

lemma lapOp_apply (τ : ℝ) (v : L2) : lapOp τ v = op [0, 0] τ v + op [1, 1] τ v := (rfl)

lemma continuousOn_lapOp : ContinuousOn (fun p : ℝ × L2 => lapOp p.1 p.2) (Ioi 0 ×ˢ univ) :=
  (continuousOn_op [0, 0]).add (continuousOn_op [1, 1])

lemma integral_lapOp {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (v : L2) :
    ∫ τ in a..b, lapOp τ v = op [] b v - op [] a v := by
  have hsub : uIcc a b ⊆ Ioi 0 := by
    rw [uIcc_of_le hab]
    exact fun τ hτ => ha.trans_le hτ.1
  have hGc : ContinuousOn (fun τ => lapOp τ v) (uIcc a b) :=
    ContinuousOn.comp (g := fun p : ℝ × L2 => lapOp p.1 p.2) (f := fun τ => (τ, v))
      continuousOn_lapOp
      (continuous_id.prodMk continuous_const).continuousOn fun τ hτ => ⟨hsub hτ, mem_univ _⟩
  have hGi : IntervalIntegrable (fun τ => lapOp τ v) volume a b := hGc.intervalIntegrable
  have hadm : HeatAdm (v : Plane → ℝ) := heatAdm_of_memLp one_le_two (Lp.memLp v)
  obtain ⟨g, hg⟩ : ∃ g : ℝ → Plane → ℝ, g = fun τ x =>
    iterD e [0, 0] (heat τ v) x + iterD e [1, 1] (heat τ v) x := ⟨_, rfl⟩
  have hgc : ContinuousOn (fun q : ℝ × Plane => g q.1 q.2) (Ioi 0 ×ˢ univ) := by
    subst hg
    exact (contDiffOn_iterD_heat hadm [0, 0]).continuousOn.add
      (contDiffOn_iterD_heat hadm [1, 1]).continuousOn
  have hGae : ∀ τ, 0 < τ → (lapOp τ v : Plane → ℝ) =ᵐ[volume] g τ := by
    intro τ hτ
    filter_upwards [Lp.coeFn_add (op [0, 0] τ v) (op [1, 1] τ v), op_ae [0, 0] hτ v,
      op_ae [1, 1] hτ v] with x h1 h2 h3
    change ((op [0, 0] τ v + op [1, 1] τ v : L2) : Plane → ℝ) x = _
    rw [h1, Pi.add_apply, h2, h3, hg]
  have hderiv : ∀ x, ∀ τ ∈ uIcc a b, HasDerivAt (fun s => heat s v x) (g τ x) τ := by
    intro x τ hτ
    have h := hasDerivAt_heat_time hadm (hsub hτ) x
    rw [Fin.sum_univ_two] at h
    rw [hg]
    exact h
  have hFTC : ∀ x, ∫ τ in a..b, g τ x = heat b v x - heat a v x := by
    intro x
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (hderiv x) ?_
    refine ContinuousOn.intervalIntegrable ?_
    exact ContinuousOn.comp (g := fun q : ℝ × Plane => g q.1 q.2) (f := fun τ => (τ, x)) hgc
      (continuous_id.prodMk continuous_const).continuousOn fun τ hτ => ⟨hsub hτ, mem_univ _⟩
  have hRae : ((op [] b v - op [] a v : L2) : Plane → ℝ) =ᵐ[volume]
      fun x => ∫ τ in a..b, g τ x := by
    filter_upwards [Lp.coeFn_sub (op [] b v) (op [] a v), op_ae [] (ha.trans_le hab) v,
      op_ae [] ha v] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, hFTC]
    rfl
  refine Lp.ext (ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable one_le_two) ((Lp.memLp _).locallyIntegrable one_le_two) ?_)
  intro φ hφ hc
  have hφm : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
  have hpair : ∀ w : L2, inner ℝ (hφm.toLp φ) w = ∫ x, φ x • (w : Plane → ℝ) x := by
    intro w
    rw [L2.inner_def]
    refine integral_congr_ae (hφm.coeFn_toLp.mono fun x hx => ?_)
    simp [hx, mul_comm]
  have hcomm : ∫ τ in a..b, inner ℝ (hφm.toLp φ) (lapOp τ v)
      = inner ℝ (hφm.toLp φ) (∫ τ in a..b, lapOp τ v) :=
    (innerSL ℝ (hφm.toLp φ)).intervalIntegral_comp_comm hGi
  rw [← hpair, ← hpair, hpair (op [] b v - op [] a v), ← hcomm]
  have h1 : ∫ τ in a..b, inner ℝ (hφm.toLp φ) (lapOp τ v) = ∫ τ in a..b, ∫ x, φ x * g τ x := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [hpair]
    exact integral_congr_ae ((hGae τ (hsub hτ)).mono fun x hx => by simp only [hx, smul_eq_mul])
  have h2 : ∫ x, φ x • ((op [] b v - op [] a v : L2) : Plane → ℝ) x
      = ∫ x, ∫ τ in a..b, φ x * g τ x := by
    refine integral_congr_ae (hRae.mono fun x hx => ?_)
    simp only [hx, smul_eq_mul, intervalIntegral.integral_const_mul]
  rw [h1, h2]
  simp only [intervalIntegral.integral_of_le hab]
  refine integral_integral_swap (f := fun τ x => φ x * g τ x) ?_
  have hcont : ContinuousOn (fun q : ℝ × Plane => φ q.2 * g q.1 q.2) (Icc a b ×ˢ tsupport φ) :=
    (hφ.continuous.comp continuous_snd).continuousOn.mul
      (hgc.mono fun q hq => ⟨ha.trans_le hq.1.1, mem_univ _⟩)
  have hint := hcont.integrableOn_compact (μ := volume.prod volume) (isCompact_Icc.prod hc)
  have hint2 : IntegrableOn (fun q : ℝ × Plane => φ q.2 * g q.1 q.2) (Ioc a b ×ˢ univ)
      (volume.prod volume) := by
    refine (hint.mono_set (prod_mono Ioc_subset_Icc_self Subset.rfl)).of_forall_sdiff_eq_zero
      (measurableSet_Ioc.prod MeasurableSet.univ) fun q hq => ?_
    have : q.2 ∉ tsupport φ := fun h => hq.2 ⟨hq.1.1, h⟩
    simp [image_eq_zero_of_notMem_tsupport this]
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hint2
  exact hint2

/-! ### `‖∂_i∂_j v‖₂ ≤ ‖Δv‖₂` -/

private lemma iterD_swap {h : Plane → ℝ} (hh : ContDiff ℝ ∞ h) (a b : Fin 2) :
    iterD e [a, b] h = iterD e [b, a] h := by
  funext x
  change fderiv ℝ (fun y => fderiv ℝ h y (e b)) x (e a)
    = fderiv ℝ (fun y => fderiv ℝ h y (e a)) x (e b)
  have hd : DifferentiableAt ℝ (fderiv ℝ h) x :=
    ((hh.fderiv_right (m := ∞) le_rfl).differentiable (by simp)) x
  have hs : IsSymmSndFDerivAt ℝ h x :=
    (hh.contDiffAt (x := x)).isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 le_top)
  have h1 : ∀ v w : Plane, fderiv ℝ (fun y => fderiv ℝ h y v) x w =
      fderiv ℝ (fderiv ℝ h) x w v := by
    intro v w
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  rw [h1, h1]
  exact hs _ _

private lemma lap_bound_aux (w : Plane → ℝ) (hw : ContDiff ℝ ∞ w)
    (hm : ∀ J, MemLp (iterD e J w) 2 volume) :
    ∫ x, iterD e [0, 1] w x * iterD e [0, 1] w x
      = ∫ x, iterD e [0, 0] w x * iterD e [1, 1] w x := by
  have hsm : ∀ J, ContDiff ℝ ∞ (iterD e J w) := by
    intro J
    induction J with
    | nil => exact hw
    | cons j J ih =>
      exact (ih.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have ibp : ∀ (J K : List (Fin 2)) (v : Fin 2),
      ∫ x, iterD e J w x * iterD e (v :: K) w x
        = -∫ x, iterD e (v :: J) w x * iterD e K w x := by
    intro J K v
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := iterD e J w) (g := iterD e K w) (v := e v) ?_ ?_ ?_
      (fun x _ => (hsm J).differentiable (by simp) x)
      (fun x _ => (hsm K).differentiable (by simp) x)
    · exact (hm (v :: J)).integrable_mul (hm K)
    · exact (hm J).integrable_mul (hm (v :: K))
    · exact (hm J).integrable_mul (hm K)
  have h1 : iterD e [1, 0, 1] w = iterD e [0, 1, 1] w := by
    exact iterD_swap (hsm [1]) 1 0
  have h2 : iterD e [1, 0] w = iterD e [0, 1] w := iterD_swap hw 1 0
  -- `∫ ∂₀₁w ∂₀₁w = -∫ ∂₁w ∂₀₀₁w = ∫ ∂₀₀w ∂₁₁w`
  have A := ibp [1] [0, 1] 0
  have B := ibp [0, 0] [1] 1
  have h3 : iterD e [1, 0, 0] w = iterD e [0, 0, 1] w := by
    have e1 : iterD e [1, 0, 0] w = iterD e [0, 1, 0] w := iterD_swap (hsm [0]) 1 0
    have e2 : iterD e [0, 1, 0] w = iterD e [0, 0, 1] w := by
      change (fun x => fderiv ℝ (iterD e [1, 0] w) x (e 0))
        = fun x => fderiv ℝ (iterD e [0, 1] w) x (e 0)
      rw [h2]
    rw [e1, e2]
  rw [h3] at B
  have C : ∫ x, iterD e [1] w x * iterD e [0, 0, 1] w x
      = ∫ x, iterD e [0, 0, 1] w x * iterD e [1] w x := by
    simp only [mul_comm]
  rw [C] at A
  linarith

lemma norm_op_two_le {σ : ℝ} (hσ : 0 < σ) (u : L2) (i j : Fin 2) :
    ‖op [i, j] σ u‖ ≤ ‖lapOp σ u‖ := by
  have hadm : HeatAdm (u : Plane → ℝ) := heatAdm_of_memLp one_le_two (Lp.memLp u)
  have hw : ContDiff ℝ ∞ (heat σ u) := contDiff_heat hadm hσ
  have hm : ∀ J, MemLp (iterD e J (heat σ u)) 2 volume := fun J => memW J u hσ
  have key := lap_bound_aux _ hw hm
  have hsq : ∀ a b : L2, ∀ f g : Plane → ℝ, a =ᵐ[volume] f → b =ᵐ[volume] g →
      inner ℝ a b = ∫ x, f x * g x := by
    intro a b f g ha hb
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ha, hb] with x h1 h2
    simp [h1, h2, mul_comm]
  set A := op [0, 0] σ u with hA
  set B := op [1, 1] σ u with hB
  set C := op [0, 1] σ u with hC
  have hsw : op [1, 0] σ u = C := by
    refine Lp.ext ((op_ae [1, 0] hσ u).trans ?_)
    rw [iterD_swap hw 1 0]
    exact (op_ae [0, 1] hσ u).symm
  have hCC : inner ℝ C C = inner ℝ A B := by
    rw [hsq C C _ _ (op_ae _ hσ u) (op_ae _ hσ u), hsq A B _ _ (op_ae _ hσ u) (op_ae _ hσ u)]
    exact key
  have hsum : ‖lapOp σ u‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 + 2 * ‖C‖ ^ 2 := by
    change ‖A + B‖ ^ 2 = _
    rw [norm_add_sq_real, ← hCC, real_inner_self_eq_norm_sq]
    ring
  have hfin : ∀ D : L2, ‖D‖ ^ 2 ≤ ‖lapOp σ u‖ ^ 2 → ‖D‖ ≤ ‖lapOp σ u‖ := fun D h =>
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h
  have h00 : ‖A‖ ≤ ‖lapOp σ u‖ := hfin A (by nlinarith [sq_nonneg ‖B‖, sq_nonneg ‖C‖])
  have h11 : ‖B‖ ≤ ‖lapOp σ u‖ := hfin B (by nlinarith [sq_nonneg ‖A‖, sq_nonneg ‖C‖])
  have h01 : ‖C‖ ≤ ‖lapOp σ u‖ := hfin C (by nlinarith [sq_nonneg ‖A‖, sq_nonneg ‖B‖])
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · change ‖op [1, 0] σ u‖ ≤ _
    rw [hsw]
    exact h01
  · exact h11

/-! ### Classical derivatives are weak derivatives -/

lemma hasWeakDeriv_op {σ : ℝ} (hσ : 0 < σ) (u : L2) (J : List (Fin 2)) (j : Fin 2) :
    HasWeakDeriv univ (e j) (op J σ u) (op (j :: J) σ u) := by
  have hadm : HeatAdm (u : Plane → ℝ) := heatAdm_of_memLp one_le_two (Lp.memLp u)
  have h := hasWeakDeriv_of_contDiffOn (Ω := univ) isOpen_univ
    ((contDiff_iterD_heat hadm J hσ).of_le (by simp)).contDiffOn (e j)
  refine h.congr_ae ?_ ?_
  · rw [Measure.restrict_univ]
    exact (op_ae J hσ u).symm
  · rw [Measure.restrict_univ]
    exact (op_ae (j :: J) hσ u).symm

end Magnetic.HeatGaugeAux
