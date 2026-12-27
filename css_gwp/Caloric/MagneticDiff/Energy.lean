module

public import css_gwp.Caloric.MetricDefs
public import css_gwp.Caloric.SmoothExt
import css_gwp.Caloric.TraceMap.Basic
import css_gwp.Caloric.GaussTension
import css_gwp.Caloric.Energy
import css_gwp.Caloric.Evolution
import css_gwp.Magnetic.MagneticFieldSmoothing
import css_gwp.Magnetic.YangMillsHeatFlow
import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The energy identity for the difference of the magnetic fields

The difference `δF₁₂` of the magnetic fields of two caloric solutions solves the heat equation, and
`‖δF₁₂(s)‖₂ ≤ ‖δF₁₂(S)‖₂ + 2‖(s^{1/2}∇)δF₁₂‖_{L²_{ds/s}(s, S) L²}`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace Magnetic

public section

/-- Two extensions live on a common longer interval of heat-times. -/
theorem IsSmoothExt.common_flow {lam S : ℝ} {X X' : FEConfig} {A A' : HConn} {φ φ' : HPlane → ℂ}
    (h : IsSmoothExt lam S X A φ) (h' : IsSmoothExt lam S X' A' φ') :
    ∃ T, S < T ∧ IsCaloricFlow T X A φ ∧ IsCaloricFlow T X' A' φ' := by
  obtain ⟨T, hT, hf⟩ := h.flow
  obtain ⟨T', hT', hf'⟩ := h'.flow
  exact ⟨min T T', lt_min hT hT', hf.mono (min_le_left _ _), hf'.mono (min_le_right _ _)⟩

/-- `‖(s^{1/2}∇)(F₁₂ - F₁₂')(s)‖_{L²}`. -/
@[expose] noncomputable def magDiffGrad (A A' : HConn) : ℝ → ℝ≥0∞ :=
  parNorm 0 0 1 2 (fun z => ((magField A z - magField A' z : ℝ) : ℂ))

/-- The parts of the weak distance that are used for the magnetic field. -/
theorem le_distE0_parts (N M : ℕ) (S : ℝ) (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ) :
    distAS M S A A' ≤ distE0 N M S X X' A A' φ φ' ∧
      eLpNorm (fun x : Plane => φ (S, x) - φ' (S, x)) ⊤ volume ≤ distE0 N M S X X' A A' φ φ' ∧
      eLpNorm (fun x => X.G x - X'.G x) 2 volume ≤ distE0 N M S X X' A A' φ φ' ∧
      scaleNorm (Ioo 0 S) 2 (parNormDiff A A' 0 1 2 φ φ') ≤ distE0 N M S X X' A A' φ φ' ∧
      scaleNorm (Ioo 0 S) 2 (parNormDiff A A' 0 2 2 φ φ') ≤ distE0 N M S X X' A A' φ φ' := by
  have hsum : ∀ m < N + 2, scaleNorm (Ioo 0 S) 2 (parNormDiff A A' 0 (m + 1) 2 φ φ') ≤
      ∑ m ∈ Finset.range (N + 2), scaleNorm (Ioo 0 S) 2 (parNormDiff A A' 0 (m + 1) 2 φ φ') :=
    fun m hm => Finset.single_le_sum
      (f := fun m => scaleNorm (Ioo 0 S) 2 (parNormDiff A A' 0 (m + 1) 2 φ φ'))
      (fun _ _ => zero_le) (Finset.mem_range.2 hm)
  unfold distE0
  refine ⟨le_add_right le_add_self, le_add_self, ?_, ?_, ?_⟩
  · exact le_add_right (le_add_right (le_add_right le_add_self))
  · exact le_add_right (le_add_right (le_add_right (le_add_right (hsum 0 (by omega)))))
  · exact le_add_right (le_add_right (le_add_right (le_add_right (hsum 1 (by omega)))))

/-- The derivatives of `δA(S)` of order `1, …, M + 1` are controlled by `distAS`. -/
theorem eLpNorm_iterD_le_distAS {M m : ℕ} (hm : m < M + 1) (S : ℝ) (A A' : HConn) (k : Fin 2)
    (J : Fin (m + 1) → Fin 2) :
    eLpNorm (fun x : Plane =>
        iterD ex (List.ofFn J) (fun z => A z (ex k) - A' z (ex k)) (S, x)) 2 volume ≤
      distAS M S A A' := by
  unfold distAS
  refine le_add_left ?_
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.2 hm))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ k))
  exact Finset.single_le_sum
    (f := fun J : Fin (m + 1) → Fin 2 => eLpNorm (fun x : Plane =>
      iterD ex (List.ofFn J) (fun z => A z (ex k) - A' z (ex k)) (S, x)) 2 volume)
    (fun _ _ => zero_le) (Finset.mem_univ J)

end

public section

/-! ### Elementary facts -/

/-- `parNorm` only depends on the values of the function on the slab. -/
lemma parNorm_congr {T : ℝ} {A : HConn} {U V : HPlane → ℂ} (h : EqOn U V (slab T))
    {s : ℝ} (hs : s ∈ Ioo 0 T) (α : ℝ) (n : ℕ) (p : ℝ≥0∞) :
    parNorm A α n p U s = parNorm A α n p V s := by
  unfold parNorm
  congr 1
  refine Finset.sum_congr rfl fun J _ => ?_
  congr 1
  funext x
  exact iterCovD_congr (isOpen_slab T) h _ (mem_slab.2 hs)

private lemma sum_word_one (f : List (Fin 2) → ℝ≥0∞) :
    ∑ J : Fin 1 → Fin 2, f (List.ofFn J) = ∑ j : Fin 2, f [j] := by
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ fun J => ?_
  simp [List.ofFn_succ]

/-- `parNorm` of order zero is the `L²` norm of the slice. -/
lemma parNorm_zero_two (U : HPlane → ℂ) (s : ℝ) :
    parNorm 0 0 0 2 U s = eLpNorm (fun x : Plane => U (s, x)) 2 volume := by
  simp [parNorm]

/-- `parNorm` of order one is a sum over the two directions. -/
lemma parNorm_one (A : HConn) (α : ℝ) (p : ℝ≥0∞) (U : HPlane → ℂ) (s : ℝ) :
    parNorm A α 1 p U s = ENNReal.ofReal (s ^ (α + 1 / 2)) *
      ∑ j, eLpNorm (fun x : Plane => covD A (ex j) U (s, x)) p volume := by
  unfold parNorm
  rw [sum_word_one (fun J => eLpNorm (fun x => iterCovD A ex J U (s, x)) p volume), Nat.cast_one]
  rfl

/-- `parNormDiff` of order one is a sum over the two directions. -/
lemma parNormDiff_one (A A' : HConn) (p : ℝ≥0∞) (U U' : HPlane → ℂ) (s : ℝ) :
    parNormDiff A A' 0 1 p U U' s = ENNReal.ofReal (s ^ (1 / 2 : ℝ)) *
      ∑ j, eLpNorm (fun x : Plane => covD A (ex j) U (s, x) - covD A' (ex j) U' (s, x))
        p volume := by
  unfold parNormDiff
  rw [sum_word_one (fun J => eLpNorm (fun x => iterCovD A ex J U (s, x) -
    iterCovD A' ex J U' (s, x)) p volume), Nat.cast_one, zero_add]
  rfl

/-- `‖u v‖₂ ≤ ‖u‖_{L² + L^∞} (‖v‖_∞ + ‖v‖₂)`. -/
lemma eLpNorm_mul_le_normL2Linf (u v : Plane → ℂ) (hv : Continuous v)
    (h2 : eLpNorm v 2 volume ≠ ⊤) (ht : eLpNorm v ⊤ volume ≠ ⊤) :
    eLpNorm (fun x => u x * v x) 2 volume ≤
      normL2Linf u * (eLpNorm v ⊤ volume + eLpNorm v 2 volume) := by
  have hc : eLpNorm v ⊤ volume + eLpNorm v 2 volume ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ht, h2⟩
  have hsplit : ∀ g : Plane → ℂ, eLpNorm g 2 volume ≠ ⊤ →
      eLpNorm (fun x => u x - g x) ⊤ volume ≠ ⊤ → eLpNorm (fun x => u x * v x) 2 volume ≤
        (eLpNorm g 2 volume + eLpNorm (fun x => u x - g x) ⊤ volume) *
          (eLpNorm v ⊤ volume + eLpNorm v 2 volume) := by
    intro g hg hr
    have hgm : MemLp g 2 volume :=
      (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_top_iff_ne_top.2 hg)
    have hrm : MemLp (fun x => u x - g x) ⊤ volume :=
      (memLp_iff_eLpNorm_of_ne_zero (by simp)).2 (lt_top_iff_ne_top.2 hr)
    have hvm := hv.aestronglyMeasurable (μ := (volume : Measure Plane))
    have h1 : eLpNorm (fun x => g x * v x) 2 volume ≤
        eLpNorm g 2 volume * eLpNorm v ⊤ volume :=
      eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top (μ := (volume : Measure Plane)) (φ := g) 2 hvm
    have h3 : eLpNorm (fun x => (u x - g x) * v x) 2 volume ≤
        eLpNorm (fun x => u x - g x) ⊤ volume * eLpNorm v 2 volume :=
      eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm (μ := (volume : Measure Plane)) (f := v) 2
        hrm.aestronglyMeasurable
    have he : (fun x => u x * v x) = fun x => g x * v x + (u x - g x) * v x := by
      funext x; ring
    rw [he]
    refine (eLpNorm_add_le one_le_two).trans ((add_le_add h1 h3).trans ?_)
    rw [add_mul]
    gcongr
    · exact le_self_add
    · exact le_add_self
  by_cases hc0 : eLpNorm v ⊤ volume + eLpNorm v 2 volume = 0
  · have hv0 : ∀ x, v x = 0 := by
      intro x
      have h1 := eNorm_le_eLpNorm_top_of_continuous hv x
      rw [(add_eq_zero.1 hc0).1] at h1
      exact eNorm_eq_zero.1 (nonpos_iff_eq_zero.1 h1)
    simp [hv0]
  refine (ENNReal.div_le_iff hc0 hc).1 (le_iInf fun g => (ENNReal.div_le_iff hc0 hc).2 ?_)
  by_cases hg : eLpNorm g 2 volume = ⊤
  · rw [hg, top_add, ENNReal.top_mul hc0]; exact le_top
  by_cases hr : eLpNorm (fun x => u x - g x) ⊤ volume = ⊤
  · rw [hr, add_top, ENNReal.top_mul hc0]; exact le_top
  exact hsplit g hg hr

/-- The `L^p` norm of a real function seen as a complex one. -/
lemma eLpNorm_ofReal_comp {f : Plane → ℝ} {p : ℝ≥0∞}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun x => (f x : ℂ)) p volume = eLpNorm f p volume :=
  eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hf) hf
    (Eventually.of_forall fun x => Complex.norm_real (f x))

/-! ### The difference flow -/

/-- The difference of two caloric connections is a Yang–Mills heat flow with data `δF̄`. -/
lemma diff_flow {T : ℝ} {X X' : FEConfig} {A A' : HConn} {φ φ' : HPlane → ℂ}
    (h : IsCaloricFlow T X A φ) (h' : IsCaloricFlow T X' A' φ') (hT : 0 < T) :
    IsYMHeatFlow T (fun z => A z - A' z) ∧
      HasMagneticData T (fun z => A z - A' z) (fun x => X.F x - X'.F x) ∧
      EqOn (magField fun z => A z - A' z) (fun z => magField A z - magField A' z) (slab T) := by
  have hΩ := isOpen_slab T
  have hd : ∀ (B : HConn), ContDiffOn ℝ ∞ B (slab T) → ∀ z ∈ slab T, ∀ v : HPlane,
      DifferentiableAt ℝ (fun y => B y v) z := fun B hB z hz v =>
    ((hB.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const _)
  have hcurv : ∀ v w : HPlane, EqOn (curv (fun z => A z - A' z) v w)
      (fun z => curv A v w z - curv A' v w z) (slab T) := by
    intro v w z hz
    simp only [curv_apply, sub_apply]
    rw [fderiv_fun_sub (hd A h.ym.smooth z hz w) (hd A' h'.ym.smooth z hz w),
      fderiv_fun_sub (hd A h.ym.smooth z hz v) (hd A' h'.ym.smooth z hz v)]
    simp only [sub_apply]
    ring
  have hF : EqOn (magField fun z => A z - A' z)
      (fun z => magField A z - magField A' z) (slab T) := hcurv _ _
  have hcd : ∀ (B : HConn), ContDiffOn ℝ ∞ B (slab T) → ∀ z ∈ slab T, ∀ v w : HPlane,
      DifferentiableAt ℝ (curv B v w) z := fun B hB z hz v w =>
    ((contDiffOn_curv hΩ hB v w).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  refine ⟨⟨h.ym.smooth.sub h'.ym.smooth, fun z hz j => ?_⟩, ⟨?_, fun K hK => ?_⟩, hF⟩
  · rw [hcurv es (ex j) hz]
    change curv A es (ex j) z - curv A' es (ex j) z = _
    rw [h.ym.eq z hz j, h'.ym.eq z hz j, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have he : curv (fun z => A z - A' z) (ex l) (ex j) =ᶠ[𝓝 z]
        fun y => curv A (ex l) (ex j) y - curv A' (ex l) (ex j) y := by
      filter_upwards [hΩ.mem_nhds hz] with y hy using hcurv _ _ hy
    rw [he.fderiv_eq, fderiv_fun_sub (hcd A h.ym.smooth z hz _ _) (hcd A' h'.ym.smooth z hz _ _)]
    rfl
  · exact (h.mag.memLp.sub h'.mag.memLp).ae_eq
      (ae_restrict_of_forall_mem (measurableSet_slab T) fun z hz => (hF hz).symm)
  · have h0 := (h.mag.trace K hK).add (h'.mag.trace K hK)
    rw [add_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [Ioo_mem_nhdsGT hT] with s hs
    refine le_trans (le_of_eq (congrArg (fun f => eLpNorm f 2 (volume.restrict K)) ?_))
      (eLpNorm_sub_le one_le_two
        (f := fun x => magField A (s, x) - X.F x)
        (g := fun x => magField A' (s, x) - X'.F x))
    funext x
    rw [hF (mem_slab.2 hs : ((s, x) : HPlane) ∈ slab T)]
    simp only [Pi.sub_apply]
    ring

/-! ### The energy identity -/

/-- `‖δF(s)‖₂ ≤ ‖δF(S)‖₂ + 2 ‖(s^{1/2}∇)δF‖_{L²_{ds/s}(s, S)}` for a Yang–Mills heat flow. -/
lemma magField_energy {T : ℝ} {B : HConn} {F₀ : Plane → ℝ} (hB : IsYMHeatFlow T B)
    (hm : HasMagneticData T B F₀) (hF₀ : MemLp F₀ 2 volume) {s S : ℝ} (hs : 0 < s) (hsS : s ≤ S)
    (hST : S < T) :
    eLpNorm (fun x : Plane => magField B (s, x)) 2 volume ≤
      eLpNorm (fun x : Plane => magField B (S, x)) 2 volume +
        2 * scaleNorm (Ioo s S) 2 (parNorm 0 0 1 2 (fun z => (magField B z : ℂ))) := by
  have hΩ := isOpen_slab T
  set W : HPlane → ℝ := magField B with hW
  have hWs : ContDiffOn ℝ ∞ W (slab T) := contDiffOn_magField hΩ hB.smooth
  set Wc : HPlane → ℂ := fun z => (W z : ℂ) with hWc
  have hWcs : ContDiffOn ℝ ∞ Wc (slab T) := Complex.ofRealCLM.contDiff.comp_contDiffOn hWs
  have hsub : Icc s S ⊆ Ioo 0 T := fun r hr => ⟨hs.trans_le hr.1, hr.2.trans_lt hST⟩
  have hsl : ∀ r ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x : Plane => W (r, x)) := fun r hr =>
    contDiffOn_univ.1 (hWs.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun x _ => mem_slab.2 hr)
  set d : Fin 2 → ℝ → Plane → ℝ := fun j r x => fderiv ℝ (fun y => W (r, y)) x (e j) with hd
  set dd : Fin 2 → ℝ → Plane → ℝ := fun j r x => fderiv ℝ (d j r) x (e j) with hdd
  have hds : ∀ j, ∀ r ∈ Ioo 0 T, ContDiff ℝ ∞ (d j r) := fun j r hr =>
    ((hsl r hr).fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  -- uniform `L²` bounds for the derivatives of order at most two
  have hcast : ∀ (f : Plane → ℝ), ContDiff ℝ ∞ f → ∀ (v : Plane),
      (fun x => fderiv ℝ (fun y => (f y : ℂ)) x v) = fun x => ((fderiv ℝ f x v : ℝ) : ℂ) := by
    intro f hf v
    funext x
    exact fderiv_ofReal (hf.differentiable (by simp) x) v
  have hbd : ∀ n : ℕ, ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ J : Fin n → Fin 2, ∀ r ∈ Icc s S,
      eLpNorm (iterD e (List.ofFn J) (fun y => (W (r, y) : ℂ))) 2 volume ≤ M := by
    intro n
    obtain ⟨C, hC⟩ := magField_smoothing n
    refine ⟨C * eLpNorm F₀ 2 volume / ENNReal.ofReal (s ^ ((n : ℝ) / 2)),
      ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hF₀.eLpNorm_lt_top.ne)
        (ENNReal.ofReal_pos.2 (by positivity)).ne', fun J r hr => ?_⟩
    have h1 := le_trans (le_supNorm (g := parNorm 0 (1 / 2 - ((2 : ℝ≥0∞)⁻¹).toReal) n 2 Wc)
      (hsub hr)) (hC 2 T B F₀ le_rfl hB hm)
    rw [show (1 / 2 : ℝ) - ((2 : ℝ≥0∞)⁻¹).toReal = 0 by simp] at h1
    unfold parNorm at h1
    rw [zero_add] at h1
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 (by positivity)).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    refine le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow hs.le hr.1 (by positivity))) ?_) h1
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ J))
    congr 1
    funext x
    rw [iterCovD_zero, iterD_slice hWcs (hsub hr)]
  obtain ⟨M0, hM0, h0⟩ := hbd 0
  obtain ⟨M1, hM1, h1⟩ := hbd 1
  obtain ⟨M2, hM2, h2⟩ := hbd 2
  have hn0 : ∀ r ∈ Icc s S, eLpNorm (fun x => W (r, x)) 2 volume ≤ M0 := by
    intro r hr
    have := h0 Fin.elim0 r hr
    simp only [List.ofFn_zero, iterD] at this
    rwa [eLpNorm_ofReal_comp (hsl r (hsub hr)).continuous.aestronglyMeasurable] at this
  have hn1 : ∀ j, ∀ r ∈ Icc s S, eLpNorm (d j r) 2 volume ≤ M1 := by
    intro j r hr
    have := h1 (fun _ => j) r hr
    simp only [List.ofFn_succ, List.ofFn_zero, iterD] at this
    rw [hcast _ (hsl r (hsub hr))] at this
    rwa [eLpNorm_ofReal_comp (hds j r (hsub hr)).continuous.aestronglyMeasurable] at this
  have hn2 : ∀ j, ∀ r ∈ Icc s S, eLpNorm (dd j r) 2 volume ≤ M2 := by
    intro j r hr
    have := h2 (fun _ => j) r hr
    simp only [List.ofFn_succ, List.ofFn_zero, iterD] at this
    rw [hcast _ (hsl r (hsub hr))] at this
    have e2 := hcast (d j r) (hds j r (hsub hr)) (e j)
    simp only [hd] at e2 this
    rw [e2] at this
    refine le_trans (le_of_eq ?_) this
    symm
    refine eLpNorm_ofReal_comp ?_
    exact (((hds j r (hsub hr)).continuous_fderiv (by simp)).clm_apply
      continuous_const).aestronglyMeasurable
  have mem : ∀ (f : Plane → ℝ) (M : ℝ≥0∞), M ≠ ⊤ → eLpNorm f 2 volume ≤ M → MemLp f 2 volume :=
    fun f M hM hf => (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
      (lt_of_le_of_lt hf (lt_top_iff_ne_top.2 hM))
  have m0 : ∀ r ∈ Icc s S, MemLp (fun x => W (r, x)) 2 volume := fun r hr =>
    mem _ _ hM0 (hn0 r hr)
  have m1 : ∀ j, ∀ r ∈ Icc s S, MemLp (d j r) 2 volume := fun j r hr => mem _ _ hM1 (hn1 j r hr)
  have m2 : ∀ j, ∀ r ∈ Icc s S, MemLp (dd j r) 2 volume := fun j r hr =>
    mem _ _ hM2 (hn2 j r hr)
  -- the equation
  have heq : ∀ r ∈ Ioo 0 T, ∀ x, fderiv ℝ W (r, x) es = ∑ j, dd j r x := by
    intro r hr x
    have h3 := magField_heat hB (mem_slab.2 hr : ((r, x) : HPlane) ∈ slab T)
    rw [sub_eq_zero] at h3
    rw [hW, h3]
    unfold lap
    refine Finset.sum_congr rfl fun j _ => ?_
    exact iterD_slice hWs hr [j, j] x
  set G : ℝ × Plane → ℝ := fun q => 2 * W q * fderiv ℝ W q es with hG
  have hGc : ContinuousOn G (slab T) :=
    (continuousOn_const.mul hWs.continuousOn).mul
      (contDiffOn_fderiv_apply hΩ hWs es).continuousOn
  have hFTC : ∀ x, W (S, x) ^ 2 - W (s, x) ^ 2 = ∫ r in Ioc s S, G (r, x) := by
    intro x
    rw [← intervalIntegral.integral_of_le hsS]
    symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => W (r, x) ^ 2)
      (fun r hr => ?_) ?_
    · rw [uIcc_of_le hsS] at hr
      have := (hasDerivAt_slice_of_contDiffOn hWs (hsub hr) x).fun_pow 2
      simpa [hG] using this
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hsS]
      exact hGc.comp (Continuous.prodMk_left x).continuousOn fun r hr => mem_slab.2 (hsub hr)
  have hGx : ∀ r ∈ Icc s S, (fun x => G (r, x)) =
      fun x => 2 * (W (r, x) * ∑ j, dd j r x) := by
    intro r hr
    funext x
    simp only [hG]
    rw [heq r (hsub hr)]
    ring
  have hIBP : ∀ r ∈ Icc s S, ∫ x, G (r, x) = -2 * ∑ j, ∫ x, d j r x ^ 2 := by
    intro r hr
    have hi : ∀ j, Integrable fun x => W (r, x) * dd j r x := fun j =>
      MemLp.integrable_mul (m0 r hr) (m2 j r hr)
    have hj : ∀ j, ∫ x, W (r, x) * dd j r x = -∫ x, d j r x ^ 2 := by
      intro j
      have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
        (f := fun x => W (r, x)) (g := d j r) (v := e j)
        (MemLp.integrable_mul (m1 j r hr) (m1 j r hr)) (hi j)
        (MemLp.integrable_mul (m0 r hr) (m1 j r hr))
        (fun x _ => (hsl r (hsub hr)).differentiable (by simp) x)
        (fun x _ => (hds j r (hsub hr)).differentiable (by simp) x)
      rw [this]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hd, pow_two]
    rw [hGx r hr, integral_const_mul]
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun j _ => hi j]
    simp only [hj]
    simp only [Fin.sum_univ_two]
    ring
  have hFub : Integrable G ((volume.restrict (Ioc s S)).prod (volume : Measure Plane)) := by
    have hres : (volume.restrict (Ioc s S)).prod (volume : Measure Plane) =
        (volume : Measure HPlane).restrict (Ioc s S ×ˢ univ) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have hsub' : Ioc s S ×ˢ (univ : Set Plane) ⊆ slab T := prod_mono
      (Ioc_subset_Icc_self.trans hsub) Subset.rfl
    have hGm : AEStronglyMeasurable G ((volume.restrict (Ioc s S)).prod (volume : Measure Plane)) := by
      rw [hres]
      exact (hGc.mono hsub').aestronglyMeasurable (measurableSet_Ioc.prod MeasurableSet.univ)
    refine ⟨hGm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hGm.eNorm]
    set K : ℝ≥0∞ := 2 * (M0 ^ 2 + (2 * M2) ^ 2) with hK
    have hKt : K ≠ ⊤ := by
      have : M0 ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hM0
      have : (2 * M2) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hM2)
      exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.add_ne_top.2 ⟨‹_›, ‹_›⟩)
    refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => K) ?_)
      (by rw [setLIntegral_const]; exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hKt)
            measure_Ioc_lt_top)
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_
    have hr' : r ∈ Icc s S := Ioc_subset_Icc_self hr
    have hL : MemLp (fun x => ∑ j, dd j r x) 2 volume := memLp_finsetSum _ fun j _ => m2 j r hr'
    have hLn : eLpNorm (fun x => ∑ j, dd j r x) 2 volume ≤ 2 * M2 := by
      have he : (fun x => ∑ j, dd j r x) = dd 0 r + dd 1 r := by
        funext x
        rw [Fin.sum_univ_two, Pi.add_apply]
      rw [he, two_mul]
      exact (eLpNorm_add_le one_le_two).trans (add_le_add (hn2 0 r hr') (hn2 1 r hr'))
    have hsq : ∀ f : Plane → ℝ, AEStronglyMeasurable f volume →
        ∫⁻ x, ‖f x‖ₑ ^ 2 = eLpNorm f 2 volume ^ 2 := fun f hf => (eLpNorm_two_sq hf).symm
    rw [show (fun x => ‖G (r, x)‖ₑ) = fun x => ‖2 * (W (r, x) * ∑ j, dd j r x)‖ₑ by
      funext x; rw [congrFun (hGx r hr') x]]
    calc ∫⁻ x, ‖2 * (W (r, x) * ∑ j, dd j r x)‖ₑ
        ≤ ∫⁻ x, 2 * (‖W (r, x)‖ₑ ^ 2 + ‖∑ j, dd j r x‖ₑ ^ 2) := by
          refine lintegral_mono fun x => ?_
          rw [eNorm_mul, eNorm_mul]
          refine mul_le_mul' (le_of_eq (by rw [Real.eNorm_of_nonneg zero_le_two, ENNReal.ofReal_ofNat])) ?_
          rcases le_total ‖W (r, x)‖ₑ ‖∑ j, dd j r x‖ₑ with h | h
          · refine le_trans ?_ le_add_self
            rw [pow_two]; exact mul_le_mul' h le_rfl
          · refine le_trans ?_ le_self_add
            rw [pow_two]; exact mul_le_mul' le_rfl h
      _ = 2 * (eLpNorm (fun x => W (r, x)) 2 volume ^ 2 +
            eLpNorm (fun x => ∑ j, dd j r x) 2 volume ^ 2) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
            lintegral_add_left' ((m0 r hr').aestronglyMeasurable.eNorm.pow_const 2),
            hsq _ (m0 r hr').aestronglyMeasurable, hsq _ hL.aestronglyMeasurable]
      _ ≤ K := by
          rw [hK]
          gcongr
          exact hn0 r hr'
  set D : ℝ → ℝ := fun r => ∑ j, ∫ x, d j r x ^ 2 with hD
  have hD0 : ∀ r, 0 ≤ D r := fun r =>
    Finset.sum_nonneg fun j _ => integral_nonneg fun x => sq_nonneg _
  have hDi : IntegrableOn D (Ioc s S) := by
    have h3 := (hFub.integral_prod_left).const_mul (-(1 / 2) : ℝ)
    refine h3.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_)
    simp only [hIBP r (Ioc_subset_Icc_self hr), hD]
    ring
  have hid : ∫ x, W (s, x) ^ 2 = (∫ x, W (S, x) ^ 2) + 2 * ∫ r in Ioc s S, D r := by
    have hsS' : S ∈ Icc s S := right_mem_Icc.2 hsS
    have hss : s ∈ Icc s S := left_mem_Icc.2 hsS
    have h3 : (∫ x, W (S, x) ^ 2) - ∫ x, W (s, x) ^ 2 = ∫ x, ∫ r in Ioc s S, G (r, x) := by
      rw [← integral_sub (MemLp.integrable_sq (m0 S hsS')) (MemLp.integrable_sq (m0 s hss))]
      exact integral_congr_ae (Eventually.of_forall hFTC)
    have h4 : ∫ x, ∫ r in Ioc s S, G (r, x) = ∫ r in Ioc s S, ∫ x, G (r, x) :=
      (integral_integral_swap (f := fun r x => G (r, x)) hFub).symm
    have h5 : ∫ r in Ioc s S, ∫ x, G (r, x) = ∫ r in Ioc s S, -2 * D r :=
      setIntegral_congr_fun measurableSet_Ioc fun r hr => hIBP r (Ioc_subset_Icc_self hr)
    rw [h4, h5, integral_const_mul] at h3
    linarith only [h3]
  -- conclusion
  set f := parNorm 0 0 1 2 Wc with hf
  have hfm : AEMeasurable f (volume.restrict (Ioo s S)) :=
    (aemeasurable_parNorm (A := 0) contDiffOn_const hWcs 0 1 2).mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo hs.le hST.le) le_rfl)
  have hDf : ∀ r ∈ Ioo s S, ENNReal.ofReal (D r) ≤ f r ^ 2 * ENNReal.ofReal r⁻¹ := by
    intro r hr
    have hr' : r ∈ Icc s S := Ioo_subset_Icc_self hr
    have hr0 : 0 < r := hs.trans hr.1
    have hfr : f r = ENNReal.ofReal (r ^ (1 / 2 : ℝ)) * ∑ j, eLpNorm (d j r) 2 volume := by
      rw [hf, parNorm_one, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have : (fun x : Plane => covD 0 (ex j) Wc (r, x)) = fun x => (d j r x : ℂ) := by
        funext x
        have h6 : iterD ex [j] Wc (r, x) = iterD e [j] (fun y => Wc (r, y)) x :=
          iterD_slice hWcs (hsub hr') [j] x
        simp only [iterD] at h6
        rw [show covD 0 (ex j) Wc (r, x) = fderiv ℝ Wc (r, x) (ex j) by simp [covD], h6]
        exact congrFun (hcast _ (hsl r (hsub hr')) (e j)) x
      rw [this, eLpNorm_ofReal_comp (m1 j r hr').aestronglyMeasurable]
    have hsum : ENNReal.ofReal (D r) = ∑ j, eLpNorm (d j r) 2 volume ^ 2 := by
      rw [hD, ENNReal.ofReal_sum_of_nonneg fun j _ => integral_nonneg fun x => sq_nonneg _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ofReal_integral_eq_lintegral_ofReal (MemLp.integrable_sq (m1 j r hr'))
        (Eventually.of_forall fun x => sq_nonneg _), eLpNorm_two_sq (m1 j r hr').aestronglyMeasurable]
      refine lintegral_congr fun x => ?_
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have hw : ENNReal.ofReal (r ^ (1 / 2 : ℝ)) ^ 2 * ENNReal.ofReal r⁻¹ = 1 := by
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← Real.sqrt_eq_rpow, Real.sq_sqrt hr0.le, mul_inv_cancel₀ hr0.ne', ENNReal.ofReal_one]
    rw [hfr, mul_pow, mul_right_comm, hw, one_mul, hsum, Fin.sum_univ_two, Fin.sum_univ_two,
      add_sq]
    gcongr
    exact le_self_add
  have hsq : ∀ r ∈ Icc s S, eLpNorm (fun x => W (r, x)) 2 volume ^ 2 =
      ENNReal.ofReal (∫ x, W (r, x) ^ 2) := by
    intro r hr
    rw [ofReal_integral_eq_lintegral_ofReal (MemLp.integrable_sq (m0 r hr))
      (Eventually.of_forall fun x => sq_nonneg _), eLpNorm_two_sq (m0 r hr).aestronglyMeasurable]
    refine lintegral_congr fun x => ?_
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hsc : scaleNorm (Ioo s S) 2 f ^ 2 =
      ∫⁻ r in Ioo s S, f r ^ 2 * ENNReal.ofReal r⁻¹ := by
    rw [scaleNorm_two_eq hfm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hDint : ENNReal.ofReal (∫ r in Ioc s S, D r) ≤ scaleNorm (Ioo s S) 2 f ^ 2 := by
    rw [hsc, ofReal_integral_eq_lintegral_ofReal hDi (Eventually.of_forall hD0),
      setLIntegral_congr Ioo_ae_eq_Ioc.symm]
    exact setLIntegral_mono' measurableSet_Ioo hDf
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  set a := eLpNorm (fun x => W (S, x)) 2 volume with ha
  set c := scaleNorm (Ioo s S) 2 f with hc
  calc eLpNorm (fun x => W (s, x)) 2 volume ^ 2
      = ENNReal.ofReal (∫ x, W (s, x) ^ 2) := hsq s (left_mem_Icc.2 hsS)
    _ = a ^ 2 + 2 * ENNReal.ofReal (∫ r in Ioc s S, D r) := by
        rw [hid, ENNReal.ofReal_add (integral_nonneg fun x => sq_nonneg _)
          (mul_nonneg zero_le_two (integral_nonneg hD0)), ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_ofNat, ha, hsq S (right_mem_Icc.2 hsS)]
    _ ≤ a ^ 2 + (2 * c) ^ 2 := by
        rw [mul_pow]
        gcongr
        norm_num
    _ ≤ (a + 2 * c) ^ 2 := by
        rw [add_sq]
        gcongr
        exact le_self_add

end

end Magnetic
