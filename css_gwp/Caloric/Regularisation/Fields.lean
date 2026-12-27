module

public import css_gwp.Caloric.Regularisation.Tools
public import css_gwp.Caloric.GaussTension.Derivative
import css_gwp.Caloric.Slices
import css_gwp.Caloric.Energy
import css_gwp.Magnetic.Parabolic.DiffConnection.Basic
import css_gwp.Caloric.Evolution
import css_gwp.Caloric.SmoothExt
import css_gwp.Caloric.DivCurl
import css_gwp.Caloric.GradientSmoothing
import css_gwp.Caloric.GaussTension.Derivative
import css_gwp.Caloric.HigherEnergy.Slices
import css_gwp.Caloric.TraceMap.Basic
import css_gwp.Caloric.TraceMap.Tools
import css_gwp.Caloric.GaussTension
import css_gwp.Magnetic.MagneticFieldSmoothing
import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.Heat.Initial
import css_gwp.Magnetic.Heat.HeatBounds
import css_gwp.Magnetic.Analysis.WeakDeriv.Basic

/-!
# Continuity of the covariant heat flow: all components except the covariant gradient

For the slices of a caloric flow `(A, φ)` we prove that `φ` (in `L²`), `A` (in `L⁴`), `∇A`,
`F₁₂`, `G`, `∇G` (in `L²`) depend uniformly continuously on `s ∈ (0, S]` and tend to their data
as `s → 0`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-! ### Elementary tools -/

/-- A real function and its complex cast have the same `L^p` norm. -/
theorem eLpNorm_ofReal_fun (f : Plane → ℝ) (p : ℝ≥0∞) (μ : Measure Plane := volume) :
    eLpNorm (fun x => (f x : ℂ)) p μ = eLpNorm f p μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · exact eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hf) hf
      (Eventually.of_forall fun x => Complex.norm_real _)
  · have hf' : ¬ AEStronglyMeasurable (fun x => (f x : ℂ)) μ := fun h =>
      hf (by simpa using Complex.continuous_re.comp_aestronglyMeasurable h)
    rw [eLpNorm_of_not_aestronglyMeasurable hf, eLpNorm_of_not_aestronglyMeasurable hf']

theorem eLpNorm_ofReal_sub (f g : Plane → ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun x => (f x : ℂ) - (g x : ℂ)) p volume =
      eLpNorm (fun x => f x - g x) p volume := by
  rw [← eLpNorm_ofReal_fun (fun x => f x - g x)]
  simp only [Complex.ofReal_sub]

theorem hasTrace_ofReal {p : ℝ≥0∞} {U : HPlane → ℝ} {U0 : Plane → ℝ} (h : HasTrace p U U0) :
    HasTrace p (fun z => (U z : ℂ)) (fun x => (U0 x : ℂ)) := by
  intro K hK
  refine (h K hK).congr fun s => ?_
  rw [← eLpNorm_ofReal_fun (fun x => U (s, x) - U0 x) p (volume.restrict K)]
  simp only [Complex.ofReal_sub]

/-- A bound for a weighted sup norm of derivatives at one time. -/
theorem sum_words_le_of_supNorm {A : HConn} {α e : ℝ} {n : ℕ} {p : ℝ≥0∞} {U : HPlane → ℂ}
    {S s : ℝ} (hs : s ∈ Ioo 0 S) (he : α + (n : ℝ) / 2 = e) {M : ℝ≥0∞}
    (h : supNorm (Ioo 0 S) (parNorm A α n p U) ≤ M) :
    ∑ J : Fin n → Fin 2, eLpNorm (fun x : Plane => iterCovD A ex (List.ofFn J) U (s, x))
        p volume ≤ M * ENNReal.ofReal (s ^ (-e)) := by
  have h1 := (le_iSup₂ (f := fun s (_ : s ∈ Ioo 0 S) => parNorm A α n p U s) s hs).trans h
  rw [parNorm, he] at h1
  have h2 : ENNReal.ofReal (s ^ (-e)) * ENNReal.ofReal (s ^ e) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _), ← Real.rpow_add hs.1,
      neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  have h3 := mul_le_mul_right h1 (ENNReal.ofReal (s ^ (-e)))
  rwa [← mul_assoc, h2, one_mul, mul_comm] at h3

/-- Uniform continuity of the slices from continuity at `0` and integrable bounds for `∂_s U`
away from `0`. -/
theorem sliceCont_of_initial {S T : ℝ} (hST : S < T) {U W : HPlane → ℂ}
    (hU : ContinuousOn U (slab T)) (hW : ContinuousOn W (slab T))
    (hd : ∀ s ∈ Ioo 0 S, ∀ x : Plane, HasDerivAt (fun r => U (r, x)) (W (s, x)) s)
    {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ⊤) {V : Plane → ℂ}
    (h0 : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ > (0 : ℝ), ∀ s ∈ Ioo 0 S, s < δ →
      eLpNorm (fun x : Plane => U (s, x) - V x) p volume ≤ ε)
    (h1 : ∀ a > (0 : ℝ), ∃ g : ℝ → ℝ≥0∞, ∫⁻ r in Ioo 0 S, g r ≠ ⊤ ∧
      ∀ r ∈ Ioo 0 S, a < r → eLpNorm (fun x : Plane => W (r, x)) p volume ≤ g r) :
    SliceCont S p U := by
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨δ0, hδ0, h0⟩ := h0 _ hε2
  obtain ⟨g, hg, hb⟩ := h1 (δ0 / 4) (by positivity)
  obtain ⟨δ1, hδ1, h1⟩ := exists_setLIntegral_Ioo_le hg hε
  refine ⟨min (δ0 / 2) δ1, lt_min (half_pos hδ0) hδ1, fun s₁ s₂ hs₁ h12 hs₂ hlt => ?_⟩
  have hsl : ∀ s ∈ Ioo 0 T, AEStronglyMeasurable (fun x : Plane => U (s, x)) volume :=
    fun s hs => (continuous_slice_of_continuousOn_slab hU hs).aestronglyMeasurable
  have hlt0 := hlt.trans_le (min_le_left _ _)
  by_cases hsmall : s₂ < δ0
  · have hm1 : s₁ ∈ Ioo 0 S := ⟨hs₁, h12.trans_lt hs₂⟩
    have hm2 : s₂ ∈ Ioo 0 S := ⟨hs₁.trans_le h12, hs₂⟩
    have e : (fun x : Plane => U (s₂, x) - U (s₁, x)) =
        (fun x => U (s₂, x) - V x) - fun x => U (s₁, x) - V x := by
      funext x
      simp only [Pi.sub_apply]
      ring
    rw [e]
    refine (eLpNorm_sub_le hp.le).trans ?_
    exact (add_le_add (h0 s₂ hm2 hsmall) (h0 s₁ hm1 (h12.trans_lt hsmall))).trans_eq
      (ENNReal.add_halves ε)
  · have ha : δ0 / 4 < s₁ := by linarith [not_lt.1 hsmall]
    refine (eLpNorm_increment_le_lintegral hST hU hW hd hp hp' hs₁ h12 hs₂).trans ?_
    refine (setLIntegral_mono' measurableSet_Ioo fun r hr => hb r ?_ (ha.trans hr.1)).trans
      (h1 s₁ s₂ hs₁.le hs₂.le (hlt.trans_le (min_le_right _ _)))
    exact ⟨hs₁.trans hr.1, hr.2.trans hs₂⟩

/-! ### The scalar field -/

section Flow

variable {S T : ℝ} {X : FEConfig} {A : HConn} {φ : HPlane → ℂ}

/-- Continuity of `s ↦ φ(s)` in `L²`. -/
theorem small_scalar (hS : 0 < S) (hST : S < T) (h : IsCaloricFlow T X A φ)
    (hF : eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) :
    Small S (fun s₁ s₂ => eLpNorm (fun x : Plane => φ (s₁, x) - φ (s₂, x)) 2 volume)
      (fun s => eLpNorm (fun x : Plane => φ (s, x) - X.φ x) 2 volume) := by
  have hS' := h.mono hST.le
  obtain ⟨C, hC⟩ := covD_smoothing 1
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD
  have hDt : D ≠ ⊤ := X.dNorm_ne_top
  have hW : ContinuousOn (covLap A ex φ) (slab T) :=
    (contDiffOn_covLap (isOpen_slab T) h.ym.smooth h.smooth ex).continuousOn
  refine SliceCont.small (q := 2) ?_ hS hST h.smooth.continuousOn
    X.aestronglyMeasurable_φ one_le_two h.trace_φ
  refine sliceCont_of_deriv hST h.smooth.continuousOn hW
    (fun s hs x => h.hasDerivAt_scalar ⟨hs.1, hs.2.trans hST⟩ x) (by norm_num) ENNReal.ofNat_ne_top
    (g := fun r => (2 * (C * D)) * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)))
    (lintegral_const_mul_rpow_ne_top hS.le (by norm_num)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hDt)))
    fun r hr => ?_
  have h2 := sum_words_le_of_supNorm (e := 1 / 2) hr (by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num)
    (le_self_add.trans (hC S X A φ 2 hS hS' hF le_rfl))
  have hcont : ∀ l : Fin 2, Continuous fun x : Plane => covD A (ex l) (covD A (ex l) φ) (r, x) :=
    fun l => continuous_slice_of_continuousOn_slab (contDiffOn_covD (isOpen_slab T) h.ym.smooth
      (contDiffOn_covD (isOpen_slab T) h.ym.smooth h.smooth (ex l)) (ex l)).continuousOn
      ⟨hr.1, hr.2.trans hST⟩
  have e : (fun x : Plane => covLap A ex φ (r, x)) =
      ∑ l : Fin 2, fun x : Plane => covD A (ex l) (covD A (ex l) φ) (r, x) := by
    funext x
    simp only [covLap, Finset.sum_apply]
  rw [e]
  refine (eLpNorm_sum_le one_le_two).trans ?_
  rw [mul_assoc, two_mul, Fin.sum_univ_two]
  refine add_le_add ?_ ?_
  · exact (HigherEnergyAux.le_sum_word (L := [0, 0])
      (fun L => eLpNorm (fun x : Plane => iterCovD A ex L φ (r, x)) 2 volume) rfl).trans h2
  · exact (HigherEnergyAux.le_sum_word (L := [1, 1])
      (fun L => eLpNorm (fun x : Plane => iterCovD A ex L φ (r, x)) 2 volume) rfl).trans h2

/-! ### The magnetic field -/

/-- Continuity of `s ↦ F₁₂(s)` in `L²`. -/
theorem small_magField (hS : 0 < S) (hST : S < T) (h : IsCaloricFlow T X A φ) :
    Small S
      (fun s₁ s₂ => eLpNorm (fun x : Plane => magField A (s₁, x) - magField A (s₂, x)) 2 volume)
      (fun s => eLpNorm (fun x : Plane => magField A (s, x) - X.F x) 2 volume) := by
  have hcont : ContinuousOn (fun z => (magField A z : ℂ)) (slab T) :=
    Complex.continuous_ofReal.comp_continuousOn
      (contDiffOn_magField (isOpen_slab T) h.ym.smooth).continuousOn
  set Fc : Plane → ℂ := fun x => (X.F x : ℂ) with hFc
  have hF2 : MemLp Fc 2 volume := X.memLp_F_two.ofReal
  have hadm := Heat.heatAdm_of_memLp one_le_two hF2
  have hslice : ∀ s ∈ Ioo 0 T, (fun x : Plane => (magField A (s, x) : ℂ)) = heat s Fc := by
    intro s hs
    funext x
    rw [magField_eq_heat h.ym h.mag X.memLp_F_two hs]
    simp only [heat, hFc]
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp
  have key : SliceCont S 2 (fun z => (magField A z : ℂ)) := by
    intro ε hε
    have h1 := ENNReal.tendsto_nhds_zero.1 (Heat.tendsto_eLpNorm_heat_sub hF2) ε hε
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
    refine ⟨u, hu, fun s₁ s₂ h₁ h12 h₂ hlt => ?_⟩
    rcases h12.lt_or_eq with h12 | h12
    swap
    · subst h12
      simp
    have hd : 0 < s₂ - s₁ := sub_pos.2 h12
    have hb : eLpNorm (heat (s₂ - s₁) Fc - Fc) 2 volume ≤ ε := hsub ⟨hd, hlt⟩
    have hadm' : Heat.HeatAdm (heat (s₂ - s₁) Fc) := by
      rw [← hslice _ ⟨hd, by linarith [h₂.trans hST]⟩]
      refine Heat.heatAdm_of_memLp one_le_two ?_
      rw [hslice _ ⟨hd, by linarith [h₂.trans hST]⟩]
      exact Heat.memLp_heat hd one_le_two le_rfl hF2
    have e : (fun x : Plane => (magField A (s₂, x) : ℂ) - (magField A (s₁, x) : ℂ)) =
        heat s₁ (heat (s₂ - s₁) Fc - Fc) := by
      funext x
      rw [Heat.heat_sub hadm' hadm h₁, Heat.heat_heat hadm h₁ hd, add_sub_cancel,
        ← hslice s₂ ⟨h₁.trans h12, h₂.trans hST⟩, ← hslice s₁ ⟨h₁, h12.trans (h₂.trans hST)⟩]
    rw [e]
    refine (Heat.eLpNorm_heat_le_self ?_ h₁ one_le_two).trans hb
    exact ((Heat.memLp_heat hd one_le_two le_rfl hF2).sub hF2).aestronglyMeasurable
  refine (SliceCont.small (q := 2) key hS hST hcont hF2.aestronglyMeasurable one_le_two
    (hasTrace_ofReal h.mag.trace)).mono (fun s₁ _ s₂ _ => ?_) fun s _ => ?_
  · rw [eLpNorm_ofReal_sub]
  · rw [eLpNorm_ofReal_sub]

/-! ### The Gauss tension field -/

/-- Continuity of `s ↦ G(s)` in `L²`. -/
theorem small_gauss (hS : 0 < S) (hST : S < T) (h : IsCaloricFlow T X A φ)
    (hF : eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) :
    Small S
      (fun s₁ s₂ =>
        eLpNorm (fun x : Plane => gaussField A φ (s₁, x) - gaussField A φ (s₂, x)) 2 volume)
      (fun s => eLpNorm (fun x : Plane => gaussField A φ (s, x) - X.G x) 2 volume) := by
  have hS' := h.mono hST.le
  obtain ⟨C1, hC1⟩ := covD_smoothing 0
  obtain ⟨C2, hC2⟩ := gauss_smoothing 1
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD
  have hDt : D ≠ ⊤ := X.dNorm_ne_top
  set E := ∑ j, eLpNorm (X.dG j) 2 volume with hE
  have hEt : E ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ => (X.memLp_dG i).eLpNorm_ne_top
  have hz : ContDiffOn ℝ ∞ (0 : HConn) (slab T) := contDiffOn_const
  have hG := contDiffOn_gaussC h
  have hlapc : ContinuousOn (covLap 0 ex (gaussC A φ)) (slab T) :=
    (contDiffOn_covLap (isOpen_slab T) hz hG ex).continuousOn
  have hsrc : ContinuousOn (gaussSource A φ) (slab T) := (contDiffOn_gaussSource h).continuousOn
  have hderiv : ∀ s ∈ Ioo 0 S, ∀ x : Plane, HasDerivAt (fun r => gaussC A φ (r, x))
      (covLap 0 ex (gaussC A φ) (s, x) + gaussSource A φ (s, x)) s := by
    intro s hs x
    have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans hST⟩
    have he := parOp_zero_gaussC h (mem_slab.2 hsT : ((s, x) : HPlane) ∈ slab T)
    rw [parOp, sub_eq_iff_eq_add] at he
    have h0 : covD 0 es (gaussC A φ) (s, x) = fderiv ℝ (gaussC A φ) (s, x) es := by
      simp [covD]
    rw [add_comm, ← he, h0]
    exact hasDerivAt_slice_of_contDiffOn hG hsT x
  set K : ℝ≥0∞ := 2 * (C2 * (E + D ^ 2)) + 2 * (C1 * D) ^ 2 with hK
  have hKt : K ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
    · exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.add_ne_top.2 ⟨hEt, ENNReal.pow_ne_top hDt⟩))
    · exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top
        (ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hDt))
  have key : SliceCont S 2 (gaussC A φ) := by
    refine sliceCont_of_deriv hST hG.continuousOn (hlapc.add hsrc) hderiv (by norm_num)
      ENNReal.ofNat_ne_top (g := fun r => K * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)))
      (lintegral_const_mul_rpow_ne_top hS.le (by norm_num) hKt) fun r hr => ?_
    have hrT : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans hST⟩
    have hlsl : Continuous fun x : Plane => covLap 0 ex (gaussC A φ) (r, x) :=
      continuous_slice_of_continuousOn_slab hlapc hrT
    have hssl : Continuous fun x : Plane => gaussSource A φ (r, x) :=
      continuous_slice_of_continuousOn_slab hsrc hrT
    refine (eLpNorm_add_le (f := fun x : Plane => covLap 0 ex (gaussC A φ) (r, x))
      (g := fun x : Plane => gaussSource A φ (r, x)) one_le_two).trans ?_
    rw [hK, add_mul]
    refine add_le_add ?_ ?_
    · have h2 := sum_words_le_of_supNorm (A := 0) (α := -((2 : ℝ≥0∞)⁻¹).toReal) (n := 2)
        (U := gaussC A φ) (p := 2) (e := 1 / 2) hr
        (by rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num)
        (le_self_add.trans (hC2 S X A φ 2 hS hS' hF le_rfl))
      have e : (fun x : Plane => covLap 0 ex (gaussC A φ) (r, x)) =
          ∑ l : Fin 2, fun x : Plane => covD 0 (ex l) (covD 0 (ex l) (gaussC A φ)) (r, x) := by
        funext x
        simp only [covLap, Finset.sum_apply]
      have hcont : ∀ l : Fin 2, Continuous fun x : Plane =>
          covD 0 (ex l) (covD 0 (ex l) (gaussC A φ)) (r, x) := fun l =>
        continuous_slice_of_continuousOn_slab (contDiffOn_covD (isOpen_slab T) hz
          (contDiffOn_covD (isOpen_slab T) hz hG (ex l)) (ex l)).continuousOn hrT
      rw [e]
      refine (eLpNorm_sum_le one_le_two).trans ?_
      rw [mul_assoc, two_mul, Fin.sum_univ_two]
      refine add_le_add ?_ ?_
      · exact (HigherEnergyAux.le_sum_word (L := [0, 0]) (fun L => eLpNorm (fun x : Plane =>
          iterCovD 0 ex L (gaussC A φ) (r, x)) 2 volume) rfl).trans h2
      · exact (HigherEnergyAux.le_sum_word (L := [1, 1]) (fun L => eLpNorm (fun x : Plane =>
          iterCovD 0 ex L (gaussC A φ) (r, x)) 2 volume) rfl).trans h2
    · have h2 := sum_words_le_of_supNorm (A := A) (α := -((4 : ℝ≥0∞)⁻¹).toReal) (n := 1)
        (U := φ) (p := 4) (e := 1 / 4) hr
        (by rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num)
        (le_self_add.trans (hC1 S X A φ 4 hS hS' hF (by norm_num)))
      have hDc : ∀ j : Fin 2, Continuous fun x : Plane => covD A (ex j) φ (r, x) := fun j =>
        continuous_slice_of_continuousOn_slab (contDiffOn_covD_flow h j).continuousOn hrT
      have h4 : ∀ j : Fin 2, eLpNorm (fun x : Plane => covD A (ex j) φ (r, x)) 4 volume ≤
          C1 * D * ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) := fun j =>
        (HigherEnergyAux.le_sum_word (L := [j])
            (fun L => eLpNorm (fun x : Plane => iterCovD A ex L φ (r, x)) 4 volume) rfl).trans h2
      have : ENNReal.HolderTriple 4 4 2 := ⟨by
        rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by norm_num) (by norm_num),
          ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
          one_mul]⟩
      have h5 : ∀ j : Fin 2, eLpNorm (fun x : Plane =>
          (‖covD A (ex j) φ (r, x)‖ : ℂ) * (‖covD A (ex j) φ (r, x)‖ : ℂ)) 2 volume ≤
          (C1 * D) ^ 2 * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) := by
        intro j
        have hn : Continuous fun x : Plane => (‖covD A (ex j) φ (r, x)‖ : ℂ) :=
          Complex.continuous_ofReal.comp (hDc j).norm
        refine (HigherEnergyAux.holder_mul hn hn 4 4).trans ?_
        have e4 : eLpNorm (fun x : Plane => (‖covD A (ex j) φ (r, x)‖ : ℂ)) 4 volume =
            eLpNorm (fun x : Plane => covD A (ex j) φ (r, x)) 4 volume :=
          eLpNorm_congr_norm_ae hn.aestronglyMeasurable (hDc j).aestronglyMeasurable
            (Eventually.of_forall fun x => by simp)
        rw [e4]
        refine (mul_le_mul' (h4 j) (h4 j)).trans_eq ?_
        have e5 : ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) * ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) =
            ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.1.le _), ← Real.rpow_add hr.1]
          norm_num
        rw [← e5, pow_two]
        ring
      have e : (fun x : Plane => gaussSource A φ (r, x)) = ∑ j : Fin 2, fun x : Plane =>
          (‖covD A (ex j) φ (r, x)‖ : ℂ) * (‖covD A (ex j) φ (r, x)‖ : ℂ) := by
        funext x
        simp only [gaussSource, Finset.sum_apply, Complex.ofReal_sum, pow_two, Complex.ofReal_mul]
      rw [e]
      refine (eLpNorm_sum_le one_le_two).trans ?_
      rw [mul_assoc, two_mul, Fin.sum_univ_two]
      exact add_le_add (h5 0) (h5 1)
  refine (SliceCont.small (q := 1) key hS hST hG.continuousOn
    X.memLp_G_top.ofReal.aestronglyMeasurable le_rfl (hasTrace_gaussC h (hS.trans hST))).mono
    (fun s₁ _ s₂ _ => ?_) fun s _ => ?_
  · rw [← eLpNorm_ofReal_sub]
    rfl
  · rw [← eLpNorm_ofReal_sub]
    rfl

/-! ### The gradient of the Gauss tension field -/

/-- Continuity of `s ↦ ∂_j G(s)` in `L²`. -/
theorem small_dGauss (hS : 0 < S) (hST : S < T) (h : IsCaloricFlow T X A φ)
    (hF : eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) (j : Fin 2) :
    Small S
      (fun s₁ s₂ => eLpNorm (fun x : Plane => dGauss A φ j (s₁, x) - dGauss A φ j (s₂, x))
        2 volume)
      (fun s => eLpNorm (fun x : Plane => dGauss A φ j (s, x) - (X.dG j x : ℂ)) 2 volume) := by
  have hS' := h.mono hST.le
  obtain ⟨C2, hC2⟩ := gauss_smoothing 2
  obtain ⟨Cs, hCs⟩ := srcInt_le
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD
  have hDt : D ≠ ⊤ := X.dNorm_ne_top
  set E := ∑ j, eLpNorm (X.dG j) 2 volume with hE
  have hEt : E ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ => (X.memLp_dG i).eLpNorm_ne_top
  have hz : ContDiffOn ℝ ∞ (0 : HConn) (slab T) := contDiffOn_const
  have hG := contDiffOn_gaussC h
  have hdG := contDiffOn_dGauss h j
  have hlapc : ContinuousOn (covLap 0 ex (dGauss A φ j)) (slab T) :=
    (contDiffOn_covLap (isOpen_slab T) hz hdG ex).continuousOn
  have hsrc : ContinuousOn (dSource A φ j) (slab T) := (contDiffOn_dSource h j).continuousOn
  have hsint : srcInt A φ j S ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.pow_ne_top hDt))
      (hCs S X A φ hS hS' hF j)
  have hderiv : ∀ s ∈ Ioo 0 S, ∀ x : Plane, HasDerivAt (fun r => dGauss A φ j (r, x))
      (covLap 0 ex (dGauss A φ j) (s, x) + dSource A φ j (s, x)) s := by
    intro s hs x
    have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans hST⟩
    have he := parOp_zero_dGauss h j (mem_slab.2 hsT : ((s, x) : HPlane) ∈ slab T)
    rw [parOp, sub_eq_iff_eq_add] at he
    have h0 : covD 0 es (dGauss A φ j) (s, x) = fderiv ℝ (dGauss A φ j) (s, x) es := by
      simp [covD]
    rw [add_comm, ← he, h0]
    exact hasDerivAt_slice_of_contDiffOn hdG hsT x
  have hdata : AEStronglyMeasurable (fun x => (X.dG j x : ℂ)) volume :=
    (X.memLp_dG j).ofReal.aestronglyMeasurable
  have key : SliceCont S 2 (dGauss A φ j) := by
    refine sliceCont_of_initial hST hdG.continuousOn (hlapc.add hsrc) hderiv (by norm_num)
      ENNReal.ofNat_ne_top (V := fun x => (X.dG j x : ℂ)) (fun ε hε => ?_) fun a ha => ?_
    · have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
      have h1 := ENNReal.tendsto_nhds_zero.1
        (Heat.tendsto_eLpNorm_heat_sub (X.memLp_dG j).ofReal) _ hε2
      obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
      obtain ⟨δ, hδ, h2⟩ := exists_setLIntegral_Ioo_le (S := S)
        (g := fun r => eLpNorm (fun x => dSource A φ j (r, x)) 2 volume) hsint hε2
      refine ⟨min u δ, lt_min hu hδ, fun s hs hlt => ?_⟩
      have e : (fun x : Plane => dGauss A φ j (s, x) - (X.dG j x : ℂ)) =
          (fun x => dGauss A φ j (s, x) - heat s (fun y => (X.dG j y : ℂ)) x) +
            (heat s (fun y => (X.dG j y : ℂ)) - fun y => (X.dG j y : ℂ)) := by
        funext x
        simp only [Pi.add_apply, Pi.sub_apply]
        ring
      rw [e]
      refine (eLpNorm_add_le one_le_two).trans ?_
      refine (add_le_add ?_ (hsub ⟨hs.1, hlt.trans_le (min_le_left _ _)⟩)).trans_eq
        (ENNReal.add_halves ε)
      refine (eLpNorm_dGauss_sub_le hS hS' hF j hs).trans ?_
      exact h2 0 s le_rfl hs.2.le (by simpa using hlt.trans_le (min_le_right _ _))
    · set K : ℝ≥0∞ := 2 * (C2 * (E + D ^ 2)) with hK
      have hKt : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top
        (ENNReal.mul_ne_top ENNReal.coe_ne_top
          (ENNReal.add_ne_top.2 ⟨hEt, ENNReal.pow_ne_top hDt⟩))
      set L : ℝ≥0∞ := K * ENNReal.ofReal a⁻¹ with hL
      have hLt : L ≠ ⊤ := ENNReal.mul_ne_top hKt ENNReal.ofReal_ne_top
      refine ⟨fun r => L + eLpNorm (fun x => dSource A φ j (r, x)) 2 volume, ?_,
        fun r hr har => ?_⟩
      · rw [lintegral_add_left measurable_const, setLIntegral_const]
        refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hLt ?_, hsint⟩
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_ne_top
      have hrT : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans hST⟩
      refine (eLpNorm_add_le (f := fun x : Plane => covLap 0 ex (dGauss A φ j) (r, x))
        (g := fun x : Plane => dSource A φ j (r, x)) one_le_two).trans (add_le_add ?_ le_rfl)
      have h2 := sum_words_le_of_supNorm (A := 0) (α := -((2 : ℝ≥0∞)⁻¹).toReal) (n := 3)
        (U := gaussC A φ) (p := 2) (e := 1) hr
        (by rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num)
        (le_self_add.trans (hC2 S X A φ 2 hS hS' hF le_rfl))
      have h3 : C2 * (E + D ^ 2) * ENNReal.ofReal (r ^ (-1 : ℝ)) ≤
          C2 * (E + D ^ 2) * ENNReal.ofReal a⁻¹ := by
        refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
        rw [Real.rpow_neg_one]
        exact inv_anti₀ ha har.le
      have e : (fun x : Plane => covLap 0 ex (dGauss A φ j) (r, x)) =
          ∑ l : Fin 2, fun x : Plane => covD 0 (ex l) (covD 0 (ex l) (dGauss A φ j)) (r, x) := by
        funext x
        simp only [covLap, Finset.sum_apply]
      have hcont : ∀ l : Fin 2, Continuous fun x : Plane =>
          covD 0 (ex l) (covD 0 (ex l) (dGauss A φ j)) (r, x) := fun l =>
        continuous_slice_of_continuousOn_slab (contDiffOn_covD (isOpen_slab T) hz
          (contDiffOn_covD (isOpen_slab T) hz hdG (ex l)) (ex l)).continuousOn hrT
      have hdGc : dGauss A φ j = covD 0 (ex j) (gaussC A φ) := by
        funext z
        simp [covD, dGauss]
      rw [e]
      refine (eLpNorm_sum_le one_le_two).trans ?_
      rw [hL, hK, mul_assoc, two_mul, Fin.sum_univ_two]
      have h4 : ∀ l : Fin 2, eLpNorm (fun x : Plane =>
          covD 0 (ex l) (covD 0 (ex l) (dGauss A φ j)) (r, x)) 2 volume ≤
          C2 * (E + D ^ 2) * ENNReal.ofReal a⁻¹ := by
        intro l
        rw [hdGc]
        exact ((HigherEnergyAux.le_sum_word (L := [l, l, j]) (fun L => eLpNorm (fun x : Plane =>
          iterCovD 0 ex L (gaussC A φ) (r, x)) 2 volume) rfl).trans h2).trans h3
      exact add_le_add (h4 0) (h4 1)
  exact SliceCont.small (q := 2) key hS hST hdG.continuousOn hdata one_le_two
    (hasTrace_dGauss hS hS' hF j)

/-! ### The connection -/

/-- A modulus of continuity gives `Small`. -/
theorem Small.of_modulus {S : ℝ} {d : ℝ → ℝ → ℝ≥0∞} {d0 : ℝ → ℝ≥0∞} {w : ℝ → ℝ≥0∞}
    (hw : Tendsto w (𝓝 0) (𝓝 0))
    (h1 : ∀ s₁ ∈ Ioc 0 S, ∀ s₂ ∈ Ioc 0 S, d s₁ s₂ ≤ w |s₁ - s₂|)
    (h2 : ∀ s ∈ Ioc 0 S, d0 s ≤ w s) : Small S d d0 := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (ENNReal.tendsto_nhds_zero.1 hw ε hε)
  refine ⟨δ, hδ, fun s₁ hs₁ s₂ hs₂ hd => (h1 s₁ hs₁ s₂ hs₂).trans (h ?_),
    fun s hs hd => (h2 s hs).trans (h ?_)⟩
  · rwa [Real.dist_0_eq_abs, abs_abs]
  · rwa [Real.dist_0_eq_abs, abs_of_pos hs.1]

/-- Continuity of `s ↦ A_k(s)` in `L⁴`. -/
theorem small_conn {lam : ℝ} (h : IsSmoothExt lam S X A φ) (k : Fin 2) :
    Small S
      (fun s₁ s₂ => eLpNorm (fun x : Plane => A (s₁, x) (ex k) - A (s₂, x) (ex k)) 4 volume)
      (fun s => eLpNorm (fun x : Plane => A (s, x) (ex k) - X.a k x) 4 volume) := by
  set M := eLpNorm X.F 2 volume with hM
  have hMt : M ≠ ⊤ := X.memLp_F_two.eLpNorm_ne_top
  refine Small.of_modulus (w := fun t => ENNReal.ofReal (8 * t ^ (1 / 4 : ℝ)) * M) ?_
    (fun s₁ h₁ s₂ h₂ => ?_) fun s hs => h.eLpNorm_conn_slice_sub_data_le hs k
  · have h1 : Tendsto (fun t : ℝ => 8 * t ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 (1 / 4 : ℝ) (Or.inr (by norm_num))).const_mul
        8).tendsto
      rwa [Real.zero_rpow (by norm_num), mul_zero] at this
    have h2 := ENNReal.Tendsto.mul_const (b := M) (ENNReal.tendsto_ofReal h1) (Or.inr hMt)
    rwa [ENNReal.ofReal_zero, zero_mul] at h2
  · have key : ∀ r ∈ Ioc 0 S, ∀ s ∈ Ioc 0 S, r ≤ s →
        eLpNorm (fun x : Plane => A (s, x) (ex k) - A (r, x) (ex k)) 4 volume ≤
          ENNReal.ofReal (8 * (s - r) ^ (1 / 4 : ℝ)) * M := by
      intro r hr s hs hrs
      refine (h.eLpNorm_conn_slice_increment_le hr.1 hrs hs.2 k).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      have h3 := Real.rpow_add_le_add_rpow (sub_nonneg.2 hrs) hr.1.le
        (p := 1 / 4) (by norm_num) (by norm_num)
      rw [sub_add_cancel] at h3
      linarith
    rcases le_total s₁ s₂ with h12 | h12
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h12)]
      change eLpNorm ((fun x : Plane => A (s₁, x) (ex k)) - fun x => A (s₂, x) (ex k)) 4 volume ≤ _
      rw [eLpNorm_sub_comm]
      exact key s₁ h₁ s₂ h₂ h12
    · rw [abs_of_nonneg (sub_nonneg.2 h12)]
      exact key s₂ h₂ s₁ h₁ h12

/-! ### Derivatives of the connection -/

/-- The divergence of the connection slices is that of the data. -/
theorem div_conn_slice (h : IsCaloricFlow T X A φ) {s : ℝ} (hs : s ∈ Ioo 0 T) :
    (fun x : Plane => fderiv ℝ (fun w => A w (ex 0)) (s, x) (ex 0) +
          fderiv ℝ (fun w => A w (ex 1)) (s, x) (ex 1))
        =ᵐ[volume] fun x => X.da 0 0 x + X.da 1 1 x := by
  have hT : 0 < T := hs.1.trans hs.2
  have hz := gauss_isYMHeatFlow_zero T
  have hcz : IsCaloric T 0 := fun z _ => by simp
  have htz : ∀ k : Fin 2, HasTrace 1 (fun z => (0 : HConn) z (ex k)) (fun _ => (0 : ℝ)) :=
    fun k K _ => by
      have : ∀ r : ℝ, (fun x : Plane => (0 : HConn) (r, x) (ex k) - (0 : ℝ)) = 0 :=
        fun r => by
          funext x
          simp
      simp only [this, eLpNorm_zero]
      exact tendsto_const_nhds
  have hg : ∀ j k : Fin 2, HasWeakDeriv univ (e j) (fun x => X.a k x - (0 : ℝ))
      (X.da j k) := fun j k => by
    simpa only [sub_zero] using X.weak_da j k
  have h1 := DiffConnection.div_sub_ae (a' := fun _ _ => (0 : ℝ)) h.ym hz h.caloric hcz h.trace_a htz hg hs
  have h2 : (fun x : Plane => ∑ l, fderiv ℝ (fun w => A w (ex l) - (0 : HConn) w (ex l)) (s, x)
      (ex l)) = fun x => fderiv ℝ (fun w => A w (ex 0)) (s, x) (ex 0) +
        fderiv ℝ (fun w => A w (ex 1)) (s, x) (ex 1) := by
    funext x
    simp [Fin.sum_univ_two]
  rw [h2] at h1
  exact h1

/-- Continuity of `s ↦ ∇A(s)` in `L²`. -/
theorem small_dconn {lam : ℝ} (hlam : 0 < lam) (h : IsSmoothExt lam S X A φ) :
    Small S
      (fun s₁ s₂ => ∑ j, ∑ k, eLpNorm (fun x : Plane =>
        fderiv ℝ (fun z => A z (ex k)) (s₁, x) (ex j) -
          fderiv ℝ (fun z => A z (ex k)) (s₂, x) (ex j)) 2 volume)
      (fun s => ∑ j, ∑ k, eLpNorm (fun x : Plane =>
        fderiv ℝ (fun z => A z (ex k)) (s, x) (ex j) - X.da j k x) 2 volume) := by
  obtain ⟨C, hC⟩ := eLpNorm_grad_le_div_curl
  have hS : 0 < S := (IsSmoothExt.basic hlam h).1
  obtain ⟨T, hST, hf⟩ := h.flow
  have hslice : ∀ s ∈ Ioc 0 S,
      (∀ k, MemLp (fun x : Plane => A (s, x) (ex k)) 4 volume) ∧
      (∀ j k, HasWeakDeriv univ (e j) (fun x : Plane => A (s, x) (ex k))
        (fun x => fderiv ℝ (fun z => A z (ex k)) (s, x) (ex j))) ∧
      (fun x : Plane => fderiv ℝ (fun w => A w (ex 0)) (s, x) (ex 0) +
          fderiv ℝ (fun w => A w (ex 1)) (s, x) (ex 1))
        =ᵐ[volume] fun x => X.da 0 0 x + X.da 1 1 x := by
    intro s hs
    obtain ⟨Y, hY⟩ := exists_isSlice hlam h hs
    refine ⟨fun k => ?_, fun j k => ?_, div_conn_slice hf ⟨hs.1, hs.2.trans_lt hST⟩⟩
    · rw [← hY.a k]
      exact Y.memLp_a k
    · rw [← hY.a k, ← hY.da j k]
      exact Y.weak_da j k
  have hsl : ∀ s : ℝ, ∀ x : Plane,
      fderiv ℝ (fun z => A z (ex 1)) (s, x) (ex 0) -
        fderiv ℝ (fun z => A z (ex 0)) (s, x) (ex 1) = magField A (s, x) := fun _ _ => rfl
  refine ((small_magField hS hST hf).const_mul C).mono (fun s₁ h₁ s₂ h₂ => ?_) fun s hs => ?_
  · obtain ⟨m₁, w₁, d₁⟩ := hslice s₁ h₁
    obtain ⟨m₂, w₂, d₂⟩ := hslice s₂ h₂
    refine (hC (fun k x => A (s₁, x) (ex k) - A (s₂, x) (ex k))
      (fun j k x => fderiv ℝ (fun z => A z (ex k)) (s₁, x) (ex j) -
        fderiv ℝ (fun z => A z (ex k)) (s₂, x) (ex j))
      (fun k => (m₁ k).sub (m₂ k)) fun j k => (w₁ j k).sub (w₂ j k)).trans
      (mul_le_mul_right ?_ _)
    have hdiv : eLpNorm (fun x : Plane =>
        (fderiv ℝ (fun z => A z (ex 0)) (s₁, x) (ex 0) -
          fderiv ℝ (fun z => A z (ex 0)) (s₂, x) (ex 0)) +
        (fderiv ℝ (fun z => A z (ex 1)) (s₁, x) (ex 1) -
          fderiv ℝ (fun z => A z (ex 1)) (s₂, x) (ex 1))) 2 volume = 0 := by
      rw [eLpNorm_congr_ae (g := 0) ?_]
      · exact eLpNorm_zero
      filter_upwards [d₁, d₂] with x h1 h2
      simp only [Pi.zero_apply]
      linear_combination h1 - h2
    rw [hdiv, add_zero]
    refine le_of_eq (congrArg (fun f => eLpNorm f 2 volume) (funext fun x => ?_))
    rw [← hsl s₁ x, ← hsl s₂ x]
    ring
  · obtain ⟨m, w, d⟩ := hslice s hs
    refine (hC (fun k x => A (s, x) (ex k) - X.a k x)
      (fun j k x => fderiv ℝ (fun z => A z (ex k)) (s, x) (ex j) - X.da j k x)
      (fun k => (m k).sub (X.memLp_a k)) fun j k => (w j k).sub (X.weak_da j k)).trans
      (mul_le_mul_right ?_ _)
    have hdiv : eLpNorm (fun x : Plane =>
        (fderiv ℝ (fun z => A z (ex 0)) (s, x) (ex 0) - X.da 0 0 x) +
        (fderiv ℝ (fun z => A z (ex 1)) (s, x) (ex 1) - X.da 1 1 x)) 2 volume = 0 := by
      rw [eLpNorm_congr_ae (g := 0) ?_]
      · exact eLpNorm_zero
      filter_upwards [d] with x h1
      simp only [Pi.zero_apply]
      linear_combination h1
    rw [hdiv, add_zero]
    refine le_of_eq (congrArg (fun f => eLpNorm f 2 volume) (funext fun x => ?_))
    rw [← hsl s x, FEConfig.F]
    ring

end Flow

end Magnetic
