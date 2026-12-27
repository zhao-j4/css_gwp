module

public import css_gwp.Picard.Contraction
import css_gwp.Picard.ConnBounds
import css_gwp.Picard.Background.Bound
import css_gwp.Picard.Iterates.Energy
import css_gwp.Picard.PathHelmholtz
import css_gwp.Picard.Contraction.Basic
import css_gwp.Picard.ExistsIterate.Potential
import css_gwp.Configurations.ConnSmooth.Sobolev
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Paradifferential.Config

/-!
# Contraction of the Picard iteration for data in Coulomb gauge (Proposition C.9)

The magnetic potentials of the data and of all Picard iterates are bounded pointwise in terms of the
covariant energy of the data, when the data are in Coulomb gauge. Hence the time of contraction
depends only on that energy.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

namespace CoulombContraction

variable {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ} {T : ℝ}

/-- A bounded square integrable function belongs to `L⁴`. -/
private theorem memLp_four {f : Plane → ℝ} (hf : MemLp f 2 volume) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) :
    MemLp f 4 volume := by
  refine (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 ?_
  have h1 : eLpNorm (fun x => ‖f x‖ ^ (2 : ℝ)) 2 volume = eLpNorm f 4 volume ^ (2 : ℝ) := by
    rw [eLpNorm_norm_rpow f hf.aestronglyMeasurable (by norm_num)]
    congr 2
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    norm_num
  have h : eLpNorm f 4 volume ^ 2 ≤ ENNReal.ofReal B * eLpNorm f 2 volume := by
    rw [← ENNReal.rpow_two, ← h1]
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (hf.aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_) 2
    rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
  have h2 : eLpNorm f 4 volume ^ 2 < ⊤ :=
    h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)
  exact (ENNReal.pow_lt_top_iff.1 h2).resolve_right two_ne_zero

/-- A datum in Coulomb gauge is itself a background configuration. -/
private theorem exists_datum_background (hX₀ : IsBackground X₀) (hI : IsAffineDatum X₀ aI φI)
    (hdiv : ∀ x, ∑ j, fderiv ℝ (aI j) x (e j) = 0) :
    ∃ X : FEConfig, IsBackground X ∧ X.a = aI ∧ X.φ = φI := by
  have hp := IsAffinePath.datum (T := 1) hI
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨-, -, hcharge, -, -, hD, -, hJ⟩ := hp.fields one_pos hX₀
  have has : ∀ k, ContDiff ℝ ∞ (aI k) := hI.contDiff_a hX₀
  have hφs : ContDiff ℝ ∞ φI := hI.contDiff_φ hX₀
  have hgs : ContDiff ℝ ∞ (gaussI aI φI) := (hI.hinf_gaussI hX₀).1
  have hconn : ContDiff ℝ ∞ (conn aI) := contDiff_conn_of has
  have hmema : ∀ k, MemLp (aI k) 4 volume := by
    intro k
    have hv := hinfPath_space (T := 1) (hI.a k)
    obtain ⟨B, hB⟩ := hv.exists_norm_le one_pos
    have h1 := memLp_four ((hI.a k).2 []) fun x => hB (0, x) ⟨h0, mem_univ x⟩
    refine (h1.add (X₀.memLp_a k)).ae_eq (Eventually.of_forall fun x => ?_)
    simp [iterD]
  have hmemda : ∀ j k : Fin 2, MemLp (fun x => fderiv ℝ (aI k) x (e j)) 2 volume := by
    intro j k
    refine (((hI.a k).2 [j]).add (X₀.memLp_da j k)).ae_eq ?_
    filter_upwards [hX₀.da_ae j k] with x hx
    have h1 : DifferentiableAt ℝ (aI k) x := (has k).differentiable (by simp) x
    have h2 : DifferentiableAt ℝ (X₀.a k) x := (hX₀.smooth_a k).differentiable (by simp) x
    have e1 : iterD e [j] (fun x => aI k x - X₀.a k x) x =
        fderiv ℝ (fun x => aI k x - X₀.a k x) x (e j) := rfl
    rw [Pi.add_apply, hx, e1, fderiv_fun_sub h1 h2]
    exact sub_add_cancel _ _
  have hG : gaussTension φI (fun x => fderiv ℝ (aI 1) x (e 0) - fderiv ℝ (aI 0) x (e 1)) =
      gaussI aI φI := by
    funext x
    simp only [gaussI, gaussTension, curv_conn_eq aI]
  have hweakD : ∀ j : Fin 2, HasWeakCovD univ (conn aI) (e j) φI
      (fun x => covD (conn aI) (e j) φI x) := by
    intro j
    exact (isCovJet_of_contDiff hconn hφs 1).cons j [] (by simp)
  let X : FEConfig :=
    { a := aI
      φ := φI
      da := fun j k x => fderiv ℝ (aI k) x (e j)
      Dφ := fun j x => covD (conn aI) (e j) φI x
      dG := fun j x => fderiv ℝ (gaussI aI φI) x (e j)
      weak_da := fun j k => SmoothConfig.hasWeakDeriv_of_contDiff (has k) (e j)
      weak_Dφ := hweakD
      weak_dG := fun j => by rw [hG]; exact SmoothConfig.hasWeakDeriv_of_contDiff hgs (e j)
      memLp_a := hmema
      memLp_da := hmemda
      memLp_Dφ := fun j => by
        refine (((hD j).slice one_pos 0 h0).2 []).ae_eq (Eventually.of_forall fun x => ?_)
        have hc : conn aI x (e j) = aI j x := by
          fin_cases j <;> simp [conn, e, Fin.sum_univ_two]
        change _ = covD (conn aI) (e j) φI x
        rw [covD, hc]
        rfl
      memLp_charge := by
        refine ((hcharge.slice one_pos 0 h0).2 [] |>.const_mul 2).ae_eq
          (Eventually.of_forall fun x => ?_)
        change 2 * ((1 - ‖φI x‖ ^ 2) / 2) = _
        ring
      memLp_G := by
        rw [hG]
        have hg := hinfPath_space (T := 1) (hI.hinf_gaussI hX₀)
        obtain ⟨B, hB⟩ := hg.exists_norm_le one_pos
        exact memLp_top_of_bound hgs.continuous.aestronglyMeasurable B
          (Eventually.of_forall fun x => hB (0, x) ⟨h0, mem_univ x⟩)
      memLp_dG := fun j => (hI.hinf_gaussI hX₀).2 [j] }
  refine ⟨X, ⟨?_, ?_, has, hφs⟩, rfl, rfl⟩
  · refine ⟨⟨fun J => iterCovD (conn aI) e J φI,
      fun N => isCovJet_of_contDiff hconn hφs N, fun J hJne => ?_⟩, ?_⟩
    · obtain ⟨U, hU, -, hUs⟩ := hJ J hJne
      have e1 : iterCovD (conn aI) e J φI = fun x => U (0, x) := funext (hUs 0 h0)
      change MemLp (iterCovD (conn aI) e J φI) 2 volume
      rw [e1]
      exact (hU.slice one_pos 0 h0).2 []
    · have hF : X.F = fun x => fderiv ℝ (aI 1) x (e 0) - fderiv ℝ (aI 0) x (e 1) := rfl
      have hFc : X.F = fun x => (1 - ‖φI x‖ ^ 2) / 2 - gaussI aI φI x := by
        funext x
        have := congrFun hG x
        simp only [gaussTension] at this
        rw [hF, ← this]
        ring
      have hFs : ContDiff ℝ ∞ X.F := by
        rw [hFc]
        exact (hI.contDiff_charge hX₀).sub hgs
      refine ⟨fun J => iterD e J X.F, rfl, fun j J => ?_, fun J => ?_⟩
      · have h : ContDiff ℝ ∞ (iterD e J X.F) :=
          contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ hFs.contDiffOn e J)
        exact SmoothConfig.hasWeakDeriv_of_contDiff h (e j)
      · have hc := hinfPath_space (T := 1) (hI.hinf_gaussI hX₀)
        have hρ : HinfPath 1 fun z : HPlane => (1 - ‖φI z.2‖ ^ 2) / 2 := hcharge
        have h := ((hρ.sub hc).slice one_pos 0 h0).2 J
        rw [hFc]
        exact h
  · refine Eventually.of_forall fun x => ?_
    have h := hdiv x
    rw [Fin.sum_univ_two] at h
    exact h

/-- The data in Coulomb gauge: `‖a‖_{L⁴}` and `‖∇ⁿ a‖_{L²}`, `1 ≤ n ≤ 3`, and `‖a‖_{L^∞}` are
bounded in terms of the covariant energy. -/
private theorem data_bounds : ∃ B M : ℝ≥0 → ℝ≥0, ∀ (K : ℝ≥0) (X : FEConfig), IsBackground X →
    covEnergy 3 (conn X.a) X.φ ≤ K →
    ∑ k, ∑ n ∈ Finset.Icc 1 3, gradNorm n 2 (X.a k) ≤ B K ∧ ∀ k x, |X.a k x| ≤ M K := by
  obtain ⟨Cb, hCb⟩ := background_bound 3 (by norm_num)
  obtain ⟨C4, hC4⟩ := eLpNorm_four_le_of_weak
  obtain ⟨Ct, hCt⟩ := eLpNorm_top_le_of_weak
  refine ⟨Cb, fun K => Ct * (Cb K + 2 * (C4 * (Cb K + 2 * Cb K))), fun K X h hcov => ?_⟩
  have hb := hCb K X h hcov
  have hk : ∀ k, eLpNorm (X.a k) 4 volume + ∑ n ∈ Finset.Icc 1 (3 + 1), gradNorm n 2 (X.a k) ≤
      Cb K := fun k => le_trans (Finset.single_le_sum
    (f := fun k => eLpNorm (X.a k) 4 volume + ∑ n ∈ Finset.Icc 1 (3 + 1), gradNorm n 2 (X.a k))
    (fun _ _ => zero_le) (Finset.mem_univ k)) hb
  have hg : ∀ k, ∀ n ∈ Finset.Icc 1 (3 + 1), gradNorm n 2 (X.a k) ≤ Cb K := fun k n hn =>
    (Finset.single_le_sum (f := fun n => gradNorm n 2 (X.a k)) (fun _ _ => zero_le) hn).trans
      (le_add_self.trans (hk k))
  refine ⟨?_, fun k x => ?_⟩
  · refine le_trans (Finset.sum_le_sum fun k _ => ?_) hb
    exact (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc le_rfl (by norm_num))).trans
      le_add_self
  have hs : ∀ L : List (Fin 2), ContDiff ℝ ∞ (iterD e L (X.a k)) := fun L =>
    contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ (h.smooth_a k).contDiffOn e L)
  have hL2 : ∀ L : List (Fin 2), L.length ∈ Finset.Icc 1 (3 + 1) →
      eLpNorm (iterD e L (X.a k)) 2 volume ≤ Cb K := fun L hL =>
    (Iterates.le_gradNorm_of_length rfl _ _).trans (hg k _ hL)
  have hm : ∀ L : List (Fin 2), L.length ∈ Finset.Icc 1 (3 + 1) →
      MemLp (iterD e L (X.a k)) 2 volume := fun L hL =>
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 ((hL2 L hL).trans_lt ENNReal.coe_lt_top)
  have h4 : ∀ j : Fin 2, MemLp (iterD e [j] (X.a k)) 4 volume ∧
      eLpNorm (iterD e [j] (X.a k)) 4 volume ≤ (C4 * (Cb K + 2 * Cb K) : ℝ≥0) := by
    intro j
    have h1 := hC4 (iterD e [j] (X.a k)) (fun l => iterD e [l, j] (X.a k))
      (hm [j] (by simp)) (fun l => hm [l, j] (by simp))
      (fun l => SmoothConfig.hasWeakDeriv_of_contDiff (hs [j]) (e l))
    refine ⟨h1.1, h1.2.trans ?_⟩
    rw [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_ofNat]
    refine mul_le_mul' le_rfl (add_le_add (hL2 [j] (by simp)) ?_)
    rw [Fin.sum_univ_two, two_mul]
    exact add_le_add (hL2 [0, j] (by simp)) (hL2 [1, j] (by simp))
  have htop := hCt (X.a k) (fun j => iterD e [j] (X.a k)) (X.memLp_a k) (fun j => (h4 j).1)
    (fun j => SmoothConfig.hasWeakDeriv_of_contDiff (h.smooth_a k) (e j))
  have htop' : eLpNorm (X.a k) ⊤ volume ≤
      ENNReal.ofReal (Ct * (Cb K + 2 * (C4 * (Cb K + 2 * Cb K))) : ℝ≥0) := by
    rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_mul 2,
      ENNReal.coe_ofNat]
    refine htop.trans (mul_le_mul' le_rfl (add_le_add (le_self_add.trans (hk k)) ?_))
    rw [Fin.sum_univ_two, two_mul]
    exact add_le_add (h4 0).2 (h4 1).2
  exact Contraction.norm_le_of_top (h.smooth_a k).continuous (NNReal.coe_nonneg _) htop' x

/-- An affine path for one background is an affine path for the datum. -/
private theorem isAffinePath_change (hI : IsAffineDatum X₀ aI φI) {X : FEConfig} (ha : X.a = aI)
    (hφ : X.φ = φI) {b : Pot} {χ : HPlane → ℂ} (h : IsAffinePath T X₀ b χ) :
    IsAffinePath T X b χ where
  a k := by
    rw [ha]
    exact ((h.a k).sub (hinfPath_space (T := T) (hI.a k))).congr fun z _ => by ring
  φ := by
    rw [hφ]
    exact (h.φ.sub (hinfPath_space (T := T) hI.φ)).congr fun z _ => by ring

/-- One step of the iteration does not depend on the background: the datum itself can be taken as
background. -/
private theorem step_change {lam : ℝ} {c cdf ccf : Pot} {η φ : HPlane → ℂ}
    (h : IterationStep lam T X₀ aI φI c η cdf ccf φ) {X : FEConfig} (hX : IsBackground X)
    (ha : X.a = aI) (hφ : X.φ = φI) : IterationStep lam T X aI φI c η cdf ccf φ where
  back := hX
  datum := by
    subst ha hφ
    exact Iterates.datum_self
  path := isAffinePath_change h.datum ha hφ h.path
  prev := h.prev
  iterate := h.iterate
  path_hat := isAffinePath_change h.datum ha hφ h.path_hat
  path_cf := h.path_cf

/-- The potentials of the data and of all Picard iterates are bounded in terms of `E`. -/
private theorem iterate_pointwise (lam : ℝ) : ∃ T₁ : ℝ → ℝ, (∀ E, 0 < T₁ E) ∧ ∃ K : ℝ → ℝ≥0,
    ∀ (E T : ℝ) (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ), 0 < E → T ≤ T₁ E →
      IsBackground X₀ → IsAffineDatum X₀ aI φI →
      (∀ x, ∑ j, fderiv ℝ (aI j) x (e j) = 0) → covEnergy 3 (conn aI) φI ≤ ENNReal.ofReal E →
      (∀ k x, |aI k x| ≤ K E) ∧ ∀ (a : Pot) (φ : HPlane → ℂ),
        IsPicardIterate lam T E X₀ aI φI a φ → ∀ t ∈ Icc 0 T, ∀ k x, |a k (t, x)| ≤ K E := by
  obtain ⟨B, M, hBM⟩ := data_bounds
  obtain ⟨Tt, hTt, Ct, hCt⟩ := iterate_conn_top 3 le_rfl lam
  obtain ⟨Tb, hTb, Cb, hCb⟩ := iterate_conn_bot lam
  obtain ⟨Cs, hCs⟩ := norm_le_hNorm_two
  set H : ℝ≥0 → ℝ≥0 := fun K => Cb + (Ct * (1 + B K) + B K) with hH
  refine ⟨fun E => min (Tt E) (Tb E), fun E => lt_min (hTt E) (hTb E),
    fun E => M E.toNNReal + Cs * H E.toNNReal, ?_⟩
  intro E T X₀ aI φI hE hT hX₀ hI hdiv hcov
  obtain ⟨X, hX, hXa, hXφ⟩ := exists_datum_background hX₀ hI hdiv
  have hcovX : covEnergy 3 (conn X.a) X.φ ≤ (E.toNNReal : ℝ≥0∞) := by
    rw [hXa, hXφ]
    exact hcov
  obtain ⟨hgrad, hsup⟩ := hBM _ X hX hcovX
  rw [hXa] at hgrad hsup
  have h1 : ∀ k x, |aI k x| ≤ (M E.toNNReal + Cs * H E.toNNReal : ℝ≥0) := fun k x =>
    (hsup k x).trans (NNReal.coe_le_coe.2 le_self_add)
  refine ⟨h1, fun a φ hit t ht k x => ?_⟩
  rcases hit with ⟨h0a, -⟩ | ⟨c, cdf, ccf, η, hstep, rfl, hen⟩
  · rw [h0a]
    exact h1 k x
  have hstepX := step_change hstep hX hXa hXφ
  have htop := (hCt E T X aI φI c cdf ccf η φ hE (hT.trans (min_le_left _ _)) hstepX hcov
    hen).1 t ht
  have hbot := hCb E T X aI φI c cdf ccf η φ hE (hT.trans (min_le_right _ _)) hstepX hcov hen t ht
  simp only [hXa, sub_self] at hbot
  have hz : eLpNorm (fun _ : Plane => (0 : ℝ)) 2 volume = 0 := eLpNorm_zero
  simp only [hz, Finset.sum_const_zero, add_zero, mul_one] at hbot
  have has : ContDiff ℝ ∞ ((hat cdf ccf).at t k) :=
    contDiff_slice_closed (hstep.path_hat.contDiffOn_a_closed hstep.back k) ht
  have haI : ContDiff ℝ ∞ (aI k) := hI.contDiff_a hX₀ k
  set f : Plane → ℝ := fun y => (hat cdf ccf).at t k y - aI k y with hf
  have hf2 : hNorm 2 f ≤ (H E.toNNReal : ℝ≥0∞) := by
    have e1 : hNorm 2 f = gradNorm 0 2 f + ∑ n ∈ Finset.Icc 1 2, gradNorm n 2 f := by
      rw [hNorm, Finset.sum_range_succ', add_comm, Finset.sum_range_succ,
        Finset.sum_range_one, Finset.sum_Icc_succ_top (by norm_num), Finset.Icc_self,
        Finset.sum_singleton]
    have h0 : gradNorm 0 2 f ≤ (Cb : ℝ≥0∞) := by
      rw [AffineBounds.gradNorm_zero_eq]
      exact (Finset.single_le_sum (f := fun k => eLpNorm
        (fun y => (hat cdf ccf).at t k y - aI k y) 2 volume) (fun _ _ => zero_le)
        (Finset.mem_univ k)).trans hbot
    have h2 : ∑ n ∈ Finset.Icc 1 2, gradNorm n 2 f ≤
        ∑ n ∈ Finset.Icc 1 3, gradNorm n 2 ((hat cdf ccf).at t k) +
          ∑ n ∈ Finset.Icc 1 3, gradNorm n 2 (aI k) := by
      rw [← Finset.sum_add_distrib]
      refine (Finset.sum_le_sum fun n _ => ?_).trans
        (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc le_rfl (by norm_num)))
      exact AffineBounds.gradNorm_sub_le has haI n one_le_two
    have h3 : ∑ n ∈ Finset.Icc 1 3, gradNorm n 2 (aI k) ≤ (B E.toNNReal : ℝ≥0∞) :=
      (Finset.single_le_sum (f := fun k => ∑ n ∈ Finset.Icc 1 3, gradNorm n 2 (aI k))
        (fun _ _ => zero_le) (Finset.mem_univ k)).trans hgrad
    have h4 : ∑ n ∈ Finset.Icc 1 3, gradNorm n 2 ((hat cdf ccf).at t k) ≤
        (Ct * (1 + B E.toNNReal) : ℝ≥0) := by
      refine (Finset.single_le_sum
        (f := fun k => ∑ n ∈ Finset.Icc 1 3, gradNorm n 2 ((hat cdf ccf).at t k))
        (fun _ _ => zero_le) (Finset.mem_univ k)).trans (htop.trans ?_)
      rw [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_one]
      exact mul_le_mul' le_rfl (add_le_add le_rfl hgrad)
    rw [e1]
    refine (add_le_add h0 (h2.trans (add_le_add h4 h3))).trans_eq ?_
    simp only [hH, ENNReal.coe_add]
  have hpt := (hCs f (has.sub haI) (hf2.trans_lt ENNReal.coe_lt_top) x).trans
    (mul_le_mul' le_rfl hf2)
  rw [← ENNReal.coe_mul, eNorm_le_coe, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs] at hpt
  have e2 : (hat cdf ccf) k (t, x) = aI k x + f x := by
    simp only [hf, Pot.at]
    ring
  rw [e2, NNReal.coe_add]
  exact (abs_add_le _ _).trans (add_le_add (hsup k x) hpt)

end CoulombContraction

open CoulombContraction

/-- Proposition C.9, for data in Coulomb gauge and configurations which are Picard iterates. The
time `T` depends only on `E`, because the potentials are then bounded in terms of `E`. -/
theorem iterate_contract (lam : ℝ) : ∃ T₀ : ℝ → ℝ, (∀ E, 0 < T₀ E) ∧
    ∀ (E T : ℝ) (D : ℝ≥0∞) (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ)
      (a adf acf b bdf bcf : Pot) (φ ψ χ θ : HPlane → ℂ), 0 < E → T ≤ T₀ E →
      (∀ x, ∑ j, fderiv ℝ (aI j) x (e j) = 0) →
      IsPicardIterate lam T E X₀ aI φI a φ → IsPicardIterate lam T E X₀ aI φI b χ →
      IterationStep lam T X₀ aI φI a φ adf acf ψ → IterationStep lam T X₀ aI φI b χ bdf bcf θ →
      SolvesPrev T a φ → SolvesPrev T b χ → covEnergy 3 (conn aI) φI ≤ ENNReal.ofReal E →
      (∀ t ∈ Icc 0 T, magEnergy 3 (a.at t) (sl φ t) ≤ ENNReal.ofReal (2 * E)) →
      (∀ t ∈ Icc 0 T, magEnergy 3 (b.at t) (sl χ t) ≤ ENNReal.ofReal (2 * E)) →
      (∀ t ∈ Icc 0 T, affDist a b φ χ t ≤ D) →
      ∀ t ∈ Icc 0 T, affDist (hat adf acf) (hat bdf bcf) ψ θ t ≤ D / 2 := by
  obtain ⟨T₁, hT₁, K, hK⟩ := iterate_pointwise lam
  obtain ⟨T₂, hT₂, h2⟩ := iterate_contract_of_bound lam
  refine ⟨fun E => min (T₁ E) (T₂ E (K E)), fun E => lt_min (hT₁ E) (hT₂ E (K E)), ?_⟩
  intro E T D X₀ aI φI a adf acf b bdf bcf φ ψ χ θ hE hT hdiv hPa hPb h h' hV hV' hcov hm hm' hab
  obtain ⟨hI, hit⟩ := hK E T X₀ aI φI hE (hT.trans (min_le_left _ _)) h.back h.datum hdiv hcov
  exact h2 E T (K E) D X₀ aI φI a adf acf b bdf bcf φ ψ χ θ hE (hT.trans (min_le_right _ _)) h h'
    hV hV' hcov hm hm' hI (fun t ht k x => ⟨hit a φ hPa t ht k x, hit b χ hPb t ht k x⟩) hab

end Magnetic
