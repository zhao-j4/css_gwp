module

public import css_gwp.Picard.Background.Jet
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Configurations.ConnSmooth
import css_gwp.Configurations.ScalarSmooth
import css_gwp.Magnetic.Covariant.IterD

/-!
# The background configuration is bounded with all derivatives

The smooth representative `(Å, φ̊)` of a configuration in `𝔈^∞` in Coulomb gauge is bounded with all
its derivatives (Propositions B.4, B.5), and `∇Å`, `𝐃φ̊`, `½(1 - |φ̊|²)`, `F̊₁₂` lie in `H^∞`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- Weak derivatives of a smooth function are its classical derivatives. -/
theorem ae_eq_iterD_of_weakJet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g : Plane → F} (hg : ContDiff ℝ ∞ g) {V : List (Fin 2) → Plane → F}
    (h0 : V [] =ᵐ[volume] g)
    (hw : ∀ j J, HasWeakDeriv univ (e j) (V J) (V (j :: J))) :
    ∀ J, V J =ᵐ[volume] iterD e J g := by
  intro J
  induction J with
  | nil => exact h0
  | cons j J ih =>
    have h1 : HasWeakDeriv univ (e j) (iterD e J g) (iterD e (j :: J) g) :=
      hasWeakDeriv_of_contDiffOn (Ω := univ) isOpen_univ
        ((contDiff_iterD hg J).of_le (m := 1) (by exact_mod_cast le_top)).contDiffOn (e j)
    have h2 := (hw j J).congr_ae (ae_restrict_of_ae ih) Filter.EventuallyEq.rfl
    have h3 := h2.ae_unique isOpen_univ h1
    rwa [Measure.restrict_univ] at h3

/-- A covariant jet of a smooth field with smooth connection consists of its classical covariant
derivatives. -/
theorem ae_eq_iterCovD_of_covJet {a : Fin 2 → Plane → ℝ} (ha : ∀ k, ContDiff ℝ ∞ (a k))
    {φ : Plane → ℂ} (hφ : ContDiff ℝ ∞ φ) {N : ℕ} {U : List (Fin 2) → Plane → ℂ}
    (hU : IsCovJet (conn a) N φ U) :
    ∀ J : List (Fin 2), J.length ≤ N → U J =ᵐ[volume] iterCovD (conn a) e J φ := by
  have hc : IsCovJet (conn a) N φ (fun J => iterCovD (conn a) e J φ) :=
    isCovJet_of_contDiff (contDiff_conn_of ha) hφ N
  intro J
  induction J with
  | nil => exact fun _ => Eventually.of_forall fun x => by rw [hU.nil]; rfl
  | cons j J ih =>
    intro hJ
    have hJ' : J.length < N := by simpa [Nat.succ_le_iff] using hJ
    have hi := ih hJ'.le
    have h1 := (hU.cons j J hJ').2
    have h2 := (hc.cons j J hJ').2
    have h3 := h1.congr_ae (ae_restrict_of_ae hi) Filter.EventuallyEq.rfl
    have h4 := h3.ae_unique isOpen_univ h2
    rw [Measure.restrict_univ] at h4
    filter_upwards [h4, hi] with x hx hx'
    rw [hx'] at hx
    exact add_right_cancel hx

namespace IsBackground

variable {X₀ : FEConfig}

/-- The weak derivatives of the background potential are the classical ones. -/
theorem da_ae (h : IsBackground X₀) (j k : Fin 2) :
    X₀.da j k =ᵐ[volume] fun x => fderiv ℝ (X₀.a k) x (e j) := by
  have h1 : HasWeakDeriv univ (e j) (X₀.a k) (fun x => fderiv ℝ (X₀.a k) x (e j)) :=
    hasWeakDeriv_of_contDiffOn (Ω := univ) isOpen_univ
      ((h.smooth_a k).of_le (m := 1) (by exact_mod_cast le_top)).contDiffOn (e j)
  have h2 := (X₀.weak_da j k).ae_unique isOpen_univ h1
  rwa [Measure.restrict_univ] at h2

/-- The magnetic field of the background is the classical curl of `Å`. -/
theorem F_ae (h : IsBackground X₀) : X₀.F =ᵐ[volume] curv (conn X₀.a) (e 0) (e 1) := by
  have hc : ∀ (k : Fin 2), (fun y => conn X₀.a y (e k)) = X₀.a k := by
    intro k
    funext y
    fin_cases k <;> simp [conn, e, Fin.sum_univ_two]
  filter_upwards [h.da_ae 0 1, h.da_ae 1 0] with x h1 h2
  simp only [FEConfig.F, curv, hc, h1, h2]

/-- `div Å = 0` everywhere. -/
theorem div_eq_zero (h : IsBackground X₀) (x : Plane) :
    ∑ k, fderiv ℝ (X₀.a k) x (e k) = 0 := by
  have hc : Continuous fun x => ∑ k, fderiv ℝ (X₀.a k) x (e k) :=
    continuous_finsetSum _ fun k _ =>
      ((h.smooth_a k).continuous_fderiv (by simp)).clm_apply continuous_const
  have hae : (fun x => ∑ k, fderiv ℝ (X₀.a k) x (e k)) =ᵐ[volume] fun _ => (0 : ℝ) := by
    filter_upwards [h.coulomb, h.da_ae 0 0, h.da_ae 1 1] with x h0 h1 h2
    rw [Fin.sum_univ_two, ← h1, ← h2, h0]
  exact congrFun ((hc.ae_eq_iff_eq volume continuous_const).1 hae) x

/-- `Å` is bounded with all derivatives, and `∇^{(n)} Å ∈ L²` for `n ≥ 1`. -/
theorem gradNorm_a (h : IsBackground X₀) :
    (∀ n k, gradNorm n ⊤ (X₀.a k) < ⊤) ∧ ∀ n, 1 ≤ n → ∀ k, gradNorm n 2 (X₀.a k) < ⊤ := by
  obtain ⟨a, ha, hae, h1, h2⟩ := conn_smooth h.smooth_config h.coulomb
  have he : a = X₀.a := by
    funext k
    exact (((ha k).continuous).ae_eq_iff_eq volume (h.smooth_a k).continuous).1 (hae k).symm
  subst he
  exact ⟨h1, h2⟩

/-- `φ̊` is bounded with all derivatives. -/
theorem gradNorm_φ (h : IsBackground X₀) (n : ℕ) : gradNorm n ⊤ X₀.φ < ⊤ := by
  obtain ⟨φ, hφ, hae, h1⟩ := scalar_smooth h.smooth_config h.coulomb
  have he : φ = X₀.φ :=
    ((hφ.continuous).ae_eq_iff_eq volume h.smooth_φ.continuous).1 hae.symm
  subst he
  exact h1 n

/-- `𝐃_J φ̊ ∈ L²` for every `J ≠ []`. -/
theorem memLp_iterCovD (h : IsBackground X₀) (J : List (Fin 2)) (hJ : J ≠ []) :
    MemLp (iterCovD (conn X₀.a) e J X₀.φ) 2 volume := by
  obtain ⟨U, hU, hU2⟩ := h.smooth_config.scalar
  exact (hU2 J hJ).ae_eq
    (ae_eq_iterCovD_of_covJet h.smooth_a h.smooth_φ (hU J.length) J le_rfl)

/-- `∂_J ½(1 - |φ̊|²) ∈ L²`. -/
theorem memLp_iterD_charge (h : IsBackground X₀) (J : List (Fin 2)) :
    MemLp (iterD e J fun x => (1 - ‖X₀.φ x‖ ^ 2) / 2) 2 volume := by
  have h0 : MemLp (fun x => (1 - ‖X₀.φ x‖ ^ 2) / 2) 2 volume := by
    have := X₀.memLp_charge.const_mul (1 / 2 : ℝ)
    exact this.ae_eq (Eventually.of_forall fun x => by ring)
  rcases eq_or_ne J [] with rfl | hJ
  · exact h0
  have hsm : ContDiff ℝ ∞ fun x => (1 - ‖X₀.φ x‖ ^ 2) / 2 :=
    (contDiff_const.sub (h.smooth_φ.norm_sq ℝ)).div_const 2
  obtain ⟨C, hC⟩ := eLpNorm_iterD_charge_le J.length
  set M : ℝ≥0∞ := ∑ n ∈ Finset.Icc 1 J.length,
    jetNorm (fun I => iterCovD (conn X₀.a) e I X₀.φ) n 2 with hM
  have hMtop : M ≠ ⊤ := by
    refine ENNReal.sum_ne_top.2 fun n hn => ENNReal.sum_ne_top.2 fun I _ => ?_
    refine (h.memLp_iterCovD (List.ofFn I) fun he => ?_).eLpNorm_ne_top
    have h1 := (Finset.mem_Icc.1 hn).1
    have h2 := congrArg List.length he
    rw [List.length_ofFn, List.length_nil] at h2
    omega
  have hStop : eLpNorm X₀.φ ⊤ volume ≠ ⊤ := by
    have := h.gradNorm_φ 0
    simpa [gradNorm] using this.ne
  have hle : ∀ I : List (Fin 2), 1 ≤ I.length → I.length ≤ J.length →
      eLpNorm (iterCovD (conn X₀.a) e I X₀.φ) 2 volume ≤ (M.toNNReal : ℝ≥0∞) := by
    intro I h1 h2
    rw [ENNReal.coe_toNNReal hMtop, hM]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le)
      (Finset.mem_Icc.2 ⟨h1, h2⟩))
    have := Finset.single_le_sum (f := fun K : Fin I.length → Fin 2 =>
        eLpNorm (iterCovD (conn X₀.a) e (List.ofFn K) X₀.φ) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ I.get)
    simpa [jetNorm, List.ofFn_get] using this
  have hb := hC X₀.a X₀.φ M.toNNReal (eLpNorm X₀.φ ⊤ volume).toNNReal h.smooth_a h.smooth_φ
    (ENNReal.coe_toNNReal hStop).ge hle J (List.length_pos_iff.2 hJ) le_rfl
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hb.trans_lt ENNReal.coe_lt_top)

/-- `∂_J F̊₁₂ ∈ L²`. -/
theorem memLp_iterD_curv (h : IsBackground X₀) (J : List (Fin 2)) :
    MemLp (iterD e J (curv (conn X₀.a) (e 0) (e 1))) 2 volume := by
  obtain ⟨V, hV0, hVw, hVm⟩ := h.smooth_config.mag
  have hsm : ContDiff ℝ ∞ (curv (conn X₀.a) (e 0) (e 1)) := by
    have hc : ∀ (k : Fin 2), ContDiff ℝ ∞ fun y => conn X₀.a y (e k) := fun k =>
      (contDiff_conn_of h.smooth_a).clm_apply contDiff_const
    exact (((hc 1).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).sub
      (((hc 0).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  have h0 : V [] =ᵐ[volume] curv (conn X₀.a) (e 0) (e 1) := by rw [hV0]; exact h.F_ae
  exact (hVm J).ae_eq (ae_eq_iterD_of_weakJet hsm h0 hVw J)

/-- The background configuration is bounded with all derivatives (Propositions B.4, B.5). -/
theorem bounded (h : IsBackground X₀) :
    (∀ n k, gradNorm n ⊤ (X₀.a k) < ⊤) ∧ (∀ n, 1 ≤ n → ∀ k, gradNorm n 2 (X₀.a k) < ⊤) ∧
      (∀ n, gradNorm n ⊤ X₀.φ < ⊤) ∧ (∀ x, ∑ k, fderiv ℝ (X₀.a k) x (e k) = 0) ∧
      (∀ J, J ≠ [] → MemLp (iterCovD (conn X₀.a) e J X₀.φ) 2 volume) ∧
      (∀ J, MemLp (iterD e J fun x => (1 - ‖X₀.φ x‖ ^ 2) / 2) 2 volume) ∧
      ∀ J, MemLp (iterD e J (curv (conn X₀.a) (e 0) (e 1))) 2 volume :=
  ⟨h.gradNorm_a.1, h.gradNorm_a.2, h.gradNorm_φ, h.div_eq_zero, h.memLp_iterCovD,
    h.memLp_iterD_charge, h.memLp_iterD_curv⟩

end IsBackground

end Magnetic
