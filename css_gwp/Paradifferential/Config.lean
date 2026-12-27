module

public import css_gwp.Paradifferential.Defs
public import css_gwp.Picard.Defs
import css_gwp.Picard.ExistsIterate.Basic
import css_gwp.Picard.PathHelmholtz.Slice
import css_gwp.Picard.Background.Jet
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Magnetic.Analysis.WeakDeriv.Basic

/-!
# Smooth configurations from classical functions

A smooth potential `a ∈ L⁴` with `∇a ∈ H^∞` and a smooth scalar field `φ` with `𝐃φ` and
`½(1 - |φ|²)` in `H^∞` are the fields of a smooth configuration (`exists_smoothConfig`). The weak
derivatives are the classical ones.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

namespace SmoothConfig

/-- A smooth function has its classical derivatives as weak derivatives. -/
theorem hasWeakDeriv_of_contDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : Plane → F} (hf : ContDiff ℝ ∞ f) (v : Plane) :
    HasWeakDeriv univ v f (fun x => fderiv ℝ f x v) :=
  hasWeakDeriv_of_contDiffOn (Ω := univ) isOpen_univ
    (hf.of_le (m := 1) (by exact_mod_cast le_top)).contDiffOn v

/-- The difference of two `H^∞` functions is in `H^∞`. -/
private theorem hinf_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Plane → F}
    (hf : Hinf f) (hg : Hinf g) : Hinf fun x => f x - g x :=
  (((hinfPath_space (T := 1) hf).sub (hinfPath_space hg)).slice one_pos) 0
    ⟨le_rfl, zero_le_one⟩

/-- An `H^∞` function is bounded. -/
private theorem hinf_bounded {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : Plane → F} (hf : Hinf f) : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M := by
  have hp : HinfPath 1 fun z : HPlane => f z.2 := hinfPath_space hf
  obtain ⟨M, hM⟩ := HinfPath.exists_norm_le one_pos hp
  exact ⟨M, fun x => hM (0, x) ⟨⟨le_rfl, zero_le_one⟩, mem_univ x⟩⟩

/-- A Lipschitz function in `L⁴(ℝ²)` is bounded. -/
private theorem bounded_of_lipschitz {f : Plane → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f)
    (h4 : MemLp f 4 volume) : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M := by
  have hint : Integrable fun x => ‖f x‖ ^ 4 :=
    h4.integrable_norm_pow (p := 4) (by norm_num)
  set I := ∫ x, ‖f x‖ ^ 4 with hI
  set c := volume.real (Metric.ball (0 : Plane) 1) with hc
  have hc0 : 0 < c := by
    refine ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' ?_
    exact measure_ball_lt_top.ne
  refine ⟨max 1 (64 * ((L : ℝ) + 1) ^ 2 * I / c), fun x => ?_⟩
  set m := ‖f x‖ with hm
  rcases le_or_gt m 1 with h1 | h1
  · exact h1.trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  have hm0 : 0 < m := one_pos.trans h1
  have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  set r := m / (2 * ((L : ℝ) + 1)) with hr
  have hr0 : 0 < r := by positivity
  have hlow : ∀ y ∈ Metric.ball x r, (m / 2) ^ 4 ≤ ‖f y‖ ^ 4 := by
    intro y hy
    refine pow_le_pow_left₀ (by positivity) ?_ 4
    have h2 : ‖f x - f y‖ ≤ (L : ℝ) * r := by
      rw [← dist_eq_norm]
      refine (hL.dist_le_mul x y).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
      rw [dist_comm]
      exact (Metric.mem_ball.1 hy).le
    have h3 : (L : ℝ) * r ≤ m / 2 := by
      have : (L : ℝ) * r ≤ ((L : ℝ) + 1) * r :=
        mul_le_mul_of_nonneg_right (by linarith) hr0.le
      refine this.trans_eq ?_
      rw [hr]
      field_simp
    have h4' := norm_sub_norm_le (f x) (f y)
    linarith only [h2, h3, h4', hm]
  have hvol : volume.real (Metric.ball x r) = r ^ 2 * c := by
    rw [hc, Measure.real, Measure.real, Measure.addHaar_ball_of_pos volume x hr0,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
  have h5 : (m / 2) ^ 4 * (r ^ 2 * c) ≤ I := by
    rw [← hvol]
    refine (setIntegral_ge_of_const_le_real measurableSet_ball measure_ball_lt_top.ne hlow
      hint.integrableOn).trans ?_
    exact setIntegral_le_integral hint (Eventually.of_forall fun y => by positivity)
  have h6 : (m / 2) ^ 4 * (r ^ 2 * c) = m ^ 6 * c / (64 * ((L : ℝ) + 1) ^ 2) := by
    rw [hr]
    field_simp
    ring
  rw [h6, div_le_iff₀ (by positivity)] at h5
  have h7 : m ≤ m ^ 6 := le_self_pow₀ h1.le (by norm_num)
  rw [le_div_iff₀ hc0]
  calc m * c ≤ m ^ 6 * c := mul_le_mul_of_nonneg_right h7 hc0.le
    _ ≤ I * (64 * ((L : ℝ) + 1) ^ 2) := h5
    _ = 64 * ((L : ℝ) + 1) ^ 2 * I := by ring

/-- A potential in `L⁴` whose gradient is in `H^∞` is bounded with all its derivatives. -/
private theorem cbPath_potential {a : Plane → ℝ} (ha : ContDiff ℝ ∞ a) (ha4 : MemLp a 4 volume)
    (hda : ∀ j, Hinf fun x => fderiv ℝ a x (e j)) : CbPath 1 fun z : HPlane => a z.2 := by
  refine cbPath_space ha fun n => ?_
  have hbd : ∀ J : List (Fin 2), ∃ M : ℝ, ∀ x, ‖iterD e J a x‖ ≤ M := by
    intro J
    rcases List.eq_nil_or_concat J with rfl | ⟨J', j, rfl⟩
    · choose B hB using fun j => hinf_bounded (hda j)
      have hD : ∀ x, ‖fderiv ℝ a x‖ ≤ ∑ j, max (B j) 0 := by
        intro x
        refine ContinuousLinearMap.opNorm_le_bound _
          (Finset.sum_nonneg fun _ _ => le_max_right _ _) fun v => ?_
        have hv : v = ∑ j, v j • e j := by
          ext i
          fin_cases i <;> simp [e, Fin.sum_univ_two]
        conv_lhs => rw [hv]
        rw [map_sum, Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [map_smul, norm_smul, mul_comm]
        exact mul_le_mul ((hB j x).trans (le_max_left _ _)) (PiLp.norm_apply_le v j)
          (norm_nonneg _) (le_max_right _ _)
      have h0 : 0 ≤ ∑ j, max (B j) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
      have hL : LipschitzWith (∑ j, max (B j) 0).toNNReal a := by
        refine lipschitzWith_of_nnNorm_fderiv_le (ha.differentiable (by simp)) fun x => ?_
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ h0]
        exact hD x
      exact bounded_of_lipschitz hL ha4
    · rw [List.concat_eq_append, iterD_append]
      exact hinf_bounded ((hda j).iterD J')
  refine ENNReal.sum_lt_top.2 fun J _ => ?_
  obtain ⟨M, hM⟩ := hbd (List.ofFn J)
  have hc : Continuous (iterD e (List.ofFn J) a) :=
    (contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ ha.contDiffOn e _)).continuous
  exact (memLp_top_of_bound (μ := volume) hc.aestronglyMeasurable M
    (Eventually.of_forall hM)).eLpNorm_lt_top

/-- The components of the connection `conn a`. -/
private theorem conn_apply_e (a : Fin 2 → Plane → ℝ) (x : Plane) (j : Fin 2) :
    conn a x (e j) = a j x := by
  fin_cases j <;> simp [conn, e, Fin.sum_univ_two]

/-- A covariant derivative of an `H^∞` function is in `H^∞`. -/
private theorem hinf_covD {a : Fin 2 → Plane → ℝ} (ha : ∀ k, CbPath 1 fun z : HPlane => a k z.2)
    {g : Plane → ℂ} (hg : Hinf g) (j : Fin 2) : Hinf (covD (conn a) (e j) g) := by
  have h1 : HinfPath 1 fun z : HPlane => a j z.2 • g z.2 :=
    CbPath.bilin_hinf (ContinuousLinearMap.lsmul ℝ ℝ) (ha j) (hinfPath_space hg)
  have h2 := (hinfPath_space (T := 1) (hg.dirD j)).sub (h1.clm (ContinuousLinearMap.mul ℝ ℂ
    Complex.I))
  have h3 := h2.slice one_pos 0 ⟨le_rfl, zero_le_one⟩
  have he : covD (conn a) (e j) g =
      fun x => fderiv ℝ g x (e j) - Complex.I * (a j x • g x) := by
    funext x
    rw [covD, conn_apply_e, Complex.real_smul, mul_assoc]
  rw [he]
  exact h3

/-- The last letter of a word acts first. -/
private theorem iterCovD_concat (A : Plane → Plane →L[ℝ] ℝ) (φ : Plane → ℂ) (J : List (Fin 2))
    (j : Fin 2) : iterCovD A e (J ++ [j]) φ = iterCovD A e J (covD A (e j) φ) := by
  induction J with
  | nil => rfl
  | cons i J ih => simp only [List.cons_append, iterCovD, ih]

end SmoothConfig

open SmoothConfig

/-- Smooth functions `a ∈ L⁴` with `∇a ∈ H^∞`, and `φ` with `𝐃φ, ½(1 - |φ|²) ∈ H^∞`, are the
potential and the scalar field of a smooth configuration `X ∈ 𝔈^∞`. -/
theorem exists_smoothConfig {a : Fin 2 → Plane → ℝ} {φ : Plane → ℂ} (ha : ∀ k, ContDiff ℝ ∞ (a k))
    (ha4 : ∀ k, MemLp (a k) 4 volume) (hda : ∀ j k, Hinf fun x => fderiv ℝ (a k) x (e j))
    (hφ : ContDiff ℝ ∞ φ) (hD : ∀ j, Hinf (covD (conn a) (e j) φ))
    (hq : Hinf fun x => (1 - ‖φ x‖ ^ 2) / 2) :
    ∃ X : FEConfig, X.a = a ∧ X.φ = φ ∧ IsSmoothConfig X := by
  have hcb : ∀ k, CbPath 1 fun z : HPlane => a k z.2 :=
    fun k => cbPath_potential (ha k) (ha4 k) fun j => hda j k
  have hconn : ContDiff ℝ ∞ (conn a) := contDiff_conn_of ha
  set F : Plane → ℝ := fun x => fderiv ℝ (a 1) x (e 0) - fderiv ℝ (a 0) x (e 1) with hFdef
  have hF : Hinf F := hinf_sub (hda 0 1) (hda 1 0)
  have hG : Hinf (gaussTension φ F) := hinf_sub hq hF
  have hcharge : MemLp (fun x => 1 - ‖φ x‖ ^ 2) 2 volume := by
    have h := (show MemLp (fun x => (1 - ‖φ x‖ ^ 2) / 2) 2 volume from hq.2 []).const_mul 2
    exact h.ae_eq (Eventually.of_forall fun x => by ring)
  have hGtop : MemLp (gaussTension φ F) ⊤ volume := by
    obtain ⟨M, hM⟩ := hinf_bounded hG
    exact memLp_top_of_bound hG.1.continuous.aestronglyMeasurable M (Eventually.of_forall hM)
  have hweakD : ∀ j : Fin 2, HasWeakCovD univ (conn a) (e j) φ (covD (conn a) (e j) φ) :=
    fun j => (isCovJet_of_contDiff hconn hφ 1).cons j [] (by simp)
  let X : FEConfig :=
    { a := a
      φ := φ
      da := fun j k x => fderiv ℝ (a k) x (e j)
      Dφ := fun j => covD (conn a) (e j) φ
      dG := fun j x => fderiv ℝ (gaussTension φ F) x (e j)
      weak_da := fun j k => hasWeakDeriv_of_contDiff (ha k) (e j)
      weak_Dφ := hweakD
      weak_dG := fun j => hasWeakDeriv_of_contDiff hG.1 (e j)
      memLp_a := ha4
      memLp_da := fun j k => (hda j k).2 []
      memLp_Dφ := fun j => (hD j).2 []
      memLp_charge := hcharge
      memLp_G := hGtop
      memLp_dG := fun j => (hG.dirD j).2 [] }
  refine ⟨X, rfl, rfl, ⟨⟨fun J => iterCovD (conn a) e J φ,
    fun N => isCovJet_of_contDiff hconn hφ N, fun J hJ => ?_⟩, ?_⟩⟩
  · rcases List.eq_nil_or_concat J with rfl | ⟨J', j, rfl⟩
    · exact absurd rfl hJ
    have h : ∀ K : List (Fin 2), Hinf (iterCovD (conn a) e K (covD (conn a) (e j) φ)) := by
      intro K
      induction K with
      | nil => exact hD j
      | cons i K ih => exact hinf_covD hcb ih i
    change MemLp (iterCovD (conn a) e (J'.concat j) φ) 2 volume
    rw [List.concat_eq_append, iterCovD_concat]
    exact (h J').2 []
  · refine ⟨fun J => iterD e J F, rfl, fun j J => ?_, fun J => hF.2 J⟩
    exact hasWeakDeriv_of_contDiff
      (contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ hF.1.contDiffOn e J))
      (e j)

end Magnetic
