module

public import css_gwp.Energy.Defs
public import css_gwp.Continuation.Defs
public import css_gwp.Conservation.Defs
import css_gwp.Energy.ControlBound
import css_gwp.Energy.Global.Pieces
import css_gwp.Energy.Envelope
import css_gwp.Energy.Shift
import css_gwp.Continuation.Global
import css_gwp.Paradifferential.Existence
import css_gwp.Gauge.Potentials.Decomp
import css_gwp.Conservation.Conservation
import css_gwp.Conservation.Conservation.Bounds

/-!
# Section 9: the control parameter bound (Proposition 4.3) and global regularity (Theorem 4.4)

A smooth solution of (CSS) on a short time interval is the restriction to heat-time `0` of a smooth
solution of (dP-CSS), to which `control_bound` applies. This proves the control parameter bound,
which was the only hypothesis of `global_regularity`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {lam T : ℝ} {A : HConn} {φ : HPlane → ℂ} {X : ℝ → FEConfig}

/-- The Gauss tension field of the time slice of a smooth solution is the classical one. -/
private theorem control_G_ae_eq (h : IsSmoothSolution lam T A φ X) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (X t).G =ᵐ[volume] slG A φ t := by
  have h1A : ContDiffOn ℝ 1 A (Icc 0 T ×ˢ univ) := h.smooth_A.of_le (WithTop.coe_le_coe.2 le_top)
  filter_upwards [FEConfig.ae_eq_F_slice h1A ht (h.slice_a t ht)] with x hx
  rw [FEConfig.G, slG, gaussTension, gaussTension, hx, h.slice_φ t ht]
  rfl

/-- The weak derivatives of the Gauss tension field are transported. -/
private theorem control_dG_ae_eq (h : IsSmoothSolution lam T A φ X) {t : ℝ} (ht : t ∈ Icc 0 T)
    (j : Fin 2) : (X t).dG j =ᵐ[volume] (X 0).dG j := by
  have h1 : HasWeakDeriv univ (e j) (X t).G ((X t).dG j) := (X t).weak_dG j
  have h2 : HasWeakDeriv univ (e j) (X 0).G ((X 0).dG j) := (X 0).weak_dG j
  have h3 := h2.congr_ae (f' := (X t).G) (g' := (X 0).dG j)
    (by rw [Measure.restrict_univ]; exact (h.gauss_eq t ht).symm) EventuallyEq.rfl
  have h4 := h1.ae_unique isOpen_univ h3
  rwa [Measure.restrict_univ] at h4

/-- `‖𝐃φ(t)‖²_{L²} ≤ 2 E_AH`. -/
private theorem control_covD_le (h : IsSmoothSolution lam T A φ X) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∑ j, eLpNorm (covD (sliceA A t) (e j) (sl φ t)) 2 volume ^ 2 ≤
      2 * (X t).higgsEnergy lam := by
  have h1φ : ContDiffOn ℝ 1 φ (Icc 0 T ×ˢ univ) := h.smooth_φ.of_le (WithTop.coe_le_coe.2 le_top)
  have he : ∀ j, eLpNorm (covD (sliceA A t) (e j) (sl φ t)) 2 volume =
      eLpNorm ((X t).Dφ j) 2 volume := fun j =>
    (eLpNorm_congr_ae
      (FEConfig.ae_eq_Dφ_slice h1φ ht (h.slice_a t ht) (h.slice_φ t ht) j)).symm
  simp only [he]
  rw [FEConfig.higgsEnergy, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top, add_assoc]
  exact le_self_add

/-- Data with `gaussSize ≤ M` and `E_AH ≤ E` lie in `𝔈(S)` if `2 (1 + E + 4M²) ≤ 1/(2S)`. -/
private theorem control_memE {M E S : ℝ} (h : IsSmoothSolution lam T A φ X) (hlam : 0 < lam)
    (hM : 0 ≤ M) (hE : 0 ≤ E) (hS : S = 1 / (4 * (1 + E + 4 * M ^ 2)))
    (hG : gaussSize (X 0) ≤ ENNReal.ofReal M)
    (hH : (X 0).higgsEnergy lam ≤ ENNReal.ofReal E) {t : ℝ} (ht : t ∈ Icc 0 T) :
    MemE (1 / 2) lam S (X t) := by
  have hdG : ∀ j, eLpNorm ((X t).dG j) 2 volume ≤ ENNReal.ofReal M := fun j => by
    rw [eLpNorm_congr_ae (control_dG_ae_eq h ht j)]
    refine le_trans ?_ hG
    exact le_trans (Finset.single_le_sum (f := fun j => eLpNorm ((X 0).dG j) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ j)) le_add_self
  have hsum : ∑ j, eLpNorm ((X t).dG j) 2 volume ^ 2 ≤ ENNReal.ofReal (2 * M ^ 2) := by
    refine (Finset.sum_le_sum fun j _ => pow_le_pow_left' (hdG j) 2).trans_eq ?_
    rw [Fin.sum_univ_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_pow hM,
      ENNReal.ofReal_ofNat, two_mul]
  have hen : (X t).higgsEnergy lam ≤ ENNReal.ofReal E :=
    (energy_conservation hlam.le h t ht).trans_le hH
  unfold MemE
  refine (add_le_add (add_le_add le_rfl hen) hsum).trans_lt ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hE,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hpos : (0 : ℝ) < 1 + E + 4 * M ^ 2 := by positivity
  have he : 1 / 2 / S = 2 * (1 + E + 4 * M ^ 2) := by
    rw [hS]
    field_simp
    ring
  rw [he]
  refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
  nlinarith [sq_nonneg M]

/-- **Proposition 4.3** (`prop:control`), the control parameter bound for smooth solutions of (CSS)
in any gauge, on intervals of length at most `T_*(‖G‖_{L^∞ ∩ H¹}, E_AH)`. -/
theorem control_parameter_bound {lam : ℝ} (hlam : 0 < lam) :
    ∃ Ts : ℝ → ℝ → ℝ, (∀ M E, 0 < Ts M E) ∧
      ∀ (M E T : ℝ) (A : HConn) (φ : HPlane → ℂ) (X : ℝ → FEConfig),
        IsSmoothSolution lam T A φ X → gaussSize (X 0) ≤ ENNReal.ofReal M →
        (X 0).higgsEnergy lam ≤ ENNReal.ofReal E →
        ∀ s ∈ Icc 0 T, ∀ t ∈ Icc s T, t - s ≤ Ts M E →
          ∫⁻ r in Ioo s t, controlAt A φ r ≤ 2 := by
  set Sf : ℝ → ℝ → ℝ := fun M E => 1 / (4 * (1 + max E 0 + 4 * max M 0 ^ 2)) with hSf
  have hSpos : ∀ M E, 0 < Sf M E := fun M E => by
    have : 0 ≤ max E 0 := le_max_right _ _
    simp only [hSf]
    positivity
  choose Ts hTs hctl using fun M E : ℝ =>
    control_bound hlam (ε := 1) one_pos (hSpos M E) (max M 0)
  refine ⟨Ts, hTs, fun M E T A φ X h hG hH s hs t ht hst => ?_⟩
  rcases ht.1.eq_or_lt with rfl | hlt
  · simp
  set M' := max M 0 with hM'
  set E' := max E 0 with hE'
  set S := Sf M E with hSd
  have hM0 : 0 ≤ M' := le_max_right _ _
  have hE0 : 0 ≤ E' := le_max_right _ _
  have hS : 0 < S := hSpos M E
  have hG' : gaussSize (X 0) ≤ ENNReal.ofReal M' :=
    hG.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hH' : (X 0).higgsEnergy lam ≤ ENNReal.ofReal E' :=
    hH.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hh : 0 < t - s := sub_pos.2 hlt
  have hsT : s + (t - s) ≤ T := by
    rw [add_sub_cancel]
    exact ht.2
  have hsh := h.shift hs.1 hh hsT
  have hmem : MemE (1 / 2) lam S (X (s + 0)) := by
    refine control_memE h hlam hM0 hE0 rfl hG' hH' ?_
    rw [add_zero]
    exact hs
  obtain ⟨A', φ', X', hsol, heq⟩ := exists_smooth_dP hlam.le hh hS hsh hmem
  have h0 := hsol.isSmoothSolution_zero hh hS
  -- the two solutions have the same slices
  have hφ : ∀ r ∈ Icc 0 (t - s), dslice φ' r 0 = sl φ (s + r) := fun r hr =>
    funext fun x => (heq (r, x) ⟨hr, mem_univ x⟩).2
  have hA : ∀ r ∈ Icc 0 (t - s), sliceA (A'.atS 0) r = sliceA A (s + r) := fun r hr => by
    funext x
    unfold sliceA
    rw [(heq (r, x) ⟨hr, mem_univ x⟩).1]
  have hgauss : ∀ r ∈ Icc 0 (t - s), (X' r 0).G =ᵐ[volume] slG A φ (s + r) := fun r hr => by
    refine (control_G_ae_eq h0 hr).trans (Eventually.of_forall fun x => ?_)
    have e1 : sl (fun w => φ' (0, w)) r = sl φ (s + r) := hφ r hr
    unfold slG
    rw [hA r hr, e1]
  -- the control parameter bound at heat-time `0`
  have hsr : ∀ r ∈ Icc 0 (t - s), s + r ∈ Icc 0 T := fun r hr =>
    ⟨add_nonneg hs.1 hr.1, (add_le_add le_rfl hr.2).trans hsT⟩
  have hG0 : eLpNorm (X' 0 0).G ⊤ volume ≤ ENNReal.ofReal M' := by
    have h00 : (0 : ℝ) ∈ Icc 0 (t - s) := ⟨le_rfl, hh.le⟩
    have h1 : (X' 0 0).G =ᵐ[volume] (X 0).G := by
      refine ((hgauss 0 h00).trans (control_G_ae_eq h (hsr 0 h00)).symm).trans ?_
      exact h.gauss_eq _ (hsr 0 h00)
    rw [eLpNorm_congr_ae h1]
    exact (le_self_add.trans le_self_add).trans hG'
  have hint := hctl M E (t - s) A' φ' X' hh hst hsol hG0 0 ⟨le_rfl, hS.le⟩
  have hinv : 1 + 2 * ENNReal.ofReal E' ≤ ENNReal.ofReal S⁻¹ := by
    have e1 : S⁻¹ = 4 * (1 + E' + 4 * M' ^ 2) := by
      rw [hSd]
      simp only [hSf, one_div, inv_inv, ← hM', ← hE']
    rw [e1, ← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_add zero_le_one (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg M']
  have hpt : ∀ r ∈ Ioo 0 (t - s), controlAt A φ (s + r) ≤ 2 * cSharp S X' φ' r 0 := by
    intro r hr
    have hr' := Ioo_subset_Icc_self hr
    have hD : ∑ j, eLpNorm (covD (sliceA A (s + r)) (e j) (sl φ (s + r))) 2 volume ^ 2 ≤
        2 * ENNReal.ofReal E' :=
      (control_covD_le h (hsr r hr')).trans (mul_le_mul' le_rfl
        ((energy_conservation hlam.le h _ (hsr r hr')).trans_le hH'))
    unfold controlAt controlParam cSharp
    rw [eLpNorm_congr_ae (hgauss r hr'), hφ r hr', two_mul]
    change 1 + eLpNorm (slG A φ (s + r)) ⊤ volume +
      ∑ j, eLpNorm (covD (sliceA A (s + r)) (e j) (sl φ (s + r))) 2 volume ^ 2 +
      eLpNorm (sl φ (s + r)) ⊤ volume ^ 2 ≤ _
    set a := eLpNorm (slG A φ (s + r)) ⊤ volume
    set b := eLpNorm (sl φ (s + r)) ⊤ volume ^ 2
    calc _ ≤ 1 + a + 2 * ENNReal.ofReal E' + b := add_le_add (add_le_add le_rfl hD) le_rfl
      _ = a + b + (1 + 2 * ENNReal.ofReal E') := by ring
      _ ≤ a + b + ENNReal.ofReal S⁻¹ := add_le_add le_rfl hinv
      _ ≤ _ := le_self_add
  have htr := global_setLIntegral_translate (fun r => controlAt A φ r) s (t - s)
  rw [add_sub_cancel] at htr
  rw [← htr]
  refine (setLIntegral_mono' measurableSet_Ioo hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  exact (mul_le_mul' le_rfl (hint.trans_eq ENNReal.ofReal_one)).trans_eq (mul_one _)

/-- **Theorem 4.4** (`thm:global-1`), global regularity of smooth solutions, without the hypothesis
`hcontrol` of `global_regularity`. -/
theorem global_regularity_smooth {lam : ℝ} (hlam : 0 < lam) :
    ∃ (K : ℕ → ℝ) (κ : ℕ → ℝ → ℝ → ℝ), ∀ X : FEConfig, IsSmoothConfig X → X.IsCoulomb →
      ∃ (a : Pot) (φ : HPlane → ℂ) (Y : ℝ → FEConfig),
        (∀ T > 0, IsSmoothSolution lam T (dtConn a) φ Y) ∧ (Y 0).Equiv X ∧
        ∀ (N : ℕ) (M E : ℝ), 1 ≤ N → gaussSize X ≤ ENNReal.ofReal M →
          X.higgsEnergy lam ≤ ENNReal.ofReal E → ∀ t : ℝ, 0 ≤ t →
            energyAt N (dtConn a) φ t ≤
              K N * energyAt N (dtConn a) φ 0 * Real.exp (κ N M E * t) :=
  global_regularity (control_parameter_bound hlam)

end Magnetic
