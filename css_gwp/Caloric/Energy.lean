module

public import css_gwp.Caloric.Defs
import css_gwp.Magnetic.ExpGrowth
import css_gwp.Magnetic.Covariant.Iterated

/-!
# Finite-energy configurations and caloric flows: basic facts

## Main statements

* `FEConfig.memLp_F`, `FEConfig.memLp_G_two`: `F₁₂` and `G` of a finite-energy configuration are in
  `L²`.
* `IsCaloricFlow.expGrowth_covD`, `IsCaloricFlow.mono`: growth of `𝐃φ` and restriction in
  heat-time.
* `MemE.bounds`, `FEConfig.exists_memE`: the neighbourhoods `𝔈(S)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- The magnetic field of a finite-energy configuration is in `L²`. -/
theorem FEConfig.memLp_F (X : FEConfig) : MemLp X.F 2 volume :=
  (X.memLp_da 0 1).sub (X.memLp_da 1 0)

/-- The Gauss tension field of a finite-energy configuration is in `L²`. -/
theorem FEConfig.memLp_G_two (X : FEConfig) : MemLp X.G 2 volume := by
  have h : X.G = fun x => (2 : ℝ)⁻¹ * (1 - ‖X.φ x‖ ^ 2) - X.F x := by
    funext x
    simp only [FEConfig.G, gaussTension]
    ring
  rw [h]
  exact (X.memLp_charge.const_mul _).sub X.memLp_F

/-- `𝐃_j φ` satisfies the growth condition of the maximum principle. -/
theorem IsCaloricFlow.expGrowth_covD {S : ℝ} {X : FEConfig} {A : HPlane → HPlane →L[ℝ] ℝ}
    {φ : HPlane → ℂ} (h : IsCaloricFlow S X A φ) (j : Fin 2) :
    ExpGrowth S (covD A (ex j) φ) := by
  have hopen : IsOpen (slab S) := isOpen_Ioo.prod isOpen_univ
  have hc : ContinuousOn (covD A (ex j) φ) (slab S) :=
    (contDiffOn_covD hopen h.ym.smooth h.smooth (ex j)).continuousOn
  obtain ⟨M, hM, hb⟩ := h.bound_Dφ
  refine expGrowth_of_eLpNorm (p := 2) one_le_two
    (hc.aestronglyMeasurable hopen.measurableSet) ?_
  calc ∫⁻ s in Ioo 0 S, eLpNorm (fun x => covD A (ex j) φ (s, x)) 2 volume
      ≤ ∫⁻ _ in Ioo 0 S, M :=
        setLIntegral_mono measurable_const fun s hs => hb s hs j
    _ = M * volume (Ioo 0 S) := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top hM.lt_top measure_Ioo_lt_top

/-- Restriction to a shorter interval of heat-times. -/
theorem IsCaloricFlow.mono {S T : ℝ} {X : FEConfig} {A : HPlane → HPlane →L[ℝ] ℝ}
    {φ : HPlane → ℂ} (h : IsCaloricFlow S X A φ) (hT : T ≤ S) : IsCaloricFlow T X A φ := by
  have hI : Ioo 0 T ⊆ Ioo 0 S := Ioo_subset_Ioo_right hT
  have hs : slab T ⊆ slab S := prod_mono hI Subset.rfl
  exact
    { ym := ⟨h.ym.smooth.mono hs, fun z hz => h.ym.eq z (hs hz)⟩
      caloric := fun z hz => h.caloric z (hs hz)
      smooth := h.smooth.mono hs
      eq := fun z hz => h.eq z (hs hz)
      mag := ⟨h.mag.memLp.mono_measure (Measure.restrict_mono hs le_rfl), h.mag.trace⟩
      trace_a := h.trace_a
      trace_φ := h.trace_φ
      trace_Dφ := h.trace_Dφ
      bound_Dφ := by
        obtain ⟨M, hM, hb⟩ := h.bound_Dφ
        exact ⟨M, hM, fun s hs' => hb s (hI hs')⟩ }

/-- If `a² ≤ b²` in `[0, ∞]` with `b = ofReal t`, then `a ≤ ofReal t`. -/
private lemma le_ofReal_of_sq_le {a : ℝ≥0∞} {t : ℝ} (ht : 0 ≤ t)
    (h : a ^ 2 ≤ ENNReal.ofReal (t ^ 2)) : a ≤ ENNReal.ofReal t := by
  rw [ENNReal.ofReal_pow ht] at h
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h

/-- On `𝔈(S)` with `ε ≤ 1/2`: the bounds that are used in the estimates. -/
theorem MemE.bounds {ε lam S : ℝ} {X : FEConfig} (hε : ε ≤ 1 / 2) (hlam : 0 < lam) (hS : 0 < S)
    (h : MemE ε lam S X) :
    S < 1 ∧ eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) ∧
      (∀ j, eLpNorm (X.Dφ j) 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) ∧
      (∀ j, eLpNorm (X.dG j) 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) ∧
      eLpNorm (fun x => 1 - ‖X.φ x‖ ^ 2) 2 volume ≤
        ENNReal.ofReal (2 * lam ^ (-(1 / 2) : ℝ) * S ^ (-(1 / 2) : ℝ)) := by
  unfold MemE FEConfig.higgsEnergy at h
  have hεS : ε / S ≤ 1 / 2 / S := div_le_div_of_nonneg_right hε hS.le
  have h' := h.trans_le (ENNReal.ofReal_le_ofReal hεS)
  have hS1 : S < 1 := by
    have h1 : (1 : ℝ≥0∞) < ENNReal.ofReal (1 / 2 / S) :=
      lt_of_le_of_lt (le_self_add.trans le_self_add) h'
    rw [ENNReal.one_lt_ofReal, lt_div_iff₀ hS] at h1
    linarith
  have hsq : ∀ {c : ℝ}, 0 ≤ c → (c * S ^ (-(1 / 2) : ℝ)) ^ 2 = c ^ 2 / S := fun {c} _ => by
    rw [mul_pow, ← Real.rpow_natCast (S ^ (-(1 / 2) : ℝ)), ← Real.rpow_mul hS.le]
    norm_num [Real.rpow_neg_one, div_eq_mul_inv]
  have hsq1 : (S ^ (-(1 / 2) : ℝ)) ^ 2 = 1 / S := by simpa using hsq zero_le_one
  have h2 : ENNReal.ofReal (1 / 2 / S) * 2 = ENNReal.ofReal (1 / S) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  -- the energy and the `∇G` term
  have hE : (∑ j, eLpNorm (X.Dφ j) 2 volume ^ 2 + eLpNorm X.F 2 volume ^ 2 +
      ENNReal.ofReal (lam / 4) * eLpNorm (fun x => 1 - ‖X.φ x‖ ^ 2) 2 volume ^ 2) ≤
      ENNReal.ofReal (1 / S) := by
    rw [← h2]
    exact (ENNReal.div_le_iff two_ne_zero ENNReal.ofNat_ne_top).1
      ((le_add_self.trans le_self_add).trans h'.le)
  have hG : ∑ j, eLpNorm (X.dG j) 2 volume ^ 2 ≤ ENNReal.ofReal (1 / S) :=
    (le_add_self.trans h'.le).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by norm_num) hS.le))
  have ht : (0 : ℝ) ≤ S ^ (-(1 / 2) : ℝ) := (Real.rpow_pos_of_pos hS _).le
  refine ⟨hS1, ?_, fun j => ?_, fun j => ?_, ?_⟩
  · refine le_ofReal_of_sq_le ht ?_
    rw [hsq1]
    exact (le_add_self.trans le_self_add).trans hE
  · refine le_ofReal_of_sq_le ht ?_
    rw [hsq1]
    refine le_trans ?_ ((le_self_add.trans le_self_add).trans hE)
    exact Finset.single_le_sum (f := fun j => eLpNorm (X.Dφ j) 2 volume ^ 2)
      (fun _ _ => zero_le) (Finset.mem_univ j)
  · refine le_ofReal_of_sq_le ht ?_
    rw [hsq1]
    refine le_trans ?_ hG
    exact Finset.single_le_sum (f := fun j => eLpNorm (X.dG j) 2 volume ^ 2)
      (fun _ _ => zero_le) (Finset.mem_univ j)
  · have hl : (0 : ℝ) ≤ lam ^ (-(1 / 2) : ℝ) := (Real.rpow_pos_of_pos hlam _).le
    refine le_ofReal_of_sq_le (mul_nonneg (mul_nonneg zero_le_two hl) ht) ?_
    have hl2 : (lam ^ (-(1 / 2) : ℝ)) ^ 2 = lam⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
      norm_num [Real.rpow_neg_one]
    have h4 : ENNReal.ofReal (lam / 4) *
        ENNReal.ofReal ((2 * lam ^ (-(1 / 2) : ℝ) * S ^ (-(1 / 2) : ℝ)) ^ 2) =
        ENNReal.ofReal (1 / S) := by
      rw [← ENNReal.ofReal_mul (by positivity), mul_pow, mul_pow, hl2, hsq1]
      congr 1
      field_simp
      ring
    refine (ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal (lam / 4)) ?_
      ENNReal.ofReal_ne_top).1 ?_
    · rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      positivity
    rw [h4]
    exact le_add_self.trans hE

/-- The neighbourhoods `𝔈(S)` cover the space of finite-energy configurations. -/
theorem FEConfig.exists_memE (X : FEConfig) {ε : ℝ} (hε : 0 < ε) (lam : ℝ) :
    ∃ S₀ > 0, ∀ S, 0 < S → S ≤ S₀ → MemE ε lam S X := by
  have hfin : 1 + X.higgsEnergy lam + ∑ j, eLpNorm (X.dG j) 2 volume ^ 2 ≠ ⊤ := by
    have h1 : ∑ j, eLpNorm (X.Dφ j) 2 volume ^ 2 ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun j _ => ENNReal.pow_ne_top (X.memLp_Dφ j).eLpNorm_ne_top
    have h2 : eLpNorm X.F 2 volume ^ 2 ≠ ⊤ := ENNReal.pow_ne_top X.memLp_F.eLpNorm_ne_top
    have h3 : ENNReal.ofReal (lam / 4) *
        eLpNorm (fun x => 1 - ‖X.φ x‖ ^ 2) 2 volume ^ 2 ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.pow_ne_top X.memLp_charge.eLpNorm_ne_top)
    have h4 : ∑ j, eLpNorm (X.dG j) 2 volume ^ 2 ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun j _ => ENNReal.pow_ne_top (X.memLp_dG j).eLpNorm_ne_top
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ?_⟩, h4⟩
    exact ENNReal.div_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨h1, h2⟩, h3⟩)
      two_ne_zero
  obtain ⟨V, hV⟩ : ∃ V : ℝ≥0, (V : ℝ≥0∞) =
      1 + X.higgsEnergy lam + ∑ j, eLpNorm (X.dG j) 2 volume ^ 2 :=
    ⟨_, ENNReal.coe_toNNReal hfin⟩
  have hV1 : (0 : ℝ) < V + 1 := by positivity
  refine ⟨ε / (V + 1), div_pos hε hV1, fun S hS hle => ?_⟩
  have h1 : (V : ℝ) + 1 ≤ ε / S := by
    rw [le_div_iff₀ hV1] at hle
    rw [le_div_iff₀ hS, mul_comm]
    exact hle
  unfold MemE
  rw [← hV, ← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_lt_ofReal_iff (div_pos hε hS)).2 (by linarith)

end Magnetic
