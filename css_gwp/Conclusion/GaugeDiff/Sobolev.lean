module

public import css_gwp.Caloric.ExtDefs
import css_gwp.Magnetic.MagneticInterpolation
import css_gwp.Magnetic.Analysis.SobolevH1
import css_gwp.Magnetic.Analysis.WeakDeriv
import css_gwp.Caloric.CoulombGauge
import css_gwp.Magnetic.Analysis.SobolevScalar.Mollify

/-!
# Sobolev estimates for differences of gauge functions

Helpers for Lemma 11.3: if `χ - χ'`, `∇(χ - χ')` and `∇²(χ - χ')` are small in `L²`, then
`χ - χ'` is small in `L^∞` and `∇(χ - χ')` is small in `L⁴`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- The `L²` norms of the difference of two gauge functions and of its first and second
derivatives. -/
@[expose] noncomputable def Gauge.hTwoDiff (g g' : Gauge) : ℝ≥0∞ :=
  eLpNorm (fun x => g.χ x - g'.χ x) 2 volume +
    ∑ k, eLpNorm (fun x => g.dχ k x - g'.dχ k x) 2 volume +
    ∑ j, ∑ k, eLpNorm (fun x => g.ddχ j k x - g'.ddχ j k x) 2 volume

private theorem gaugeAux_memLp {f : Plane → ℝ} {p : ℝ≥0∞} (hf : MemLp f p volume) :
    MemLp (fun x => (f x : ℂ)) p volume :=
  Complex.ofRealCLM.comp_memLp' hf

private theorem gaugeAux_weak {f g : Plane → ℝ} {v : Plane} (h : HasWeakDeriv univ v f g) :
    HasWeakDeriv univ v (fun x => (f x : ℂ)) (fun x => (g x : ℂ)) :=
  h.clm_comp Complex.ofRealCLM

/-- Sobolev embedding and Ladyzhenskaya for the difference of two gauge functions in `H²`:
`‖δχ‖_∞ + ‖∇δχ‖_4 ≤ C ‖δχ‖_{H²}`. -/
theorem Gauge.exists_hTwoDiff_bounds : ∃ C : ℝ≥0, ∀ g g' : Gauge,
    MemLp g.χ 2 volume → MemLp g'.χ 2 volume → (∀ k, MemLp (g.dχ k) 2 volume) →
    (∀ k, MemLp (g'.dχ k) 2 volume) →
    eLpNorm (fun x => g.χ x - g'.χ x) ⊤ volume ≤ C * g.hTwoDiff g' ∧
      ∀ k, eLpNorm (fun x => g.dχ k x - g'.dχ k x) 4 volume ≤ C * g.hTwoDiff g' := by
  obtain ⟨Ca, hCa⟩ := magnetic_agmon
  obtain ⟨Cl, hCl⟩ := ladyzhenskaya_H1
  refine ⟨2 * Ca + (2 * Cl + 1), fun g g' h h' hd hd' => ?_⟩
  set N := g.hTwoDiff g' with hN
  set δ : Plane → ℝ := fun x => g.χ x - g'.χ x with hδ
  set δd : Fin 2 → Plane → ℝ := fun k x => g.dχ k x - g'.dχ k x with hδd
  set δdd : Fin 2 → Fin 2 → Plane → ℝ := fun j k x => g.ddχ j k x - g'.ddχ j k x with hδdd
  have mδ : MemLp δ 2 volume := h.sub h'
  have mδd : ∀ k, MemLp (δd k) 2 volume := fun k => (hd k).sub (hd' k)
  have mδdd : ∀ j k, MemLp (δdd j k) 2 volume := fun j k => (g.memLp_dd j k).sub (g'.memLp_dd j k)
  have wd : ∀ k, HasWeakDeriv univ (e k) (fun x => (δ x : ℂ)) (fun x => (δd k x : ℂ)) :=
    fun k => gaugeAux_weak ((g.weak_d k).sub (g'.weak_d k))
  have wdd : ∀ j k, HasWeakDeriv univ (e j) (fun x => (δd k x : ℂ)) (fun x => (δdd j k x : ℂ)) :=
    fun j k => gaugeAux_weak ((g.weak_dd j k).sub (g'.weak_dd j k))
  have le0 : eLpNorm δ 2 volume ≤ N := le_self_add.trans le_self_add
  have le1 : ∀ k, eLpNorm (δd k) 2 volume ≤ N := fun k =>
    (Finset.single_le_sum (f := fun k => eLpNorm (δd k) 2 volume) (fun _ _ => zero_le)
      (Finset.mem_univ k)).trans (le_add_self.trans le_self_add)
  have le2 : ∀ j k, eLpNorm (δdd j k) 2 volume ≤ N := fun j k =>
    ((Finset.single_le_sum (f := fun k => eLpNorm (δdd j k) 2 volume) (fun _ _ => zero_le)
      (Finset.mem_univ k)).trans (Finset.single_le_sum
        (f := fun j => ∑ k, eLpNorm (δdd j k) 2 volume) (fun _ _ => zero_le)
        (Finset.mem_univ j))).trans le_add_self
  constructor
  · -- the sup norm
    set U : List (Fin 2) → Plane → ℂ := fun J => match J with
      | [] => fun x => (δ x : ℂ)
      | [k] => fun x => (δd k x : ℂ)
      | [j, k] => fun x => (δdd j k x : ℂ)
      | _ => fun _ => 0 with hU
    have hcov : ∀ (v : Plane) (f F : Plane → ℂ), HasWeakDeriv univ v f F →
        HasWeakCovD univ (0 : Plane → Plane →L[ℝ] ℝ) v f F := by
      intro v f F hf
      refine ⟨?_, ?_⟩
      · simpa using (locallyIntegrable_const (0 : ℂ) (μ := (volume : Measure Plane))
          ).locallyIntegrableOn univ
      · simpa using hf
    have hjet : IsCovJet (0 : Plane → Plane →L[ℝ] ℝ) 2 (fun x => (δ x : ℂ)) U := by
      refine ⟨rfl, fun j J hJ => ?_⟩
      match J, hJ with
      | [], _ => exact hcov _ _ _ (wd j)
      | [k], _ => exact hcov _ _ _ (wdd j k)
      | a :: b :: l, hJ => simp at hJ
    have j0 : jetNorm U 0 2 ≤ N := by
      simp only [jetNorm, Finset.univ_unique, List.ofFn_zero, Finset.sum_singleton, hU]
      rw [SobolevScalar.eLpNorm_complex_ofReal mδ.aestronglyMeasurable]
      exact le0
    have j1 : jetNorm U 1 2 ≤ 2 * N := by
      refine (Finset.sum_le_card_nsmul _ _ N fun J _ => ?_).trans (le_of_eq (by simp))
      simp only [List.ofFn_succ, List.ofFn_zero, hU]
      rw [SobolevScalar.eLpNorm_complex_ofReal (mδd _).aestronglyMeasurable]
      exact le1 _
    have j2 : jetNorm U 2 2 ≤ 4 * N := by
      refine (Finset.sum_le_card_nsmul _ _ N fun J _ => ?_).trans (le_of_eq (by simp))
      simp only [List.ofFn_succ, List.ofFn_zero, hU]
      rw [SobolevScalar.eLpNorm_complex_ofReal (mδdd _ _).aestronglyMeasurable]
      exact le2 _ _
    have hNt : N < ⊤ := by
      refine ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨mδ.eLpNorm_lt_top,
        ENNReal.sum_lt_top.2 fun k _ => (mδd k).eLpNorm_lt_top⟩,
        ENNReal.sum_lt_top.2 fun j _ => ENNReal.sum_lt_top.2 fun k _ => (mδdd j k).eLpNorm_lt_top⟩
    have hfin : ∀ n ≤ 2, jetNorm U n 2 < ⊤ := by
      intro n hn
      interval_cases n
      · exact j0.trans_lt hNt
      · exact j1.trans_lt (ENNReal.mul_lt_top (by simp) hNt)
      · exact j2.trans_lt (ENNReal.mul_lt_top (by simp) hNt)
    have hA : MemLpLoc (0 : Plane → Plane →L[ℝ] ℝ) 2 := fun K _ => MemLp.zero
    have hag := hCa 0 _ U hA ⟨hjet, hfin⟩
    rw [SobolevScalar.eLpNorm_complex_ofReal mδ.aestronglyMeasurable,
      SobolevScalar.eLpNorm_complex_ofReal mδ.aestronglyMeasurable] at hag
    have h4 : (4 * N) ^ (1 / 2 : ℝ) = 2 * N ^ (1 / 2 : ℝ) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      congr 1
      rw [show (4 : ℝ≥0∞) = 2 ^ (2 : ℝ) by norm_num, ← ENNReal.rpow_mul]
      norm_num
    have hNN : N ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) = N := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    calc eLpNorm δ ⊤ volume
        ≤ Ca * eLpNorm δ 2 volume ^ (1 / 2 : ℝ) * jetNorm U 2 2 ^ (1 / 2 : ℝ) := hag
      _ ≤ Ca * N ^ (1 / 2 : ℝ) * (4 * N) ^ (1 / 2 : ℝ) := by gcongr
      _ = ((2 * Ca : ℝ≥0) : ℝ≥0∞) * (N ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ)) := by
          rw [h4]
          push_cast
          ring
      _ = ((2 * Ca : ℝ≥0) : ℝ≥0∞) * N := by rw [hNN]
      _ ≤ _ := mul_le_mul_left (ENNReal.coe_le_coe.2 le_self_add) _
  · intro k
    have hlad := hCl (fun x => (δd k x : ℂ)) (fun j x => (δdd j k x : ℂ))
      (gaugeAux_memLp (mδd k)) (fun j => gaugeAux_memLp (mδdd j k))
      (fun j => hasWeakPartial_iff.2 (wdd j k))
    rw [SobolevScalar.eLpNorm_complex_ofReal (mδd k).aestronglyMeasurable,
      SobolevScalar.eLpNorm_complex_ofReal (mδd k).aestronglyMeasurable] at hlad
    have hsum : eLpNorm (fun x => ‖(δdd 0 k x : ℂ)‖ + ‖(δdd 1 k x : ℂ)‖) 2 volume ≤ 2 * N := by
      have e1 : (fun x => ‖(δdd 0 k x : ℂ)‖ + ‖(δdd 1 k x : ℂ)‖) =
          (fun x => ‖δdd 0 k x‖) + fun x => ‖δdd 1 k x‖ := by
        funext x
        simp
      rw [e1, two_mul]
      refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
      · rw [eLpNorm_norm _ (mδdd 0 k).aestronglyMeasurable]
        exact le2 0 k
      · rw [eLpNorm_norm _ (mδdd 1 k).aestronglyMeasurable]
        exact le2 1 k
    have hsq : eLpNorm (δd k) 4 volume ^ 2 ≤ (((2 * Cl + 1 : ℝ≥0) : ℝ≥0∞) * N) ^ 2 := by
      refine hlad.trans ?_
      refine (mul_le_mul' (mul_le_mul_right (le1 k) _) hsum).trans ?_
      have hc : (2 * Cl : ℝ≥0) ≤ (2 * Cl + 1) ^ 2 := by
        rw [sq]
        exact le_self_add.trans (le_mul_of_one_le_left' le_add_self)
      calc (Cl : ℝ≥0∞) * N * (2 * N) = ((2 * Cl : ℝ≥0) : ℝ≥0∞) * N ^ 2 := by
            push_cast
            ring
        _ ≤ (((2 * Cl + 1) ^ 2 : ℝ≥0) : ℝ≥0∞) * N ^ 2 := by
            gcongr
        _ = _ := by
            push_cast
            ring
    refine ((ENNReal.pow_le_pow_left_iff two_ne_zero).1 hsq).trans ?_
    exact mul_le_mul_left (ENNReal.coe_le_coe.2 le_add_self) _

end Magnetic
