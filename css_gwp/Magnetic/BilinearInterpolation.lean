module

public import css_gwp.Magnetic.Defs
import css_gwp.Magnetic.Analysis.MagneticJet
import css_gwp.Magnetic.Analysis.MagneticJet.Tools
import css_gwp.Magnetic.Analysis.SobolevScalar
import css_gwp.Magnetic.Analysis.WeakDeriv.Product

/-!
# Bilinear interpolation on a heat-time slice

Paper, §2.4: the abstract bilinear interpolation inequality
`‖s^{1/2} U V‖₂ ≤ C (‖s^{1/2} 𝖣U‖₂ ‖V‖₂ + ‖U‖₂ ‖s^{1/2} 𝖣V‖₂)`.
The proof applies the `W^{1,1}(ℝ²) ⊂ L²` Sobolev inequality to `|U| |V|`, using the diamagnetic
inequality and the product rule.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- The `L²` norm of a product in `L¹` is bounded by the `W^{1,1}` Sobolev inequality applied to
`|U| |V|`, when all covariant derivatives are square integrable. -/
private lemma bilinear_finite : ∃ C : ℝ≥0, ∀ (A B : Plane → Plane →L[ℝ] ℝ)
    (U V : Plane → ℂ) (DU DV : Fin 2 → Plane → ℂ), MemLp U 2 volume → MemLp V 2 volume →
    (∀ j, HasWeakCovD univ A (e j) U (DU j)) → (∀ j, HasWeakCovD univ B (e j) V (DV j)) →
    (∀ j, MemLp (DU j) 2 volume) → (∀ j, MemLp (DV j) 2 volume) →
    eLpNorm (fun x => U x * V x) 2 volume ≤
      C * ((∑ j, eLpNorm (DU j) 2 volume) * eLpNorm V 2 volume +
        eLpNorm U 2 volume * ∑ j, eLpNorm (DV j) 2 volume) := by
  obtain ⟨C, hC⟩ := sobolev_scalar_W11
  refine ⟨C, fun A B U V DU DV hU hV hDU hDV mDU mDV => ?_⟩
  obtain ⟨g, hg, hgle, hgm⟩ := exists_weakDeriv_norm hDU
  obtain ⟨h, hh, hhle, hhm⟩ := exists_weakDeriv_norm hDV
  have hgL : ∀ j, MemLp (g j) 2 volume := fun j =>
    (mDU j).of_le (hgm j) (Eventually.of_forall (hgle j))
  have hhL : ∀ j, MemLp (h j) 2 volume := fun j =>
    (mDV j).of_le (hhm j) (Eventually.of_forall (hhle j))
  have hUn : MemLp (fun x => ‖U x‖) 2 volume := hU.norm
  have hVn : MemLp (fun x => ‖V x‖) 2 volume := hV.norm
  have hint : ∀ {a b : Plane → ℝ}, MemLp a 2 volume → MemLp b 2 volume →
      Integrable (fun x => a x * b x) := fun ha hb => ha.integrable_mul hb
  have hloc : ∀ {a b : Plane → ℝ}, MemLp a 2 volume → MemLp b 2 volume →
      LocallyIntegrableOn (fun x => ‖a x‖ * ‖b x‖) univ := fun ha hb =>
    (hint ha.norm hb.norm).locallyIntegrable.locallyIntegrableOn _
  have hw : ∀ j, HasWeakDeriv univ (e j) (fun x => ‖U x‖ * ‖V x‖)
      (fun x => g j x * ‖V x‖ + ‖U x‖ * h j x) := fun j => by
    have := HasWeakDeriv.bilin (ContinuousLinearMap.mul ℝ ℝ) isOpen_univ (hg j) (hh j)
      (hloc hUn hVn) (hloc (hgL j) hVn) (hloc hUn (hhL j))
    simpa only [ContinuousLinearMap.mul_apply'] using this
  have key := hC _ _ (hint hUn hVn) hw fun j => (hint (hgL j) hVn).add (hint hUn (hhL j))
  have hnorm : eLpNorm (fun x => ‖U x‖ * ‖V x‖) 2 volume
      = eLpNorm (fun x => U x * V x) 2 volume :=
    eLpNorm_congr_norm_ae (hint hUn hVn).aestronglyMeasurable
      (hU.aestronglyMeasurable.mul hV.aestronglyMeasurable)
      (Eventually.of_forall fun x => by simp)
  rw [hnorm] at key
  refine key.trans (mul_le_mul_right ?_ _)
  have hH : ∀ {a b : Plane → ℝ}, AEStronglyMeasurable a volume → AEStronglyMeasurable b volume →
      eLpNorm (fun x => a x * b x) 1 volume ≤ eLpNorm a 2 volume * eLpNorm b 2 volume := by
    intro a b ha hb
    have := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) ha hb
    simpa only [Pi.smul_def', smul_eq_mul, Pi.mul_def] using this
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (eLpNorm_add_le le_rfl).trans (add_le_add ?_ ?_)
  · refine (hH (hgm j) hVn.aestronglyMeasurable).trans ?_
    rw [eLpNorm_norm _ hV.aestronglyMeasurable]
    exact mul_le_mul_left (eLpNorm_mono_ae (hgm j) (Eventually.of_forall (hgle j))) _
  · refine (hH hUn.aestronglyMeasurable (hhm j)).trans ?_
    rw [eLpNorm_norm _ hU.aestronglyMeasurable]
    exact mul_le_mul_right (eLpNorm_mono_ae (hhm j) (Eventually.of_forall (hhle j))) _

/-- **Abstract bilinear interpolation** (paper, §2.4) on a fixed heat-time slice. The two
connections are independent, which covers every choice of `𝖣 ∈ {∇, 𝐃}` in each factor. -/
theorem bilinear_interpolation : ∃ C : ℝ≥0, ∀ (s : ℝ) (A B : Plane → Plane →L[ℝ] ℝ)
    (U V : Plane → ℂ) (DU DV : Fin 2 → Plane → ℂ), 0 < s → MemLp U 2 volume → MemLp V 2 volume →
    (∀ j, HasWeakCovD univ A (e j) U (DU j)) → (∀ j, HasWeakCovD univ B (e j) V (DV j)) →
    eLpNorm (fun x => (s ^ (1 / 2 : ℝ) : ℝ) * (U x * V x)) 2 volume ≤
      C * ((∑ j, eLpNorm (fun x => (s ^ (1 / 2 : ℝ) : ℝ) * DU j x) 2 volume) * eLpNorm V 2 volume +
        eLpNorm U 2 volume * ∑ j, eLpNorm (fun x => (s ^ (1 / 2 : ℝ) : ℝ) * DV j x) 2 volume) := by
  obtain ⟨C, hC⟩ := bilinear_finite
  refine ⟨max C 1, fun s A B U V DU DV hs hU hV hDU hDV => ?_⟩
  set c : ℝ := s ^ (1 / 2 : ℝ) with hc
  have hc0 : (c : ℂ) ≠ 0 := by
    have : 0 < c := Real.rpow_pos_of_pos hs _
    exact_mod_cast this.ne'
  have hsmul : ∀ f : Plane → ℂ,
      eLpNorm (fun x => (c : ℂ) * f x) 2 volume = ‖(c : ℂ)‖ₑ * eLpNorm f 2 volume := fun f =>
    eLpNorm_const_smul (c : ℂ) f 2 volume
  simp only [hsmul]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  set a := ∑ j, eLpNorm (DU j) 2 volume with ha
  set b := ∑ j, eLpNorm (DV j) 2 volume with hb
  rw [show ‖(c : ℂ)‖ₑ * a * eLpNorm V 2 volume + eLpNorm U 2 volume * (‖(c : ℂ)‖ₑ * b)
      = ‖(c : ℂ)‖ₑ * (a * eLpNorm V 2 volume + eLpNorm U 2 volume * b) by ring, mul_left_comm]
  refine mul_le_mul_right ?_ _
  have hC1 : ((max C 1 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    simp
  have htop : ∀ t : ℝ≥0∞, t = ⊤ → ∀ u : ℝ≥0∞, u ≤ ((max C 1 : ℝ≥0) : ℝ≥0∞) * t := by
    intro t ht u
    rw [ht, ENNReal.mul_top hC1]
    exact le_top
  have hzero : ∀ f g : Plane → ℂ, AEStronglyMeasurable f volume → eLpNorm f 2 volume = 0 →
      eLpNorm (fun x => f x * g x) 2 volume = 0 ∧ eLpNorm (fun x => g x * f x) 2 volume = 0 := by
    intro f g hf h0
    have h0' := (eLpNorm_eq_zero_iff two_ne_zero).1 h0
    constructor
    · rw [eLpNorm_congr_ae (g := fun _ => (0 : ℂ))
        (h0'.mono fun x hx => by simp [hx])]
      simp
    · rw [eLpNorm_congr_ae (g := fun _ => (0 : ℂ))
        (h0'.mono fun x hx => by simp [hx])]
      simp
  by_cases hVz : eLpNorm V 2 volume = 0
  · rw [(hzero V U hV.aestronglyMeasurable hVz).2]
    exact zero_le
  by_cases hUz : eLpNorm U 2 volume = 0
  · rw [(hzero U V hU.aestronglyMeasurable hUz).1]
    exact zero_le
  by_cases haf : a = ⊤
  · refine htop _ ?_ _
    rw [haf, ENNReal.top_mul hVz, top_add]
  by_cases hbf : b = ⊤
  · refine htop _ ?_ _
    rw [hbf, ENNReal.mul_top hUz, add_top]
  have hfin : ∀ (D : Fin 2 → Plane → ℂ), (∑ j, eLpNorm (D j) 2 volume) ≠ ⊤ →
      ∀ j, MemLp (D j) 2 volume := fun D hD j =>
    memLp_of_eLpNorm_lt_top' two_ne_zero (ENNReal.sum_lt_top.1 hD.lt_top j (Finset.mem_univ j))
  refine (hC A B U V DU DV hU hV hDU hDV (hfin DU haf) (hfin DV hbf)).trans ?_
  exact mul_le_mul_left (by exact_mod_cast le_max_left C 1) _

end Magnetic
