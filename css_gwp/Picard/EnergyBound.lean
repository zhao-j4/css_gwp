module

public import css_gwp.Picard.Growth
import css_gwp.Picard.Fields

/-!
# The uniform a priori bound of the magnetic energy (Appendix C, Proposition C.3, (C.8))

A continuity argument based on the growth estimate `magEnergy_growth`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

open Growth

private theorem magEnergy_mono {M N : ℕ} (h : M ≤ N) (a : Fin 2 → Plane → ℝ) (φ : Plane → ℂ) :
    magEnergy M a φ ≤ magEnergy N a φ :=
  add_le_add le_rfl (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right h))

private theorem covEnergy_mono {M N : ℕ} (h : M ≤ N) (a : Plane → Plane →L[ℝ] ℝ)
    (φ : Plane → ℂ) : covEnergy M a φ ≤ covEnergy N a φ :=
  add_le_add (add_le_add le_rfl (Finset.sum_le_sum_of_subset
      (Finset.range_mono (Nat.add_le_add_right h 1))))
    (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right h))

/-- At `t = 0` an iterate is the initial data, also on the degenerate interval `T = 0`. -/
private theorem init_zero {lam T : ℝ} (hT : 0 ≤ T) {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ}
    {φI : Plane → ℂ} {a adf acf : Pot} {φ ψ : HPlane → ℂ}
    (h : IterationStep lam T X₀ aI φI a φ adf acf ψ) :
    (hat adf acf).at 0 = aI ∧ sl ψ 0 = φI := by
  refine ⟨funext fun k => ?_, funext h.iterate.init_ψ⟩
  have h0 : ∀ x : Plane, ((0, x) : HPlane) ∈ Icc 0 T ×ˢ (univ : Set Plane) := fun x =>
    ⟨⟨le_rfl, hT⟩, mem_univ x⟩
  have hc : Continuous fun x : Plane => hat adf acf k (0, x) := by
    have h1 : Continuous fun x : Plane => hat adf acf k (0, x) - X₀.a k x :=
      (h.path_hat.a k).1.continuousOn.comp_continuous
        (continuous_const.prodMk continuous_id) h0
    have h2 := h1.add (h.back.smooth_a k).continuous
    simpa only [Pi.add_def, sub_add_cancel] using h2
  refine (hc.ae_eq_iff_eq volume (h.datum.contDiff_a h.back k).continuous).1 ?_
  exact (h.iterate.init_a.add k).symm

/-- **Proposition C.3, (C.8)**: the magnetic energy bound. If the covariant energy of order `N ≥ 3`
of the data is at most `E` and the magnetic energy of order `N` of the previous iterate is at most
`2E` on `[0, T]`, `T ≤ T₀(E)`, then so is the energy of the next iterate. -/
theorem iterate_energy (N : ℕ) (hN : 3 ≤ N) (lam : ℝ) : ∃ T₀ : ℝ → ℝ, (∀ E, 0 < T₀ E) ∧
    ∀ (E T : ℝ) (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ) (a adf acf : Pot)
      (φ ψ : HPlane → ℂ), 0 < E → T ≤ T₀ E → IterationStep lam T X₀ aI φI a φ adf acf ψ →
      covEnergy N (conn aI) φI ≤ ENNReal.ofReal E →
      (∀ t ∈ Icc 0 T, magEnergy N (a.at t) (sl φ t) ≤ ENNReal.ofReal (2 * E)) →
      ∀ t ∈ Icc 0 T, magEnergy N ((hat adf acf).at t) (sl ψ t) ≤ ENNReal.ofReal (2 * E) := by
  obtain ⟨C, hC⟩ := magEnergy_growth N hN lam
  refine ⟨fun E => 1 / (10 * ((C E : ℝ) + 1)), fun E => by positivity,
    fun E T X₀ aI φI a adf acf φ ψ hE hTT h hcov hprev t ht => ?_⟩
  set b := hat adf acf with hb
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  have hinit : magEnergy N (b.at 0) (sl ψ 0) ≤ ENNReal.ofReal E := by
    obtain ⟨e1, e2⟩ := init_zero hT0 h
    rw [e1, e2]
    exact (magEnergy_le_covEnergy N aI (h.datum.contDiff_φ h.back).continuous).trans hcov
  have hE2 : ENNReal.ofReal E ≤ ENNReal.ofReal (2 * E) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  rcases hT0.eq_or_lt with hT | hT
  · have ht0 : t = 0 := le_antisymm (hT ▸ ht.2) ht.1
    rw [ht0]
    exact hinit.trans hE2
  have hpb : IsAffinePath T X₀ b ψ := h.path_hat
  set y : ℝ → ℝ := en b ψ N with hy
  have hyc : ContinuousOn y (Icc 0 T) := continuousOn_en hT h.back hpb N
  have hyeq : ∀ s ∈ Icc 0 T, magEnergy N (b.at s) (sl ψ s) = ENNReal.ofReal (y s) :=
    fun s hs => magEnergy_eq hT h.back hpb N hs
  have hy0 : y 0 ≤ E := by
    have := hinit
    rwa [hyeq 0 ⟨le_rfl, hT0⟩, ENNReal.ofReal_le_ofReal_iff hE.le] at this
  -- the energy stays below `7E/4`
  have key : ∀ s ∈ Icc 0 T, y s < 7 / 4 * E := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s, hs, hsy⟩ := hcon
    set S : Set ℝ := Icc 0 T ∩ y ⁻¹' Ici (7 / 4 * E) with hS
    have hScl : IsClosed S := hyc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hSne : S.Nonempty := ⟨s, hs, hsy⟩
    have hSbd : BddBelow S := ⟨0, fun u hu => hu.1.1⟩
    set t1 := sInf S with ht1
    have hmem : t1 ∈ S := hScl.csInf_mem hSne hSbd
    have ht1I : t1 ∈ Icc 0 T := hmem.1
    have ht1y : 7 / 4 * E ≤ y t1 := hmem.2
    have ht1pos : 0 < t1 := by
      refine ht1I.1.lt_of_ne fun h0 => ?_
      rw [← h0] at ht1y
      linarith
    have hbelow : ∀ u ∈ Icc 0 t1, y u ≤ 7 / 4 * E := by
      have hlt : ∀ u ∈ Ico 0 t1, y u ≤ 7 / 4 * E := by
        intro u hu
        by_contra hlt
        have huS : u ∈ S := ⟨⟨hu.1, hu.2.le.trans ht1I.2⟩, (not_le.1 hlt).le⟩
        exact absurd (csInf_le hSbd huS) (not_le.2 hu.2)
      intro u hu
      have hcl : closure (Ico 0 t1) = Icc 0 t1 := closure_Ico ht1pos.ne
      have hcont : ContinuousOn y (closure (Ico 0 t1)) := by
        rw [hcl]
        exact hyc.mono (Icc_subset_Icc_right ht1I.2)
      exact le_on_closure hlt hcont continuousOn_const (hcl.symm ▸ hu)
    have hsub : Icc 0 t1 ⊆ Icc 0 T := Icc_subset_Icc_right ht1I.2
    have hbnew : ∀ u ∈ Icc 0 t1, magEnergy N (b.at u) (sl ψ u) ≤ ENNReal.ofReal (2 * E) := by
      intro u hu
      rw [hyeq u (hsub hu)]
      exact ENNReal.ofReal_le_ofReal ((hbelow u hu).trans (by linarith))
    have hgrow := hC E t1 X₀ aI φI a adf acf φ ψ hE ht1pos (h.mono ht1I.2)
      ((covEnergy_mono hN _ _).trans hcov)
      (fun u hu => (magEnergy_mono hN _ _).trans (hprev u (hsub hu)))
      (fun u hu => (magEnergy_mono hN _ _).trans (hbnew u hu)) t1 ⟨ht1pos.le, le_rfl⟩
    have hint : ∫⁻ u in Ioo 0 t1, (magEnergy N (b.at u) (sl ψ u) +
        magEnergy N (a.at u) (sl φ u) + covEnergy N (conn aI) φI) ≤
          ENNReal.ofReal (5 * E * t1) := by
      have hle : ∀ u ∈ Ioo 0 t1, magEnergy N (b.at u) (sl ψ u) +
          magEnergy N (a.at u) (sl φ u) + covEnergy N (conn aI) φI ≤ ENNReal.ofReal (5 * E) := by
        intro u hu
        have huI := Ioo_subset_Icc_self hu
        refine (add_le_add (add_le_add (hbnew u huI) (hprev u (hsub huI))) hcov).trans
          (le_of_eq ?_)
        rw [← ENNReal.ofReal_add (by linarith) (by linarith),
          ← ENNReal.ofReal_add (by linarith) hE.le]
        congr 1
        ring
      refine (setLIntegral_mono' measurableSet_Ioo hle).trans (le_of_eq ?_)
      rw [setLIntegral_const, Real.volume_Ioo, sub_zero,
        ← ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ 5 * E)]
    have htot := hgrow.trans (add_le_add hcov (mul_le_mul' le_rfl hint))
    have hCt : 0 ≤ (C E : ℝ) * (5 * E * t1) :=
      mul_nonneg (C E).coe_nonneg (mul_nonneg (by linarith) ht1pos.le)
    rw [← hb, hyeq t1 ht1I, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (C E).coe_nonneg, ← ENNReal.ofReal_add hE.le hCt,
      ENNReal.ofReal_le_ofReal_iff (add_nonneg hE.le hCt)] at htot
    have hsmall : (C E : ℝ) * t1 ≤ 1 / 10 := by
      have h1 : t1 ≤ 1 / (10 * ((C E : ℝ) + 1)) := ht1I.2.trans hTT
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith only [h1, ht1pos]
    have h2 : (C E : ℝ) * (5 * E * t1) ≤ E / 2 := by
      have := mul_le_mul_of_nonneg_left hsmall (by linarith : (0 : ℝ) ≤ 5 * E)
      linarith only [this]
    linarith only [ht1y, htot, h2, hE]
  rw [hyeq t ht]
  exact ENNReal.ofReal_le_ofReal ((key t ht).le.trans (by linarith))

end Magnetic
