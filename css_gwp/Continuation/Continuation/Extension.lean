module

public import css_gwp.Continuation.AffinePath
public import css_gwp.Continuation.Extend
public import css_gwp.Continuation.Gronwall
public import css_gwp.Picard.SmoothSolution
public import css_gwp.Picard.SmoothClass

/-!
# Extension of smooth affine solutions with a bounded control parameter

A smooth affine solution on `[0, T)` with `∫_0^R 𝓒 ≤ B` for all `R < T` has a uniformly bounded
energy `𝓔³`, by Gronwall's inequality. Restarting it from a time close to `T` and gluing, one gets a
solution on `[0, T + τ]`, where the time step `τ > 0` only depends on the energy bound.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- The time slices of the connection in DeTurck gauge. -/
theorem sliceA_dtConn_eq_conn (a : Pot) (t : ℝ) : sliceA (dtConn a) t = conn (a.at t) := by
  funext x
  ext v
  simp [sliceA, dtConn, spConn, conn, Pot.at, Fin.sum_univ_two]

/-- The spatial components of the connection in DeTurck gauge. -/
theorem dtConn_apply_ex (a : Pot) (z : HPlane) (k : Fin 2) : dtConn a z (ex k) = a k z := by
  fin_cases k <;> simp [dtConn, spConn, ex, e, Fin.sum_univ_two]

/-- The energy of a solution in DeTurck gauge at the time `0` only depends on the data. -/
theorem energyAt_dtConn_zero (N : ℕ) {a : Pot} {φ : HPlane → ℂ} {aI : Fin 2 → Plane → ℝ}
    {φI : Plane → ℂ} (ha : ∀ k x, a k (0, x) = aI k x) (hφ : ∀ x, φ (0, x) = φI x) :
    energyAt N (dtConn a) φ 0 = energySq N (conn aI) φI := by
  have h1 : a.at 0 = aI := funext fun k => funext fun x => ha k x
  have h2 : sl φ 0 = φI := funext hφ
  rw [energyAt, sliceA_dtConn_eq_conn, h1, h2]

/-- **Extension of smooth affine solutions.** If `∫_0^R 𝓒 ≤ B` for all `R < T`, the solution on
`[0, T)` continues to `[0, T + T₀(E)/2]`, where `E = 8 (𝓔³(0) e^{CB}) + 1`. -/
theorem exists_extension_of_control_le (lam : ℝ) :
    ∃ (T₀ : ℝ → ℝ) (C : ℝ), (∀ E, 0 < T₀ E) ∧ 0 ≤ C ∧
      ∀ (X₀ : FEConfig) (a : Pot) (φ : HPlane → ℂ) (T B : ℝ), IsBackground X₀ → 0 < T →
        (∀ R ∈ Ioo 0 T, IsAffinePath R X₀ a φ) → (∀ z ∈ slab T, SolvesCSSDT lam a φ z) →
        (∀ R ∈ Ioo 0 T, ∫⁻ r in Ioo 0 R, controlAt (dtConn a) φ r ≤ ENNReal.ofReal B) →
        0 ≤ B →
        ∃ (a' : Pot) (φ' : HPlane → ℂ),
          IsAffinePath (T + T₀ (8 * (energyAt 3 (dtConn a) φ 0 * Real.exp (C * B)) + 1) / 2)
            X₀ a' φ' ∧
          (∀ z ∈ slab (T + T₀ (8 * (energyAt 3 (dtConn a) φ 0 * Real.exp (C * B)) + 1) / 2),
            SolvesCSSDT lam a' φ' z) ∧
          ∀ t ∈ Ico 0 T, ∀ x, (∀ k, a' k (t, x) = a k (t, x)) ∧ φ' (t, x) = φ (t, x) := by
  obtain ⟨T₀, hT₀, hsol⟩ := exists_smooth_solution lam
  obtain ⟨C, hC, hgr⟩ := energy_gronwall lam 3 (by norm_num)
  refine ⟨T₀, C, hT₀, hC, fun X₀ a φ T B hX₀ hT h heq hint hB => ?_⟩
  set E : ℝ := 8 * (energyAt 3 (dtConn a) φ 0 * Real.exp (C * B)) + 1 with hE
  have hE0 : 0 < E := by
    have := mul_nonneg (energyAt_nonneg 3 (dtConn a) φ 0) (Real.exp_pos (C * B)).le
    rw [hE]; linarith
  have hτ := hT₀ E
  set S : ℝ := max (T - T₀ E / 2) (T / 2) with hSd
  have hS1 : T - T₀ E / 2 ≤ S := le_max_left _ _
  have hS : S ∈ Ioo 0 T :=
    ⟨lt_of_lt_of_le (half_pos hT) (le_max_right _ _), max_lt (by linarith) (by linarith)⟩
  -- the energy at the time `S`
  set R : ℝ := (S + T) / 2 with hRd
  have hSR : S < R := by rw [hRd]; linarith [hS.2]
  have hR : R ∈ Ioo 0 T := ⟨hS.1.trans hSR, by rw [hRd]; linarith [hS.2]⟩
  have hRp := h R hR
  have hsub : ∀ z ∈ slab R, z ∈ slab T := fun z hz =>
    ⟨⟨hz.1.1, hz.1.2.trans hR.2⟩, hz.2⟩
  obtain ⟨Y, hY⟩ := isSmoothSolution_of_path hR.1 hX₀ hRp fun z hz => heq z (hsub z hz)
  have hSmem : S ∈ Icc 0 R := ⟨hS.1.le, hSR.le⟩
  have hen : energyAt 3 (dtConn a) φ S ≤ energyAt 3 (dtConn a) φ 0 * Real.exp (C * B) := by
    refine (hgr R _ φ Y hY 0 ⟨le_rfl, hR.1.le⟩ S hSmem).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (energyAt_nonneg _ _ _ _)
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hB (hint S hS)) hC
  have hcov : covEnergy 3 (conn (a.at S)) (sl φ S) ≤ ENNReal.ofReal E := by
    rw [← sliceA_dtConn_eq_conn]
    refine ((energyAt_comparable hY 3 S hSmem).2).trans ?_
    have h8 : (2 : ℝ≥0∞) ^ 3 = ENNReal.ofReal 8 := by norm_num
    rw [h8, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hE]
    linarith
  -- restart from the time `S`
  obtain ⟨b, ψ, hb, hbeq, hb0, hψ0, -⟩ := hsol E (T₀ E) X₀ (a.at S) (sl φ S) hE0 hτ le_rfl hX₀
    (hRp.isAffineDatum hR.1 hSmem) hcov
  obtain ⟨a', φ', h', heq', hag⟩ := IsAffinePath.extend (lam := lam) (S := S) (T := T)
    (τ := T₀ E) hS (by linarith) hX₀ h hb heq hbeq hb0 hψ0
  have hle : T + T₀ E / 2 ≤ S + T₀ E := by linarith
  exact ⟨a', φ', h'.mono hle, fun z hz => heq' z ⟨⟨hz.1.1, hz.1.2.trans_le hle⟩, hz.2⟩, hag⟩

end Magnetic
