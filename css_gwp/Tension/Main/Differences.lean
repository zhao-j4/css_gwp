module

public import css_gwp.Tension.Main.Envelopes
public import css_gwp.Tension.HighDiff
public import css_gwp.Tension.LowDiff
public import css_gwp.Tension.ElectricDiff
public import css_gwp.Tension.SchrodingerDiff
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Proposition 6.3: difference estimates for the tension fields

The bounds (6.10) to (6.14) for two smooth solutions of (dP-CSS) in caloric gauge.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- Norms in `ds/s` only see the heat-times in the interval. -/
theorem scaleNorm_Ioo_congr {S : ℝ} {q : ℝ≥0∞} {f g : ℝ → ℝ≥0∞} (h : EqOn f g (Ioo 0 S)) :
    scaleNorm (Ioo 0 S) q f = scaleNorm (Ioo 0 S) q g := by
  refine eLpNorm_congr_ae ?_
  have hae : ∀ᵐ s ∂heatMeasure (Ioo 0 S), s ∈ Ioo 0 S :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hae] with s hs using h hs

/-- The suprema and the norms in `ds/s` of a sum of differences of two families of functions only
depend on the functions at the heat-times in `(0, S]`. -/
private theorem supNorm_add_scaleNorm_congr {S : ℝ} {f f' g g' : Fin 2 → ℝ → Plane → ℂ}
    (h : ∀ s ∈ Ioc 0 S, ∀ j x, f j s x = g j s x)
    (h' : ∀ s ∈ Ioc 0 S, ∀ j x, f' j s x = g' j s x) :
    supNorm (Ioc 0 S) (fun s => ENNReal.ofReal (s ^ (1 / 2 : ℝ)) *
        ∑ j, eLpNorm (fun x => f j s x - f' j s x) 2 volume) +
      scaleNorm (Ioo 0 S) 2 (fun s => ENNReal.ofReal (s ^ (1 / 2 : ℝ)) *
        ∑ j, eLpNorm (fun x => f j s x - f' j s x) 2 volume) =
    supNorm (Ioc 0 S) (fun s => ENNReal.ofReal (s ^ (1 / 2 : ℝ)) *
        ∑ j, eLpNorm (fun x => g j s x - g' j s x) 2 volume) +
      scaleNorm (Ioo 0 S) 2 (fun s => ENNReal.ofReal (s ^ (1 / 2 : ℝ)) *
        ∑ j, eLpNorm (fun x => g j s x - g' j s x) 2 volume) := by
  have key : EqOn (fun s => ENNReal.ofReal (s ^ (1 / 2 : ℝ)) *
        ∑ j, eLpNorm (fun x => f j s x - f' j s x) 2 volume)
      (fun s => ENNReal.ofReal (s ^ (1 / 2 : ℝ)) *
        ∑ j, eLpNorm (fun x => g j s x - g' j s x) 2 volume) (Ioc 0 S) := by
    intro s hs
    dsimp only
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    exact congrArg (fun F => eLpNorm F 2 volume) (funext fun x => by rw [h s hs, h' s hs])
  refine congrArg₂ (· + ·) (iSup_congr fun s => iSup_congr fun hs => key hs) ?_
  exact scaleNorm_Ioo_congr (key.mono Ioo_subset_Ioc_self)

/-- **Proposition 6.3, (6.10)** (`eq:Amp-diff`). -/
theorem ampHigh_diff {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (N M : ℕ) : ∃ C : ℝ≥0, ∀ (T : ℝ)
    (A A' : DConn) (φ φ' : DSpace → ℂ) (X X' : ℝ → ℝ → FEConfig) (t s₀ : ℝ),
    IsSmoothDP lam T S A φ X → IsSmoothDP lam T S A' φ' X' →
    (∀ z ∈ dboxClosed T S, A z ds = 0) → (∀ z ∈ dboxClosed T S, A' z ds = 0) →
    t ∈ Ioo 0 T → 0 < s₀ → s₀ < S / 1000 →
    supNorm (Ioc 0 S) (fun s => ENNReal.ofReal (s ^ (1 / 2 : ℝ)) *
        ∑ j, eLpNorm (fun x => ampHigh A φ t s j x - ampHigh A' φ' t s j x) 2 volume) +
      scaleNorm (Ioo 0 S) 2 (fun s => ENNReal.ofReal (s ^ (1 / 2 : ℝ)) *
        ∑ j, eLpNorm (fun x => ampHigh A φ t s j x - ampHigh A' φ' t s j x) 2 volume) ≤
      C * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) * (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) +
        distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t) (dslice φ' t)) := by
  obtain ⟨C, hC⟩ := core_high_diff hlam hS N M
  refine ⟨C, fun T A A' φ φ' X X' t s₀ h h' hA hA' ht hs₀ hs₀S => ?_⟩
  have hT : 0 < T := ht.1.trans ht.2
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨B, ψ, hext, hg, he⟩ := h.exists_sliceGauge hlam hT hS ht'
  obtain ⟨B', ψ', hext', hg', he'⟩ := h'.exists_sliceGauge hlam hT hS ht'
  have key := hC (X t 0) (X' t 0) B B' ψ ψ' s₀ hext hext' hs₀ hs₀S
  rw [(he hA).distE0_eq (he' hA') hS] at key
  refine le_of_eq_of_le (supNorm_add_scaleNorm_congr ?_ ?_) key
  · exact fun s hs j x => (h.amp_duhamel_eq ht hg hs j x).1
  · exact fun s hs j x => (h'.amp_duhamel_eq ht hg' hs j x).1

/-- **Proposition 6.3, (6.11)** (`eq:Amp-diff-lot`). -/
theorem ampLow_diff {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (N M : ℕ) : ∃ C : ℝ≥0, ∀ (T : ℝ)
    (A A' : DConn) (φ φ' : DSpace → ℂ) (X X' : ℝ → ℝ → FEConfig) (t : ℝ),
    IsSmoothDP lam T S A φ X → IsSmoothDP lam T S A' φ' X' →
    (∀ z ∈ dboxClosed T S, A z ds = 0) → (∀ z ∈ dboxClosed T S, A' z ds = 0) →
    t ∈ Ioo 0 T →
    supNorm (Ioc 0 S) (fun s => ENNReal.ofReal (s ^ (1 / 2 : ℝ)) *
        ∑ j, eLpNorm (fun x => ampLow A φ t s j x - ampLow A' φ' t s j x) 2 volume) +
      scaleNorm (Ioo 0 S) 2 (fun s => ENNReal.ofReal (s ^ (1 / 2 : ℝ)) *
        ∑ j, eLpNorm (fun x => ampLow A φ t s j x - ampLow A' φ' t s j x) 2 volume) ≤
      C * distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t)
        (dslice φ' t) := by
  obtain ⟨C, hC⟩ := core_low_diff hlam hS N M
  refine ⟨C, fun T A A' φ φ' X X' t h h' hA hA' ht => ?_⟩
  have hT : 0 < T := ht.1.trans ht.2
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨B, ψ, hext, hg, he⟩ := h.exists_sliceGauge hlam hT hS ht'
  obtain ⟨B', ψ', hext', hg', he'⟩ := h'.exists_sliceGauge hlam hT hS ht'
  have key := hC (X t 0) (X' t 0) B B' ψ ψ' hext hext'
  rw [(he hA).distE0_eq (he' hA') hS] at key
  refine le_of_eq_of_le (supNorm_add_scaleNorm_congr ?_ ?_) key
  · exact fun s hs j x => (h.amp_duhamel_eq ht hg hs j x).2
  · exact fun s hs j x => (h'.amp_duhamel_eq ht hg' hs j x).2

/-! ### The electric field -/

/-- The weighted norm of the difference of two electric fields of tension slices. -/
private theorem parNorm_elec_sub {lam lam' S r : ℝ} {Y Y' : FEConfig} {B B' : HConn}
    {ψ ψ' : HPlane → ℂ} {E E' : Fin 2 → HPlane → ℝ} {Ψ Ψ' : HPlane → ℂ}
    (h : IsTensionSlice lam S Y B ψ E Ψ) (h' : IsTensionSlice lam' S Y' B' ψ' E' Ψ')
    (hr : r ∈ Ioo 0 S) (α : ℝ) (n : ℕ) (p : ℝ≥0∞) (j : Fin 2) :
    parNorm 0 α n p (fun z => ((E j z - E' j z : ℝ) : ℂ)) r =
      ENNReal.ofReal (r ^ (α + n / 2)) * gradNorm n p (fun x => E j (r, x) - E' j (r, x)) :=
  parNorm_zero_ofReal ((h.smooth_E j).sub (h'.smooth_E j)) hr α n p

/-- **Proposition 6.3, (6.12)** (`eq:Ftx-diff`). -/
theorem elec_diff {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (n N M : ℕ) : ∃ C : ℝ≥0, ∀ (T : ℝ)
    (A A' : DConn) (φ φ' : DSpace → ℂ) (X X' : ℝ → ℝ → FEConfig) (t s₀ : ℝ),
    IsSmoothDP lam T S A φ X → IsSmoothDP lam T S A' φ' X' →
    (∀ z ∈ dboxClosed T S, A z ds = 0) → (∀ z ∈ dboxClosed T S, A' z ds = 0) →
    t ∈ Ioo 0 T → 0 < s₀ → s₀ < S / 1000 →
    scaleNorm (Ioo 0 S) 2 (fun s => ENNReal.ofReal (s ^ ((1 + (n : ℝ)) / 2)) *
        ∑ j, gradNorm n 2 (fun x => A.elec t s j x - A'.elec t s j x)) ≤
      C * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) * (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) +
        distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t) (dslice φ' t)) := by
  obtain ⟨C, hC⟩ := core_elec_diff hlam hS n N M
  refine ⟨C, fun T A A' φ φ' X X' t s₀ h h' hA hA' ht hs₀ hs₀S => ?_⟩
  obtain ⟨B, ψ, E, Ψ, θ, hts, -, -, -, hE, he⟩ := h.exists_tensionGauge hlam hS ht
  obtain ⟨B', ψ', E', Ψ', θ', hts', -, -, -, hE', he'⟩ := h'.exists_tensionGauge hlam hS ht
  have key := hC (X t 0) (X' t 0) B B' ψ ψ' E E' Ψ Ψ' s₀ hts hts' hs₀ hs₀S
  rw [(he hA).1.distE0_eq (he' hA').1 hS] at key
  refine le_of_eq_of_le (scaleNorm_Ioo_congr fun r hr => ?_) key
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : ∀ x, E j (r, x) = A.elec t r j x := congrFun ((hE r hr).1 j)
  have e2 : ∀ x, E' j (r, x) = A'.elec t r j x := congrFun ((hE' r hr).1 j)
  simp only [parNorm_elec_sub hts hts' hr, e1, e2, add_div]

/-- **Proposition 6.3, (6.13)** (`eq:Ftx-diff-low`). -/
theorem elec_diff_end {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (n N M : ℕ) : ∃ C : ℝ≥0,
    ∀ (T : ℝ) (A A' : DConn) (φ φ' : DSpace → ℂ) (X X' : ℝ → ℝ → FEConfig) (t s₀ : ℝ),
    IsSmoothDP lam T S A φ X → IsSmoothDP lam T S A' φ' X' →
    (∀ z ∈ dboxClosed T S, A z ds = 0) → (∀ z ∈ dboxClosed T S, A' z ds = 0) →
    t ∈ Ioo 0 T → 0 < s₀ → s₀ < S / 1000 →
    ∑ j, gradNorm n 2 (fun x => A.elec t S j x - A'.elec t S j x) ≤
      C * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) * (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) +
        distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t) (dslice φ' t)) := by
  obtain ⟨C, hC⟩ := core_elec_diff_end hlam hS n N M
  set w : ℝ := S ^ ((n : ℝ) / 2) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hS _
  refine ⟨w⁻¹.toNNReal * C, fun T A A' φ φ' X X' t s₀ h h' hA hA' ht hs₀ hs₀S => ?_⟩
  have hT : 0 < T := ht.1.trans ht.2
  obtain ⟨B, ψ, E, Ψ, θ, hts, -, -, -, hE, he⟩ := h.exists_tensionGauge hlam hS ht
  obtain ⟨B', ψ', E', Ψ', θ', hts', -, -, -, hE', he'⟩ := h'.exists_tensionGauge hlam hS ht
  have key := hC (X t 0) (X' t 0) B B' ψ ψ' E E' Ψ Ψ' s₀ hts hts' hs₀ hs₀S
  rw [(he hA).1.distE0_eq (he' hA').1 hS] at key
  set R := (C : ℝ≥0∞) * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) *
    (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) +
      distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t) (dslice φ' t))
    with hR
  set g : Fin 2 → DSpace → ℝ := fun j z => elecBox T S A j z - elecBox T S A' j z with hg
  have hel : ∀ r ∈ Icc 0 S, ∀ j,
      (fun x => A.elec t r j x - A'.elec t r j x) = fun x => g j (r, (t, x)) := by
    intro r hr j
    funext x
    rw [h.elec_eq hr ht, h'.elec_eq hr ht]
  have lim := sum_gradNorm_endpoint hT hS (g := g)
    (fun j => (h.smooth_elecBox hT hS j).sub (h'.smooth_elecBox hT hS j)) ht ((n : ℝ) / 2) n 2
    (B := fun _ => R) (B0 := R) tendsto_const_nhds (by
      have h34 : 3 * S / 4 < S := by linarith
      filter_upwards [Ioo_mem_nhdsLT h34] with r hr
      have hr' : r ∈ Ioo 0 S := ⟨by linarith [hr.1], hr.2⟩
      refine le_trans (le_of_eq ?_) ((le_iSup₂ (f := fun s (_ : s ∈ Ico (3 * S / 4) S) =>
        ∑ j, parNorm 0 0 n 2 (fun z => ((E j z - E' j z : ℝ) : ℂ)) s) r
        (Ioo_subset_Ico_self hr)).trans key)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e1 : ∀ x, E j (r, x) = A.elec t r j x := congrFun ((hE r hr').1 j)
      have e2 : ∀ x, E' j (r, x) = A'.elec t r j x := congrFun ((hE' r hr').1 j)
      simp only [parNorm_elec_sub hts hts' hr', zero_add, ← hel r (Ioo_subset_Icc_self hr'),
        e1, e2])
  simp only [← hel S (right_mem_Icc.2 hS.le)] at lim
  have hinv : ENNReal.ofReal w⁻¹ * ENNReal.ofReal w = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hw0.le), inv_mul_cancel₀ hw0.ne', ENNReal.ofReal_one]
  calc ∑ j, gradNorm n 2 (fun x => A.elec t S j x - A'.elec t S j x)
      = ENNReal.ofReal w⁻¹ * (ENNReal.ofReal w *
          ∑ j, gradNorm n 2 (fun x => A.elec t S j x - A'.elec t S j x)) := by
        rw [← mul_assoc, hinv, one_mul]
    _ ≤ ENNReal.ofReal w⁻¹ * R := mul_le_mul' le_rfl lim
    _ = _ := by
        have hc : ((w⁻¹.toNNReal * C : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal w⁻¹ * C := by
          rw [ENNReal.coe_mul]
          rfl
        rw [hR, hc]
        ring

/-! ### The Schrödinger tension field -/

/-- **Proposition 6.3, (6.14)** (`eq:CSS-diff`). -/
theorem schr_diff {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (N M : ℕ) : ∃ C : ℝ≥0, ∀ (T : ℝ)
    (A A' : DConn) (φ φ' : DSpace → ℂ) (X X' : ℝ → ℝ → FEConfig) (t s₀ : ℝ) (n : ℕ),
    IsSmoothDP lam T S A φ X → IsSmoothDP lam T S A' φ' X' →
    (∀ z ∈ dboxClosed T S, A z ds = 0) → (∀ z ∈ dboxClosed T S, A' z ds = 0) →
    t ∈ Ioo 0 T → 0 < s₀ → s₀ < S / 1000 → n ≤ N + 1 →
    supNorm (Ioc 0 S) (pathNormDiff (A.slice t) (A'.slice t) 0 n 2 (schrSlice lam A φ t)
        (schrSlice lam A' φ' t)) +
      scaleNorm (Ioo 0 S) 2 (pathNormDiff (A.slice t) (A'.slice t) 0 (n + 1) 2
        (schrSlice lam A φ t) (schrSlice lam A' φ' t)) ≤
      C * (1 + ∑ k, (eLpNorm ((X t 0).a k) 4 volume + eLpNorm ((X' t 0).a k) 4 volume)) *
        ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) * (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) +
        distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t) (dslice φ' t)) := by
  obtain ⟨C, hC⟩ := core_schr_diff hlam hS N M
  refine ⟨C, fun T A A' φ φ' X X' t s₀ n h h' hA hA' ht hs₀ hs₀S hn => ?_⟩
  have hT : 0 < T := ht.1.trans ht.2
  obtain ⟨B, ψ, E, Ψ, θ, hts, hg, -, -, hE, he⟩ := h.exists_tensionGauge hlam hS ht
  obtain ⟨B', ψ', E', Ψ', θ', hts', hg', -, -, hE', he'⟩ := h'.exists_tensionGauge hlam hS ht
  obtain ⟨hq, hθ⟩ := he hA
  obtain ⟨hq', hθ'⟩ := he' hA'
  have key := hC (X t 0) (X' t 0) B B' ψ ψ' E E' Ψ Ψ' s₀ n hts hts' hs₀ hs₀S hn
  rw [hq.distE0_eq hq' hS] at key
  have hΨ : ∀ r ∈ Ioo 0 S, (fun x => Ψ (r, x)) = schrSlice lam A φ t r := by
    intro r hr
    rw [(hE r hr).2, hθ]
    funext x
    simp [gaugeΦ]
  have hΨ' : ∀ r ∈ Ioo 0 S, (fun x => Ψ' (r, x)) = schrSlice lam A' φ' t r := by
    intro r hr
    rw [(hE' r hr).2, hθ']
    funext x
    simp [gaugeΦ]
  have hsm : ∀ (B : HConn) (ψ : HPlane → ℂ) (a : ℝ → Plane → Plane →L[ℝ] ℝ)
      (u : ℝ → Plane → ℂ), IsSliceGauge S B ψ a u → ContDiffOn ℝ ∞ B (slab S) := by
    intro B ψ a u hg
    obtain ⟨T', hT', hB, -⟩ := hg.flow
    exact hB.mono (prod_mono (Ioo_subset_Ioo_right hT'.le) Subset.rfl)
  have hjet : ∀ (m : ℕ), ∀ r ∈ Ioo 0 S, parNormDiff B B' 0 m 2 Ψ Ψ' r =
      pathNormDiff (A.slice t) (A'.slice t) 0 m 2 (schrSlice lam A φ t)
        (schrSlice lam A' φ' t) r := by
    intro m r hr
    have hr' := Ioo_subset_Ioc_self hr
    have j1 : ∀ (J : List (Fin 2)) (x : Plane), iterCovD B ex J Ψ (r, x) =
        iterCovD (A.slice t r) e J (schrSlice lam A φ t r) x := by
      intro J x
      rw [iterCovD_slice (hsm _ _ _ _ hg) hts.smooth_Ψ hr, hq.eq_a r hr', hΨ r hr]
    have j2 : ∀ (J : List (Fin 2)) (x : Plane), iterCovD B' ex J Ψ' (r, x) =
        iterCovD (A'.slice t r) e J (schrSlice lam A' φ' t r) x := by
      intro J x
      rw [iterCovD_slice (hsm _ _ _ _ hg') hts'.smooth_Ψ hr, hq'.eq_a r hr', hΨ' r hr]
    unfold parNormDiff pathNormDiff planeNormDiff
    simp only [j1, j2]
  set F := pathNormDiff (A.slice t) (A'.slice t) 0 n 2 (schrSlice lam A φ t)
    (schrSlice lam A' φ' t) with hF
  have hend : F S ≤ supNorm (Ioo 0 S) F := by
    have hbox : ∀ r ∈ Icc 0 S, F r = pathNormDiff (A.slice t) (A'.slice t) 0 n 2
        (dslice (schrBox lam T S A φ) t) (dslice (schrBox lam T S A' φ') t) r := by
      intro r hr
      rw [hF]
      unfold pathNormDiff
      rw [h.schrSlice_eq_schrBox hT hS hr ht, h'.schrSlice_eq_schrBox hT hS hr ht]
    rw [hbox S (right_mem_Icc.2 hS.le)]
    refine pathNormDiff_endpoint hT hS h.smooth_A h'.smooth_A (h.smooth_schrBox hT hS)
      (h'.smooth_schrBox hT hS) ht 0 n 2 (B := fun _ => supNorm (Ioo 0 S) F)
      tendsto_const_nhds ?_
    filter_upwards [Ioo_mem_nhdsLT hS] with r hr
    rw [← hbox r (Ioo_subset_Icc_self hr)]
    exact le_iSup₂ (f := fun r (_ : r ∈ Ioo 0 S) => F r) r hr
  have h1 : supNorm (Ioo 0 S) (parNormDiff B B' 0 n 2 Ψ Ψ') = supNorm (Ioo 0 S) F :=
    iSup_congr fun r => iSup_congr fun hr => hjet n r hr
  have h2 : scaleNorm (Ioo 0 S) 2 (parNormDiff B B' 0 (n + 1) 2 Ψ Ψ') =
      scaleNorm (Ioo 0 S) 2 (pathNormDiff (A.slice t) (A'.slice t) 0 (n + 1) 2
        (schrSlice lam A φ t) (schrSlice lam A' φ' t)) :=
    scaleNorm_Ioo_congr fun r hr => hjet (n + 1) r hr
  rw [h1, h2] at key
  refine le_trans (add_le_add (iSup₂_le fun r hr => ?_) le_rfl) key
  rcases hr.2.lt_or_eq with hlt | rfl
  · exact le_iSup₂ (f := fun r (_ : r ∈ Ioo 0 S) => F r) r ⟨hr.1, hlt⟩
  · exact hend

end Magnetic
