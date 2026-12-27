module

public import css_gwp.Conclusion.Defs
import css_gwp.Conclusion.Approximation
import css_gwp.Conclusion.SmoothDeTurck
import css_gwp.Conclusion.Limit
import css_gwp.Conclusion.LimitSolution
import css_gwp.Energy.ControlParameter
import css_gwp.Difference.Uniqueness
import css_gwp.Difference.GaussTransport
import css_gwp.Introduction.WeakForm
import css_gwp.Introduction.Conservation
import css_gwp.Caloric.Energy
import css_gwp.Continuation.Continuation.Config

/-!
# Section 11: finite-energy solutions in DeTurck gauge

Theorem 11.1 (`thm:cts`) in DeTurck gauge: existence of finite-energy solutions as limits of smooth
solutions (`exists_solutionDT`), continuity of the data-to-solution map (`solutionDT_continuous`)
and the conservation laws (`solutionDT_conserved`). Uniqueness is Theorem 10.8.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- Two sequences of smooth solutions in DeTurck gauge whose data have the same limit stay close. -/
theorem dt_smooth_stable {lam T Γ : ℝ} (hlam : 0 < lam) (hT : 0 < T) {a a' : ℕ → Pot}
    {φ φ' : ℕ → HPlane → ℂ} {Y Y' : ℕ → ℝ → FEConfig} {X₀ : FEConfig}
    (h : ∀ n, IsSmoothSolution lam T (dtConn (a n)) (φ n) (Y n)) (hc : ∀ n, (Y n 0).IsCoulomb)
    (hG : ∀ n, eLpNorm (Y n 0).G ⊤ volume ≤ ENNReal.ofReal Γ)
    (h0 : Tendsto (fun n => distE (Y n 0) X₀) atTop (𝓝 0))
    (h' : ∀ n, IsSmoothSolution lam T (dtConn (a' n)) (φ' n) (Y' n))
    (hc' : ∀ n, (Y' n 0).IsCoulomb)
    (hG' : ∀ n, eLpNorm (Y' n 0).G ⊤ volume ≤ ENNReal.ofReal Γ)
    (h0' : Tendsto (fun n => distE (Y' n 0) X₀) atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ t ∈ Icc 0 T, distE (Y n t) (Y' n t)) atTop (𝓝 0) := by
  have key := dt_smooth_cauchy (Γ := Γ) (X₀ := X₀) hlam hT
    (a := fun n => if Even n then a (n / 2) else a' (n / 2))
    (φ := fun n => if Even n then φ (n / 2) else φ' (n / 2))
    (Y := fun n => if Even n then Y (n / 2) else Y' (n / 2))
    (fun n => by split_ifs; exacts [h _, h' _])
    (fun n => by split_ifs; exacts [hc _, hc' _])
    (fun n => by split_ifs; exacts [hG _, hG' _])
    ((tendsto_mix h0 h0').congr fun n => by split_ifs <;> rfl)
  refine (key.comp tendsto_two_mul_pair).congr fun n => ?_
  have h1 : ¬Even (2 * n + 1) := by simp
  have h2 : (2 * n + 1) / 2 = n := by omega
  simp only [Function.comp_apply, even_two_mul, ite_true, h1, ite_false, h2,
    Nat.mul_div_cancel_left n two_pos]

/-- A smooth global solution in DeTurck gauge with data close to `X₀`. -/
theorem exists_smooth_solution_near {lam Γ : ℝ} (hlam : 0 < lam) {X₀ : FEConfig}
    (hc : X₀.IsCoulomb) (hΓ : 0 ≤ Γ) (hG : eLpNorm X₀.G ⊤ volume ≤ ENNReal.ofReal Γ)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ (a : Pot) (φ : HPlane → ℂ) (Y : ℝ → FEConfig),
      (∀ T > 0, IsSmoothSolution lam T (dtConn a) φ Y) ∧ (Y 0).IsCoulomb ∧
      eLpNorm (Y 0).G ⊤ volume ≤ ENNReal.ofReal (Γ + 1) ∧ distE (Y 0) X₀ < ε := by
  obtain ⟨S, hS, hm⟩ := X₀.exists_memE (one_half_pos (α := ℝ)) lam
  obtain ⟨Z, hs, hcZ, -, hGZ, hd⟩ := exists_smooth_near hlam hc (hm S hS le_rfl) hΓ hG hε
  obtain ⟨_, _, h⟩ := global_regularity_smooth hlam
  obtain ⟨a, φ, Y, h1, h2, -⟩ := h Z hs hcZ
  refine ⟨a, φ, Y, h1, hcZ.congr h2.1, ?_, ?_⟩
  · rwa [eLpNorm_congr_ae h2.G_ae_eq]
  · rwa [distE_congr_left h2]

theorem IsSolutionDT.of_forall_Icc {lam : ℝ} {X : ℝ → FEConfig}
    (h : ∀ T > 0, IsSolutionDT lam (Icc 0 T) X) : IsSolutionDT lam (Ici 0) X := by
  have hmem : ∀ t : ℝ, 0 < t → t ∈ interior (Icc 0 (t + 1)) := fun t ht => by
    rw [interior_Icc]; exact ⟨ht, by linarith⟩
  refine ⟨fun t ht => ?_, fun ψ hψ hs t ht => ?_, fun j ψ hψ hs t ht => ?_⟩
  · have ht0 : (0 : ℝ) ≤ t := ht
    refine ((h (t + 1) (by linarith)).continuousOn t ⟨ht0, by linarith⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show t < t + 1 by linarith))] with r h1 h2 using ⟨h1, h2.le⟩
  · rw [interior_Ici] at ht
    have ht0 : (0 : ℝ) < t := ht
    exact (h (t + 1) (by linarith)).schrodinger ψ hψ hs t (hmem t ht)
  · rw [interior_Ici] at ht
    have ht0 : (0 : ℝ) < t := ht
    exact (h (t + 1) (by linarith)).heat j ψ hψ hs t (hmem t ht)

theorem IsSolutionDT.mono_Icc {lam T : ℝ} {X : ℝ → FEConfig} (h : IsSolutionDT lam (Ici 0) X) :
    IsSolutionDT lam (Icc 0 T) X := by
  have hi : interior (Icc 0 T) ⊆ interior (Ici (0 : ℝ)) := interior_mono Icc_subset_Ici_self
  exact ⟨h.continuousOn.mono Icc_subset_Ici_self,
    fun ψ hψ hc r hr => h.schrodinger ψ hψ hc r (hi hr),
    fun j ψ hψ hc r hr => h.heat j ψ hψ hc r (hi hr)⟩

/-- Smooth global solutions whose data converge to `X₀` converge to a solution with data `X₀`,
uniformly on compact time intervals. -/
theorem exists_solution_of_smooth {lam Γ : ℝ} (hlam : 0 < lam) {X₀ : FEConfig} {a : ℕ → Pot}
    {φ : ℕ → HPlane → ℂ} {Y : ℕ → ℝ → FEConfig}
    (h : ∀ n, ∀ T > 0, IsSmoothSolution lam T (dtConn (a n)) (φ n) (Y n))
    (hc : ∀ n, (Y n 0).IsCoulomb)
    (hG : ∀ n, eLpNorm (Y n 0).G ⊤ volume ≤ ENNReal.ofReal Γ)
    (h0 : Tendsto (fun n => distE (Y n 0) X₀) atTop (𝓝 0)) :
    ∃ X : ℝ → FEConfig, IsSolutionDT lam (Ici 0) X ∧ (X 0).Equiv X₀ ∧
      ∀ T > 0, Tendsto (fun n => ⨆ t ∈ Icc 0 T, distE (Y n t) (X t)) atTop (𝓝 0) := by
  have hcau := fun (T : ℝ) (hT : 0 < T) =>
    dt_smooth_cauchy (Γ := Γ) hlam hT (fun n => h n T hT) hc hG h0
  have hGt : ∀ n, ∀ t, 0 ≤ t → eLpNorm (Y n t).G ⊤ volume ≤ ENNReal.ofReal Γ := fun n t ht => by
    rw [eLpNorm_congr_ae ((h n (t + 1) (by linarith)).isSolutionDT.gauss_eq
      ⟨ht, by linarith⟩)]
    exact hG n
  have hpt : ∀ t, ∃ Z : FEConfig, 0 ≤ t →
      Tendsto (fun n => distE (Y n t) Z) atTop (𝓝 0) := fun t => by
    by_cases ht : 0 ≤ t
    · obtain ⟨Z, hZ, -⟩ := exists_distE_limit (fun n => hGt n t ht)
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (hcau (t + 1) (by linarith)) (fun _ => zero_le) fun p =>
          le_iSup₂ (f := fun r _ => distE (Y p.1 r) (Y p.2 r)) t ⟨ht, by linarith⟩)
      exact ⟨Z, fun _ => hZ⟩
    · exact ⟨X₀, fun h => absurd h ht⟩
  choose X hX using hpt
  have hunif : ∀ T > 0, Tendsto (fun n => ⨆ t ∈ Icc 0 T, distE (Y n t) (X t)) atTop (𝓝 0) :=
    fun T hT => tendsto_iSup_distE_of_cauchy (hcau T hT) fun t ht => hX t ht.1
  refine ⟨X, IsSolutionDT.of_forall_Icc fun T hT =>
    IsSolutionDT.of_tendsto hT (fun n => (h n T hT).isSolutionDT) (hunif T hT), ?_, hunif⟩
  rw [← distE_eq_zero_iff]
  refine le_antisymm (ge_of_tendsto' (by simpa using (hX 0 le_rfl).add h0) fun n => ?_) zero_le
  refine (distE_triangle _ (Y n 0) _).trans ?_
  rw [distE_symm (X 0)]

/-- **Theorem 11.1** in DeTurck gauge, rough solutions as limits of smooth solutions. -/
theorem exists_solutionDT {lam : ℝ} (hlam : 0 < lam) {X₀ : FEConfig} (hc : X₀.IsCoulomb) :
    ∃ X : ℝ → FEConfig, IsSolutionDT lam (Ici 0) X ∧ (X 0).Equiv X₀ ∧
      ∃ (a : ℕ → Pot) (φ : ℕ → HPlane → ℂ) (Y : ℕ → ℝ → FEConfig),
        (∀ n, ∀ T > 0, IsSmoothSolution lam T (dtConn (a n)) (φ n) (Y n)) ∧
        (∀ n, (Y n 0).IsCoulomb) ∧
        ∀ T > 0, Tendsto (fun n => ⨆ t ∈ Icc 0 T, distE (Y n t) (X t)) atTop (𝓝 0) := by
  obtain ⟨Γ, hΓ, hG⟩ := X₀.exists_gauss_bound
  choose a φ Y h1 h2 h3 h4 using fun n : ℕ =>
    exists_smooth_solution_near hlam hc hΓ hG (inv_succ_pos n)
  obtain ⟨X, hX, hX0, hlim⟩ := exists_solution_of_smooth hlam h1 h2 h3
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_inv_succ
      (fun _ => zero_le) fun n => (h4 n).le)
  exact ⟨X, hX, hX0, a, φ, Y, h1, h2, hlim⟩

/-- A smooth solution which is close to a given finite-energy solution on `[0, T]`. -/
theorem IsSolutionDT.exists_smooth_near {lam T Γ : ℝ} (hlam : 0 < lam) (hT : 0 < T)
    {X : ℝ → FEConfig} (h : IsSolutionDT lam (Icc 0 T) X) (hc : (X 0).IsCoulomb) (hΓ : 0 ≤ Γ)
    (hG : eLpNorm (X 0).G ⊤ volume ≤ ENNReal.ofReal Γ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (a : Pot) (φ : HPlane → ℂ) (Y : ℝ → FEConfig), IsSmoothSolution lam T (dtConn a) φ Y ∧
      (Y 0).IsCoulomb ∧ eLpNorm (Y 0).G ⊤ volume ≤ ENNReal.ofReal (Γ + 1) ∧
      ⨆ t ∈ Icc 0 T, distE (Y t) (X t) ≤ ε := by
  choose a φ Y h1 h2 h3 h4 using fun n : ℕ =>
    exists_smooth_solution_near hlam hc hΓ hG (inv_succ_pos n)
  obtain ⟨Z, hZ, hZ0, hlim⟩ := exists_solution_of_smooth hlam h1 h2 h3
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_inv_succ
      (fun _ => zero_le) fun n => (h4 n).le)
  have hu := unconditional_uniqueness hT.le hZ.mono_Icc h hZ0
  obtain ⟨n, hn⟩ := (((ENNReal.tendsto_nhds_zero.1 (hlim T hT)) ε hε)).exists
  refine ⟨a n, φ n, Y n, h1 n T hT, h2 n, h3 n, iSup₂_le fun t ht => ?_⟩
  rw [← distE_congr_right _ (hu t ht)]
  exact (le_iSup₂ (f := fun t _ => distE (Y n t) (Z t)) t ht).trans hn

/-- Stability of finite-energy solutions in DeTurck gauge in the metric `dist_𝔈`. -/
theorem solutionDT_stable {lam T Γ : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hΓ : 0 ≤ Γ)
    {X : ℕ → ℝ → FEConfig} {Y : ℝ → FEConfig} (h : ∀ n, IsSolutionDT lam (Icc 0 T) (X n))
    (h' : IsSolutionDT lam (Icc 0 T) Y) (hc : ∀ n, (X n 0).IsCoulomb) (hc' : (Y 0).IsCoulomb)
    (hG : ∀ n, eLpNorm (X n 0).G ⊤ volume ≤ ENNReal.ofReal Γ)
    (hG' : eLpNorm (Y 0).G ⊤ volume ≤ ENNReal.ofReal Γ)
    (h0 : Tendsto (fun n => distE (X n 0) (Y 0)) atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ t ∈ Icc 0 T, distE (X n t) (Y t)) atTop (𝓝 0) := by
  have h00 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  choose a φ Z z1 z2 z3 z4 using fun n : ℕ =>
    (h n).exists_smooth_near hlam hT (hc n) hΓ (hG n) (inv_succ_pos n)
  choose a' φ' Z' w1 w2 w3 w4 using fun n : ℕ =>
    h'.exists_smooth_near hlam hT hc' hΓ hG' (inv_succ_pos n)
  have hz0 : Tendsto (fun n => distE (Z n 0) (Y 0)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_inv_succ.add h0) (fun _ => zero_le) fun n =>
      (distE_triangle _ (X n 0) _).trans (add_le_add_left
        ((le_iSup₂ (f := fun t _ => distE (Z n t) (X n t)) 0 h00).trans (z4 n)) _)
  have hw0 : Tendsto (fun n => distE (Z' n 0) (Y 0)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_inv_succ
      (fun _ => zero_le) fun n =>
        (le_iSup₂ (f := fun t _ => distE (Z' n t) (Y t)) 0 h00).trans (w4 n)
  have hs := dt_smooth_stable hlam hT z1 z2 z3 hz0 w1 w2 w3 hw0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (tendsto_inv_succ.add hs).add tendsto_inv_succ) (fun _ => zero_le)
    fun n => iSup₂_le fun t ht => ?_
  refine (distE_triangle _ (Z' n t) _).trans (add_le_add
    ((distE_triangle _ (Z n t) _).trans (add_le_add ?_ ?_)) ?_)
  · rw [distE_symm]
    exact (le_iSup₂ (f := fun t _ => distE (Z n t) (X n t)) t ht).trans (z4 n)
  · exact le_iSup₂ (f := fun t _ => distE (Z n t) (Z' n t)) t ht
  · exact (le_iSup₂ (f := fun t _ => distE (Z' n t) (Y t)) t ht).trans (w4 n)

/-- **Theorem 11.1**, continuity of the data-to-solution map in DeTurck gauge. -/
theorem solutionDT_continuous {lam T : ℝ} (hlam : 0 < lam) (hT : 0 < T)
    {X : ℕ → ℝ → FEConfig} {Y : ℝ → FEConfig} (h : ∀ n, IsSolutionDT lam (Icc 0 T) (X n))
    (h' : IsSolutionDT lam (Icc 0 T) Y) (hc : ∀ n, (X n 0).IsCoulomb) (hc' : (Y 0).IsCoulomb)
    (h0 : Tendsto (fun n => X n 0) atTop (𝓝 (Y 0))) :
    TendstoUniformlyOn X Y atTop (Icc 0 T) := by
  refine tendstoUniformlyOn_of_distE (fun n t ht => (h n).gauss_eq ht)
    (fun t ht => h'.gauss_eq ht) h0 ?_
  obtain ⟨Γ, hΓ, hG', hev⟩ := exists_gauss_bound_of_tendsto h0
  obtain ⟨m, hm⟩ := eventually_atTop.1 hev
  have hd : Tendsto (fun n => distE (X n 0) (Y 0)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_iff_edist_tendsto_0.1 h0) (fun _ => zero_le) fun _ => distE_le_edist _ _
  rw [← tendsto_add_atTop_iff_nat m]
  exact solutionDT_stable hlam hT hΓ (fun n => h (n + m)) h' (fun n => hc (n + m)) hc'
    (fun n => hm _ (Nat.le_add_left _ _)) hG' ((tendsto_add_atTop_iff_nat m).2 hd)

theorem solutionDT_conserved {lam : ℝ} (hlam : 0 < lam) {X : ℝ → FEConfig}
    (h : IsSolutionDT lam (Ici 0) X) (hc : (X 0).IsCoulomb) : ∀ t ≥ 0,
      (X t).higgsEnergy lam = (X 0).higgsEnergy lam ∧ (X t).degree = (X 0).degree := by
  intro t ht
  obtain ⟨Z, hZ, hZ0, a, φ, Y, h1, -, h3⟩ := exists_solutionDT hlam hc
  have hT : 0 < t + 1 := by linarith
  have hu := unconditional_uniqueness_global hZ h hZ0
  refine conservation_of_limit hlam.le (fun n => h1 n (t + 1) hT) (fun r hr => ?_) t
    ⟨ht, by linarith⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h3 (t + 1) hT)
    (fun _ => zero_le) fun n => ?_
  rw [← distE_congr_right _ (hu r hr.1)]
  exact le_iSup₂ (f := fun t _ => distE (Y n t) (Z t)) r hr

end Magnetic
