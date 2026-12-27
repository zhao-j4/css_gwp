module

public import css_gwp.Continuation.Continuation.Config
public import css_gwp.Continuation.Continuation.Extension

/-!
# Uniqueness and the continuation criterion (Theorem 4.2)

Smooth solutions in DeTurck gauge with data in Coulomb gauge are unique, and such a solution on
`[0, T) × ℝ²` extends beyond the time `T` if `∫_0^T 𝓒[A(t), φ(t)] dt < ∞`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- Smooth solutions in DeTurck gauge with data in Coulomb gauge are unique
(Theorem 4.2 of the paper). -/
theorem smooth_unique {lam T : ℝ} {a b : Pot} {φ ψ : HPlane → ℂ} {X Y : ℝ → FEConfig}
    (h : IsSmoothSolution lam T (dtConn a) φ X) (h' : IsSmoothSolution lam T (dtConn b) ψ Y)
    (hC : (X 0).IsCoulomb) (ha : ∀ k x, a k (0, x) = b k (0, x))
    (hφ : ∀ x, φ (0, x) = ψ (0, x)) :
    ∀ t ∈ Icc 0 T, ∀ x, (∀ k, a k (t, x) = b k (t, x)) ∧ φ (t, x) = ψ (t, x) := by
  intro t ht x
  rcases (ht.1.trans ht.2).eq_or_lt with hT | hT
  · obtain rfl : t = 0 := le_antisymm (hT ▸ ht.2) ht.1
    exact ⟨fun k => ha k x, hφ x⟩
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hYa : (Y 0).a = (X 0).a := by
    funext k y
    rw [h'.slice_a 0 h0 k, h.slice_a 0 h0 k]
    simp only [dtConn_apply_ex]
    exact (ha k y).symm
  have hYφ : (Y 0).φ = (X 0).φ := by
    funext y
    rw [h'.slice_φ 0 h0, h.slice_φ 0 h0]
    exact (hφ y).symm
  have hCY : (Y 0).IsCoulomb := FEConfig.IsCoulomb.congr hC fun k => by rw [hYa]
  obtain ⟨hX₀, hp, heq⟩ := h.isAffinePath hT hC
  obtain ⟨-, hp', heq'⟩ := h'.isAffinePath hT hCY
  have hq : IsAffinePath T (X 0) b ψ := by
    refine ⟨fun k => ?_, ?_⟩
    · have h1 := hp'.a k
      rwa [hYa] at h1
    · have h1 := hp'.φ
      rwa [hYφ] at h1
  exact IsAffinePath.unique hT hX₀ hp hq heq heq' ha hφ t ht x

/-- **Continuation criterion** (4.2) of Theorem 4.2: a smooth solution on `[0, T) × ℝ²` in DeTurck
gauge with data in Coulomb gauge extends to a smooth solution on `[0, T'] × ℝ²` for some `T' > T` if
`∫_0^T 𝓒[A(t), φ(t)] dt < ∞`. -/
theorem continuation_criterion {lam T : ℝ} (hT : 0 < T) {a : Pot} {φ : HPlane → ℂ}
    {X : ℝ → FEConfig} (h : ∀ S ∈ Ioo 0 T, IsSmoothSolution lam S (dtConn a) φ X)
    (hC : (X 0).IsCoulomb) (hint : ∫⁻ t in Ioo 0 T, controlAt (dtConn a) φ t < ⊤) :
    ∃ T' > T, ∃ (a' : Pot) (φ' : HPlane → ℂ) (X' : ℝ → FEConfig),
      IsSmoothSolution lam T' (dtConn a') φ' X' ∧
      ∀ t ∈ Ico 0 T, ∀ x, (∀ k, a' k (t, x) = a k (t, x)) ∧ φ' (t, x) = φ (t, x) := by
  have haff : ∀ S ∈ Ioo 0 T, IsBackground (X 0) ∧ IsAffinePath S (X 0) a φ ∧
      ∀ z ∈ slab S, SolvesCSSDT lam a φ z := fun S hS => (h S hS).isAffinePath hS.1 hC
  have hX₀ : IsBackground (X 0) := (haff (T / 2) ⟨half_pos hT, half_lt_self hT⟩).1
  have heq : ∀ z ∈ slab T, SolvesCSSDT lam a φ z := by
    intro z hz
    have h1 := hz.1.1
    have h2 := hz.1.2
    refine (haff ((z.1 + T) / 2) ⟨by linarith, by linarith⟩).2.2 z ⟨⟨h1, ?_⟩, hz.2⟩
    linarith
  obtain ⟨T₀, C, hT₀, -, hext⟩ := exists_extension_of_control_le lam
  set B : ℝ := (∫⁻ t in Ioo 0 T, controlAt (dtConn a) φ t).toReal with hB
  have hbound : ∀ R ∈ Ioo 0 T,
      ∫⁻ r in Ioo 0 R, controlAt (dtConn a) φ r ≤ ENNReal.ofReal B := by
    intro R hR
    rw [hB, ENNReal.ofReal_toReal hint.ne]
    exact lintegral_mono_set (Ioo_subset_Ioo_right hR.2.le)
  obtain ⟨a', φ', hp, heq', hag⟩ := hext (X 0) a φ T B hX₀ hT (fun R hR => (haff R hR).2.1) heq
    hbound ENNReal.toReal_nonneg
  set τ : ℝ := T₀ (8 * (energyAt 3 (dtConn a) φ 0 * Real.exp (C * B)) + 1)
  have hτ : 0 < τ := hT₀ _
  obtain ⟨X', hX'⟩ := isSmoothSolution_of_path (by linarith) hX₀ hp heq'
  exact ⟨T + τ / 2, by linarith, a', φ', X', hX', hag⟩

end Magnetic
