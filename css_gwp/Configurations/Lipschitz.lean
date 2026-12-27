module

public import css_gwp.Configurations.Lipschitz.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Lipschitz bounds for the charge density, the curvature and the covariant derivative

The estimates (B.3)-(B.8) of Appendix B, "Comparing magnetic derivatives". The estimate (B.8)
has the summand `1` in the constant; `covD_lipschitz_affine_needs_one` shows that it cannot be
omitted.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

open Lipschitz

open Lipschitz

public section

/-- **(B.3).** `‖|Φ|² - |Ψ|²‖₂ ≤ C (‖Φ‖_{L⁴+L^∞} + ‖Ψ‖_{L⁴+L^∞}) ‖Φ - Ψ‖_{H¹}`. -/
theorem charge_lipschitz : ∃ C : ℝ≥0, ∀ (Φ Ψ : Plane → ℂ) (Z : List (Fin 2) → Plane → ℂ),
    AEStronglyMeasurable Φ volume → AEStronglyMeasurable Ψ volume →
    IsWeakJet 1 (fun x => Φ x - Ψ x) Z →
    eLpNorm (fun x => ‖Φ x‖ ^ 2 - ‖Ψ x‖ ^ 2) 2 volume ≤
      C * (normSum 4 ⊤ Φ + normSum 4 ⊤ Ψ) * sobNorm Z 1 := by
  obtain ⟨C, h1, hC⟩ := ladyzhenskaya_jet
  refine ⟨C, fun Φ Ψ Z hΦ hΨ hZ => ?_⟩
  have hC1 : (1 : ℝ≥0∞) ≤ C := by exact_mod_cast h1
  have h4 := hC _ _ hZ
  have h2 : eLpNorm (fun x => Φ x - Ψ x) 2 volume ≤ C * sobNorm Z 1 :=
    (nil_le_sobNorm hZ).trans (le_mul_of_one_le_left' hC1)
  have hw : AEStronglyMeasurable (fun x => Φ x - Ψ x) volume := hΦ.sub hΨ
  refine (charge_split hΦ hΨ (w := fun x => Φ x - Ψ x) fun _ => rfl).trans ?_
  refine (add_le_add (mul_le_normSum hΦ hw h4 h2) (mul_le_normSum hΨ hw h4 h2)).trans_eq ?_
  ring

/-- **(B.4).** The Lipschitz bound for `|Φ₀ + u|²` in `u ∈ H¹`. -/
theorem charge_lipschitz_affine : ∃ C : ℝ≥0, ∀ (Φ₀ u v : Plane → ℂ)
    (Zu Zv : List (Fin 2) → Plane → ℂ), AEStronglyMeasurable Φ₀ volume →
    IsWeakJet 1 u Zu → IsWeakJet 1 v Zv →
    eLpNorm (fun x => ‖Φ₀ x + u x‖ ^ 2 - ‖Φ₀ x + v x‖ ^ 2) 2 volume ≤
      C * (normSum 4 ⊤ Φ₀ + sobNorm Zu 1 + sobNorm Zv 1) *
        sobNorm (fun J x => Zu J x - Zv J x) 1 := by
  obtain ⟨C, h1, hC⟩ := ladyzhenskaya_jet
  refine ⟨2 * C ^ 2, fun Φ₀ u v Zu Zv h0 hu hv => ?_⟩
  have hC1 : (1 : ℝ≥0∞) ≤ C := by exact_mod_cast h1
  have hZ := Lipschitz.sub hu hv
  set D := sobNorm (fun J x => Zu J x - Zv J x) 1
  set w : Plane → ℂ := fun x => u x - v x with hw
  have hwm : AEStronglyMeasurable w volume := aesm hZ
  have h4 : eLpNorm w 4 volume ≤ C * D := hC _ _ hZ
  have h2 : eLpNorm w 2 volume ≤ C * D := (nil_le_sobNorm hZ).trans (le_mul_of_one_le_left' hC1)
  have hum := aesm hu
  have hvm := aesm hv
  have hA : ∀ (z : Plane → ℂ) (Y : List (Fin 2) → Plane → ℂ), IsWeakJet 1 z Y →
      eLpNorm (fun x => ‖Φ₀ x + z x‖ * ‖w x‖) 2 volume ≤
        normSum 4 ⊤ Φ₀ * (C * D) + (C * sobNorm Y 1) * (C * D) := by
    intro z Y hz
    have hzm := aesm hz
    have hm1 : AEStronglyMeasurable (fun x => ‖Φ₀ x‖ * ‖w x‖) volume := h0.norm.mul hwm.norm
    have hm2 : AEStronglyMeasurable (fun x => ‖z x‖ * ‖w x‖) volume := hzm.norm.mul hwm.norm
    have hm : AEStronglyMeasurable (fun x => ‖Φ₀ x + z x‖ * ‖w x‖) volume :=
      (h0.add hzm).norm.mul hwm.norm
    have hle : eLpNorm (fun x => ‖Φ₀ x + z x‖ * ‖w x‖) 2 volume ≤
        eLpNorm (fun x => ‖Φ₀ x‖ * ‖w x‖ + ‖z x‖ * ‖w x‖) 2 volume := by
      refine eLpNorm_mono hm fun x => ?_
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← add_mul]
      exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
    refine hle.trans ((eLpNorm_add_le (f := fun x => ‖Φ₀ x‖ * ‖w x‖)
      (g := fun x => ‖z x‖ * ‖w x‖) one_le_two).trans (add_le_add ?_ ?_))
    · exact mul_le_normSum h0 hwm h4 h2
    · exact (mul_le_L4 hzm hwm).trans (mul_le_mul' (hC _ _ hz) h4)
  have hsplit := charge_split (Φ := fun x => Φ₀ x + u x) (Ψ := fun x => Φ₀ x + v x) (w := w)
    (h0.add hum) (h0.add hvm) (fun x => by simp only [hw]; ring)
  refine hsplit.trans ((add_le_add (hA u Zu hu) (hA v Zv hv)).trans ?_)
  set N := normSum 4 ⊤ Φ₀
  set Su := sobNorm Zu 1
  set Sv := sobNorm Zv 1
  have hN : N * (C * D) ≤ (C : ℝ≥0∞) ^ 2 * N * D := by
    calc N * (C * D) = C * N * D := by ring
      _ ≤ (C : ℝ≥0∞) ^ 2 * N * D := by
        gcongr
        exact le_self_pow hC1 two_ne_zero
  have hS : ∀ S : ℝ≥0∞, C * S * (C * D) = (C : ℝ≥0∞) ^ 2 * S * D := fun S => by ring
  rw [hS, hS]
  refine (add_le_add (add_le_add hN le_rfl) (add_le_add hN le_rfl)).trans ?_
  push_cast
  calc (C : ℝ≥0∞) ^ 2 * N * D + (C : ℝ≥0∞) ^ 2 * Su * D +
        ((C : ℝ≥0∞) ^ 2 * N * D + (C : ℝ≥0∞) ^ 2 * Sv * D)
      = (C : ℝ≥0∞) ^ 2 * (N + Su + (N + Sv)) * D := by ring
    _ ≤ (C : ℝ≥0∞) ^ 2 * (2 * (N + Su + Sv)) * D := by
        gcongr
        rw [two_mul]
        exact add_le_add le_self_add (add_le_add (le_self_add.trans le_rfl) le_rfl)
    _ = 2 * (C : ℝ≥0∞) ^ 2 * (N + Su + Sv) * D := by ring

/-- **(B.5).** The curvature is Lipschitz from `∇A ∈ L²` to `L²`; here `da j k = ∂_j A_k`. -/
theorem curl_lipschitz (da db : Fin 2 → Fin 2 → Plane → ℝ)
    (hm : ∀ j k, AEStronglyMeasurable (fun x => da j k x - db j k x) volume) :
    eLpNorm (fun x => (da 0 1 x - da 1 0 x) - (db 0 1 x - db 1 0 x)) 2 volume ≤
      ∑ j, ∑ k, eLpNorm (fun x => da j k x - db j k x) 2 volume := by
  have _ := hm
  have h : (fun x => (da 0 1 x - da 1 0 x) - (db 0 1 x - db 1 0 x)) =
      fun x => (da 0 1 x - db 0 1 x) - (da 1 0 x - db 1 0 x) := by
    funext x; ring
  rw [h]
  refine (eLpNorm_sub_le (f := fun x => da 0 1 x - db 0 1 x)
    (g := fun x => da 1 0 x - db 1 0 x) one_le_two).trans ?_
  simp only [Fin.sum_univ_two]
  exact add_le_add le_add_self le_self_add

/-- **(B.6).** The curvature of perturbations `a, b` of a fixed connection. -/
theorem curl_lipschitz_affine (da₀ da db : Fin 2 → Fin 2 → Plane → ℝ)
    (V : Fin 2 → List (Fin 2) → Plane → ℝ) (hV : ∀ j k, V k [j] = fun x => da j k x - db j k x)
    (hm : ∀ j k, AEStronglyMeasurable (V k [j]) volume) :
    eLpNorm (fun x => ((da₀ 0 1 x + da 0 1 x) - (da₀ 1 0 x + da 1 0 x)) -
        ((da₀ 0 1 x + db 0 1 x) - (da₀ 1 0 x + db 1 0 x))) 2 volume ≤ ∑ k, sobNorm (V k) 1 := by
  have _ := hm
  have h : (fun x => ((da₀ 0 1 x + da 0 1 x) - (da₀ 1 0 x + da 1 0 x)) -
      ((da₀ 0 1 x + db 0 1 x) - (da₀ 1 0 x + db 1 0 x))) =
      fun x => V 1 [0] x - V 0 [1] x := by
    funext x
    rw [hV, hV]; ring
  rw [h, Fin.sum_univ_two, add_comm (sobNorm (V 0) 1)]
  exact (eLpNorm_sub_le (f := V 1 [0]) (g := V 0 [1]) one_le_two).trans
    (add_le_add (single_le_sobNorm (V 1) 0) (single_le_sobNorm (V 0) 1))

/-- **(B.7).** Lipschitz bound for `(A, Φ) ↦ 𝐃_A Φ`. -/
theorem covD_lipschitz : ∃ C : ℝ≥0, ∀ (a b : Fin 2 → Plane → ℝ) (Φ Ψ : Plane → ℂ)
    (UΦ UΨ : Fin 2 → Plane → ℂ) (V : Fin 2 → List (Fin 2) → Plane → ℝ)
    (Z : List (Fin 2) → Plane → ℂ), (∀ k, AEStronglyMeasurable (b k) volume) →
    AEStronglyMeasurable Φ volume →
    (∀ j, HasWeakCovD univ (conn a) (e j) Φ (UΦ j)) →
    (∀ j, HasWeakCovD univ (conn b) (e j) Ψ (UΨ j)) →
    (∀ k, IsWeakJet 1 (fun x => a k x - b k x) (V k)) → IsWeakJet 1 (fun x => Φ x - Ψ x) Z →
    ∑ j, eLpNorm (fun x => UΦ j x - UΨ j x) 2 volume ≤
      C * (1 + normSum 4 ⊤ Φ + ∑ k, eLpNorm (b k) 4 volume) *
        (∑ k, sobNorm (V k) 1 + sobNorm Z 1) := by
  obtain ⟨C, h1, hC⟩ := ladyzhenskaya_jet
  obtain ⟨C', h1', hC'⟩ := ladyzhenskaya_jet_real
  set K : ℝ≥0 := max C C' with hK
  refine ⟨2 * K, fun a b Φ Ψ UΦ UΨ V Z hb hΦ hUΦ hUΨ hV hZ => ?_⟩
  have hK1 : (1 : ℝ≥0∞) ≤ K := by exact_mod_cast h1.trans (le_max_left _ _)
  have hCK : (C : ℝ≥0∞) ≤ K := by exact_mod_cast le_max_left C C'
  have hC'K : (C' : ℝ≥0∞) ≤ K := by exact_mod_cast le_max_right C C'
  set N := normSum 4 ⊤ Φ
  set SV := ∑ k, sobNorm (V k) 1 with hSV
  set SZ := sobNorm Z 1
  set B := ∑ k, eLpNorm (b k) 4 volume with hB
  have hwm : AEStronglyMeasurable (fun x => Φ x - Ψ x) volume := aesm hZ
  have hj : ∀ j, eLpNorm (fun x => UΦ j x - UΨ j x) 2 volume ≤
      SZ + N * (K * sobNorm (V j) 1) + eLpNorm (b j) 4 volume * (K * SZ) := by
    intro j
    have hδm : AEStronglyMeasurable (fun x => a j x - b j x) volume := aesm (hV j)
    refine (three_le (Z := Z [j]) (aesm_ofReal_mul hδm hΦ) (aesm_ofReal_mul (hb j) hwm)
      (covD_diff (hUΦ j) (hUΨ j) (weakDeriv hZ j))).trans ?_
    refine add_le_add (add_le_add (single_le_sobNorm Z j) ?_) ?_
    · rw [norm_ofReal_mul hδm hΦ]
      refine mul_le_normSum hΦ hδm ((hC' _ _ (hV j)).trans (mul_le_mul' hC'K le_rfl)) ?_
      exact (nil_le_sobNorm (hV j)).trans (le_mul_of_one_le_left' hK1)
    · rw [norm_ofReal_mul (hb j) hwm]
      have e1 : (fun x => ‖Φ x - Ψ x‖ * ‖b j x‖) = fun x => ‖b j x‖ * ‖Φ x - Ψ x‖ := by
        funext x; ring
      rw [e1]
      exact (mul_le_L4 (hb j) hwm).trans
        (mul_le_mul' le_rfl ((hC _ _ hZ).trans (mul_le_mul' hCK le_rfl)))
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  have hsum : ∑ j, (SZ + N * (K * sobNorm (V j) 1) + eLpNorm (b j) 4 volume * (K * SZ))
      = SZ + SZ + K * N * SV + K * B * SZ := by
    simp only [hSV, hB, Fin.sum_univ_two]
    ring
  rw [hsum, ENNReal.coe_mul, ENNReal.coe_ofNat]
  exact arith hK1 N B SV SZ

/-- **(B.8)**. -/
theorem covD_lipschitz_affine : ∃ C : ℝ≥0, ∀ (a₀ a b : Fin 2 → Plane → ℝ) (Φ₀ u v : Plane → ℂ)
    (UΦ UΨ : Fin 2 → Plane → ℂ) (V : Fin 2 → List (Fin 2) → Plane → ℝ)
    (Z : List (Fin 2) → Plane → ℂ), (∀ k, AEStronglyMeasurable (a₀ k) volume) →
    (∀ k, AEStronglyMeasurable (b k) volume) → AEStronglyMeasurable Φ₀ volume →
    AEStronglyMeasurable u volume →
    (∀ j, HasWeakCovD univ (conn fun k x => a₀ k x + a k x) (e j) (fun x => Φ₀ x + u x) (UΦ j)) →
    (∀ j, HasWeakCovD univ (conn fun k x => a₀ k x + b k x) (e j) (fun x => Φ₀ x + v x) (UΨ j)) →
    (∀ k, IsWeakJet 1 (fun x => a k x - b k x) (V k)) → IsWeakJet 1 (fun x => u x - v x) Z →
    ∑ j, eLpNorm (fun x => UΦ j x - UΨ j x) 2 volume ≤
      C * (1 + normSum 4 ⊤ Φ₀ + ∑ k, eLpNorm (a₀ k) 4 volume + eLpNorm u 4 volume +
        ∑ k, eLpNorm (b k) 4 volume) * (∑ k, sobNorm (V k) 1 + sobNorm Z 1) := by
  obtain ⟨C, h1, hC⟩ := ladyzhenskaya_jet
  obtain ⟨C', h1', hC'⟩ := ladyzhenskaya_jet_real
  set K : ℝ≥0 := max C C' with hK
  refine ⟨2 * K, fun a₀ a b Φ₀ u v UΦ UΨ V Z ha₀ hb hΦ hu hUΦ hUΨ hV hZ => ?_⟩
  have hK1 : (1 : ℝ≥0∞) ≤ K := by exact_mod_cast h1.trans (le_max_left _ _)
  have hCK : (C : ℝ≥0∞) ≤ K := by exact_mod_cast le_max_left C C'
  have hC'K : (C' : ℝ≥0∞) ≤ K := by exact_mod_cast le_max_right C C'
  set N := normSum 4 ⊤ Φ₀
  set Nu := eLpNorm u 4 volume
  set SV := ∑ k, sobNorm (V k) 1 with hSV
  set SZ := sobNorm Z 1
  set A := ∑ k, eLpNorm (a₀ k) 4 volume with hA
  set B := ∑ k, eLpNorm (b k) 4 volume with hB
  have hwm : AEStronglyMeasurable (fun x => u x - v x) volume := aesm hZ
  have hw4 : eLpNorm (fun x => u x - v x) 4 volume ≤ K * SZ :=
    (hC _ _ hZ).trans (mul_le_mul' hCK le_rfl)
  have hj : ∀ j, eLpNorm (fun x => UΦ j x - UΨ j x) 2 volume ≤
      SZ + (N * (K * sobNorm (V j) 1) + Nu * (K * sobNorm (V j) 1)) +
        (eLpNorm (a₀ j) 4 volume * (K * SZ) + eLpNorm (b j) 4 volume * (K * SZ)) := by
    intro j
    have hδm : AEStronglyMeasurable (fun x => a j x - b j x) volume := aesm (hV j)
    have hcm : AEStronglyMeasurable (fun x => a₀ j x + b j x) volume := (ha₀ j).add (hb j)
    have hfm : AEStronglyMeasurable (fun x => Φ₀ x + u x) volume := hΦ.add hu
    have hδ4 : eLpNorm (fun x => a j x - b j x) 4 volume ≤ K * sobNorm (V j) 1 :=
      (hC' _ _ (hV j)).trans (mul_le_mul' hC'K le_rfl)
    have hδ2 : eLpNorm (fun x => a j x - b j x) 2 volume ≤ K * sobNorm (V j) 1 :=
      (nil_le_sobNorm (hV j)).trans (le_mul_of_one_le_left' hK1)
    have hdiff := covD_diff (hUΦ j) (hUΨ j) (Zj := Z [j]) (by
      have : (fun x => (Φ₀ x + u x) - (Φ₀ x + v x)) = fun x => u x - v x := by
        funext x; ring
      rw [this]
      exact weakDeriv hZ j)
    have hdiff' : (fun x => UΦ j x - UΨ j x) =ᵐ[volume] fun x =>
        Z [j] x - Complex.I * (((a j x - b j x : ℝ) : ℂ) * (Φ₀ x + u x)) -
          Complex.I * (((a₀ j x + b j x : ℝ) : ℂ) * (u x - v x)) := by
      filter_upwards [hdiff] with x hx
      rw [hx]
      push_cast
      ring
    refine (three_le (Z := Z [j]) (aesm_ofReal_mul hδm hfm)
      (aesm_ofReal_mul hcm hwm) hdiff').trans ?_
    refine add_le_add (add_le_add (single_le_sobNorm Z j) ?_) ?_
    · rw [norm_ofReal_mul hδm hfm]
      have hm : AEStronglyMeasurable (fun x => ‖Φ₀ x + u x‖ * ‖a j x - b j x‖) volume :=
        hfm.norm.mul hδm.norm
      have hle : eLpNorm (fun x => ‖Φ₀ x + u x‖ * ‖a j x - b j x‖) 2 volume ≤
          eLpNorm (fun x => ‖Φ₀ x‖ * ‖a j x - b j x‖ + ‖u x‖ * ‖a j x - b j x‖) 2 volume := by
        refine eLpNorm_mono hm fun x => ?_
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
          Real.norm_of_nonneg (add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))), ← add_mul]
        exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
      refine hle.trans ((eLpNorm_add_le (f := fun x => ‖Φ₀ x‖ * ‖a j x - b j x‖)
        (g := fun x => ‖u x‖ * ‖a j x - b j x‖) one_le_two).trans (add_le_add ?_ ?_))
      · exact mul_le_normSum hΦ hδm hδ4 hδ2
      · exact (mul_le_L4 hu hδm).trans (mul_le_mul' le_rfl hδ4)
    · rw [norm_ofReal_mul hcm hwm]
      have hm : AEStronglyMeasurable (fun x => ‖u x - v x‖ * ‖a₀ j x + b j x‖) volume :=
        hwm.norm.mul hcm.norm
      have hle : eLpNorm (fun x => ‖u x - v x‖ * ‖a₀ j x + b j x‖) 2 volume ≤
          eLpNorm (fun x => ‖a₀ j x‖ * ‖u x - v x‖ + ‖b j x‖ * ‖u x - v x‖) 2 volume := by
        refine eLpNorm_mono hm fun x => ?_
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
          Real.norm_of_nonneg (add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))), ← add_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
      refine hle.trans ((eLpNorm_add_le (f := fun x => ‖a₀ j x‖ * ‖u x - v x‖)
        (g := fun x => ‖b j x‖ * ‖u x - v x‖) one_le_two).trans (add_le_add ?_ ?_))
      · exact (mul_le_L4 (ha₀ j) hwm).trans (mul_le_mul' le_rfl hw4)
      · exact (mul_le_L4 (hb j) hwm).trans (mul_le_mul' le_rfl hw4)
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  have hsum : ∑ j, (SZ + (N * (K * sobNorm (V j) 1) + Nu * (K * sobNorm (V j) 1)) +
        (eLpNorm (a₀ j) 4 volume * (K * SZ) + eLpNorm (b j) 4 volume * (K * SZ)))
      = SZ + SZ + K * (N + Nu) * SV + K * (A + B) * SZ := by
    simp only [hSV, hA, hB, Fin.sum_univ_two]
    ring
  have hP : 1 + N + A + Nu + B = 1 + (N + Nu) + (A + B) := by ring
  rw [hsum, ENNReal.coe_mul, ENNReal.coe_ofNat, hP]
  exact arith hK1 (N + Nu) (A + B) SV SZ

/-- The constant of (B.8) needs the summand `1`: without it the estimate fails. -/
theorem covD_lipschitz_affine_needs_one : ¬ ∃ C : ℝ≥0, ∀ (a₀ a b : Fin 2 → Plane → ℝ)
    (Φ₀ u v : Plane → ℂ) (UΦ UΨ : Fin 2 → Plane → ℂ) (V : Fin 2 → List (Fin 2) → Plane → ℝ)
    (Z : List (Fin 2) → Plane → ℂ), (∀ k, AEStronglyMeasurable (a₀ k) volume) →
    (∀ k, AEStronglyMeasurable (b k) volume) → AEStronglyMeasurable Φ₀ volume →
    AEStronglyMeasurable u volume →
    (∀ j, HasWeakCovD univ (conn fun k x => a₀ k x + a k x) (e j) (fun x => Φ₀ x + u x) (UΦ j)) →
    (∀ j, HasWeakCovD univ (conn fun k x => a₀ k x + b k x) (e j) (fun x => Φ₀ x + v x) (UΨ j)) →
    (∀ k, IsWeakJet 1 (fun x => a k x - b k x) (V k)) → IsWeakJet 1 (fun x => u x - v x) Z →
    ∑ j, eLpNorm (fun x => UΦ j x - UΨ j x) 2 volume ≤
      C * (normSum 4 ⊤ Φ₀ + ∑ k, eLpNorm (a₀ k) 4 volume + eLpNorm u 4 volume +
        ∑ k, eLpNorm (b k) 4 volume) * (∑ k, sobNorm (V k) 1 + sobNorm Z 1) := by
  rintro ⟨C, h⟩
  set β : ContDiffBump (0 : Plane) := ⟨1, 2, one_pos, one_lt_two⟩ with hβ
  set v : Plane → ℂ := fun x => (β x : ℂ) with hv
  have hvs : ContDiff ℝ ∞ v := Complex.ofRealCLM.contDiff.comp β.contDiff
  have hwv : ∀ j, HasWeakDeriv univ (e j) v (fun x => fderiv ℝ v x (e j)) := fun j =>
    hasWeakDeriv_of_contDiffOn isOpen_univ
      (hvs.of_le (by exact_mod_cast le_top)).contDiffOn (e j)
  set Z : List (Fin 2) → Plane → ℂ := fun J x => match J with
    | [] => -v x
    | j :: _ => -fderiv ℝ v x (e j) with hZ
  have key := h 0 0 0 0 0 v 0 (fun j x => fderiv ℝ v x (e j)) 0 Z
    (fun _ => aestronglyMeasurable_const) (fun _ => aestronglyMeasurable_const)
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun j => by
      have h0 : ∀ x, conn (fun (_ : Fin 2) (_ : Plane) => (0 : ℝ) + 0) x (e j) = 0 := fun x => by
        simp [conn]
      simp only [Pi.zero_apply, add_zero] at h0 ⊢
      simp only [HasWeakCovD, h0, Complex.ofReal_zero, mul_zero, add_zero]
      exact ⟨locallyIntegrableOn_zero, HasWeakDeriv.zero⟩)
    (fun j => by
      have h0 : ∀ x, conn (fun (_ : Fin 2) (_ : Plane) => (0 : ℝ) + 0) x (e j) = 0 := fun x => by
        simp [conn]
      simp only [Pi.zero_apply, zero_add] at h0 ⊢
      simp only [HasWeakCovD, h0, Complex.ofReal_zero, zero_mul, mul_zero, add_zero]
      exact ⟨locallyIntegrableOn_zero, hwv j⟩)
    (fun _ => ⟨by simp [Pi.zero_def], fun j J _ => by
      simpa [Pi.zero_def] using HasWeakDeriv.zero⟩)
    ⟨by
      funext x
      simp [hZ], fun j J hJ => by
      have : J = [] := List.length_eq_zero_iff.1 (by omega)
      subst this
      simpa only [hZ, Pi.zero_apply, zero_sub] using (hwv j).neg⟩
  have hN : normSum 4 ⊤ (0 : Plane → ℂ) = 0 :=
    le_antisymm ((iInf_le _ 0).trans (by simp [Pi.zero_def])) bot_le
  simp only [hN, Pi.zero_apply, eLpNorm_zero, Finset.sum_const_zero, add_zero,
    mul_zero, zero_mul, nonpos_iff_eq_zero, Finset.sum_eq_zero_iff, Finset.mem_univ,
    true_implies, zero_sub] at key
  have hd : ∀ j x, fderiv ℝ v x (e j) = 0 := by
    intro j
    have hc : Continuous fun x => fderiv ℝ v x (e j) :=
      (hvs.continuous_fderiv (by simp)).clm_apply continuous_const
    have h0 := (eLpNorm_eq_zero_iff two_ne_zero).1 (key j)
    have h1 : (fun x => fderiv ℝ v x (e j)) =ᵐ[volume] fun _ => (0 : ℂ) := by
      filter_upwards [h0] with x hx
      simpa using hx
    exact congrFun ((hc.ae_eq_iff_eq volume continuous_const).1 h1)
  have hf : ∀ x, fderiv ℝ v x = 0 := by
    intro x
    refine ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext fun j => ?_)
    have : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis j = e j := by simp [e]
    rw [this]
    exact hd j x
  have hcon := is_const_of_fderiv_eq_zero (hvs.differentiable (by simp)) hf 0 ((3 : ℝ) • e 0)
  have h1 : v 0 = 1 := by
    have : β 0 = 1 := β.one_of_mem_closedBall (by simp [hβ])
    simp [hv, this]
  have h2 : v ((3 : ℝ) • e 0) = 0 := by
    have : β ((3 : ℝ) • e 0) = 0 := by
      refine β.zero_of_le_dist ?_
      rw [dist_zero_right, norm_smul]
      norm_num [hβ, e]
    simp [hv, this]
  rw [h1, h2] at hcon
  exact one_ne_zero hcon

end

end Magnetic
