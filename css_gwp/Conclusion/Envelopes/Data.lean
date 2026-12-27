module

public import css_gwp.Conclusion.Defs
public import css_gwp.Tension.Main.Transfer
import css_gwp.Tension.Main.Slices
import css_gwp.Caloric.TraceMap.Tools
import css_gwp.Conclusion.Basic

/-!
# Section 11: the data of a convergent sequence

For the data of a sequence of smooth solutions in caloric-temporal gauge which converge in `𝔈`:
uniform bounds, the Cauchy property, and the caloric extensions of the slices.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- A sequence which converges in `dist_𝔈` is a Cauchy sequence. -/
theorem weakStep_cauchy {Z : ℕ → FEConfig} {Y : FEConfig}
    (h : Tendsto (fun n => distE (Z n) Y) atTop (𝓝 0)) :
    Tendsto (fun p : ℕ × ℕ => distE (Z p.1) (Z p.2)) atTop (𝓝 0) := by
  rw [← prod_atTop_atTop_eq]
  have h1 := (h.comp tendsto_fst).add (h.comp (tendsto_snd (f := atTop) (g := atTop)))
  rw [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun p => ?_
  refine (distE_triangle _ Y _).trans (add_le_add le_rfl ?_)
  exact (distE_symm _ _).le

/-- The norms of a configuration which enter the uniform bounds. -/
private noncomputable def dataSize (X : FEConfig) : ℝ≥0∞ :=
  ∑ j, eLpNorm (X.Dφ j) 2 volume + eLpNorm X.F 2 volume +
    eLpNorm (fun x => 1 - ‖X.φ x‖ ^ 2) 2 volume + ∑ j, eLpNorm (X.dG j) 2 volume +
    ∑ k, eLpNorm (X.a k) 4 volume

private lemma dataSize_ne_top (X : FEConfig) : dataSize X ≠ ⊤ := by
  unfold dataSize
  refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
    ⟨ENNReal.add_ne_top.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact ENNReal.sum_ne_top.2 fun j _ => (X.memLp_Dφ j).eLpNorm_ne_top
  · exact ((X.memLp_da 0 1).sub (X.memLp_da 1 0)).eLpNorm_ne_top
  · exact X.memLp_charge.eLpNorm_ne_top
  · exact ENNReal.sum_ne_top.2 fun j _ => (X.memLp_dG j).eLpNorm_ne_top
  · exact ENNReal.sum_ne_top.2 fun k _ => (X.memLp_a k).eLpNorm_ne_top

private lemma eLpNorm_le_add_diff {E : Type*} [NormedAddCommGroup E] {f g : Plane → E} {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    eLpNorm f p volume ≤ eLpNorm g p volume + eLpNorm (fun x => f x - g x) p volume := by
  have e : f = g + fun x => f x - g x := by
    funext x; simp
  conv_lhs => rw [e]
  exact eLpNorm_add_le hp

private lemma dataSize_le (X Y : FEConfig) : dataSize X ≤ dataSize Y + 8 * distE X Y := by
  set D := distE X Y with hD
  have hDφ : distDφ X Y ≤ D := by
    rw [hD]; unfold distE; exact le_self_add.trans (le_self_add.trans le_self_add)
  have hG : distG X Y ≤ D := by
    rw [hD]; unfold distE; exact le_add_self.trans (le_self_add.trans le_self_add)
  have hA : distA X Y ≤ D := by
    rw [hD]; unfold distE; exact le_add_self.trans le_self_add
  have hF : eLpNorm (fun x => X.F x - Y.F x) 2 volume ≤ D := (eLpNorm_F_sub_le X Y).trans hA
  have hch : eLpNorm (fun x => (1 - ‖X.φ x‖ ^ 2) - (1 - ‖Y.φ x‖ ^ 2)) 2 volume ≤ 4 * D := by
    have e : (fun x => (1 - ‖X.φ x‖ ^ 2) - (1 - ‖Y.φ x‖ ^ 2)) =
        (2 : ℝ) • ((fun x => X.G x - Y.G x) + fun x => X.F x - Y.F x) := by
      funext x
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, FEConfig.G, gaussTension]
      ring
    rw [e, eLpNorm_const_smul, show ‖(2 : ℝ)‖ₑ = 2 by
      rw [← ofReal_norm, Real.norm_ofNat, ENNReal.ofReal_ofNat]]
    have h4 : (4 : ℝ≥0∞) * D = 2 * (D + D) := by ring
    rw [h4]
    refine mul_le_mul' le_rfl ((eLpNorm_add_le one_le_two).trans (add_le_add ?_ hF))
    exact le_self_add.trans hG
  have h1 : ∑ j, eLpNorm (X.Dφ j) 2 volume ≤ ∑ j, eLpNorm (Y.Dφ j) 2 volume + D := by
    refine (Finset.sum_le_sum fun j _ => eLpNorm_le_add_diff (g := Y.Dφ j) one_le_two).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add le_rfl hDφ
  have h2 : eLpNorm X.F 2 volume ≤ eLpNorm Y.F 2 volume + D :=
    (eLpNorm_le_add_diff one_le_two).trans (add_le_add le_rfl hF)
  have h3 : eLpNorm (fun x => 1 - ‖X.φ x‖ ^ 2) 2 volume ≤
      eLpNorm (fun x => 1 - ‖Y.φ x‖ ^ 2) 2 volume + 4 * D :=
    (eLpNorm_le_add_diff one_le_two).trans (add_le_add le_rfl hch)
  have h4 : ∑ j, eLpNorm (X.dG j) 2 volume ≤ ∑ j, eLpNorm (Y.dG j) 2 volume + D := by
    refine (Finset.sum_le_sum fun j _ => eLpNorm_le_add_diff (g := Y.dG j) one_le_two).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add le_rfl (le_add_self.trans hG)
  have h5 : ∑ k, eLpNorm (X.a k) 4 volume ≤ ∑ k, eLpNorm (Y.a k) 4 volume + D := by
    refine (Finset.sum_le_sum fun k _ =>
      eLpNorm_le_add_diff (g := Y.a k) (p := 4) (by norm_num)).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add le_rfl (le_self_add.trans hA)
  unfold dataSize
  refine (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5).trans_eq ?_
  ring

private lemma dataSize_bounded {Z : ℕ → FEConfig} {Y : FEConfig}
    (h : Tendsto (fun n => distE (Z n) Y) atTop (𝓝 0)) :
    ∃ Q : ℝ≥0, ∀ n, dataSize (Z n) ≤ Q := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually (ge_mem_nhds zero_lt_one))
  set B : ℝ≥0∞ := (∑ n ∈ Finset.range N, dataSize (Z n)) + (dataSize Y + 8) with hB
  have hBt : B ≠ ⊤ := ENNReal.add_ne_top.2
    ⟨ENNReal.sum_ne_top.2 fun n _ => dataSize_ne_top _,
      ENNReal.add_ne_top.2 ⟨dataSize_ne_top _, by simp⟩⟩
  refine ⟨B.toNNReal, fun n => ?_⟩
  rw [ENNReal.coe_toNNReal hBt]
  rcases lt_or_ge n N with hn | hn
  · exact (Finset.single_le_sum (f := fun n => dataSize (Z n)) (fun _ _ => zero_le)
      (Finset.mem_range.2 hn)).trans le_self_add
  · refine (dataSize_le (Z n) Y).trans (le_trans ?_ le_add_self)
    exact add_le_add le_rfl ((mul_le_mul' le_rfl (hN n hn)).trans_eq (mul_one _))

/-- The potentials in `L⁴` and the full energy are uniformly bounded along a sequence which
converges in `dist_𝔈`. -/
theorem weakStep_bounded {Z : ℕ → FEConfig} {Y : FEConfig} (lam : ℝ)
    (h : Tendsto (fun n => distE (Z n) Y) atTop (𝓝 0)) :
    ∃ K E : ℝ≥0, (∀ n, ∑ k, eLpNorm ((Z n).a k) 4 volume ≤ K) ∧
      ∀ n, (Z n).fullEnergy lam ≤ E := by
  obtain ⟨Q, hQ⟩ := dataSize_bounded h
  set E : ℝ≥0∞ := (∑ _j : Fin 2, (Q : ℝ≥0∞) ^ 2 + (Q : ℝ≥0∞) ^ 2 +
    ENNReal.ofReal (lam / 4) * (Q : ℝ≥0∞) ^ 2) / 2 + ∑ _j : Fin 2, (Q : ℝ≥0∞) ^ 2 with hE
  have hEt : E ≠ ⊤ := by
    have hq : (Q : ℝ≥0∞) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
    exact ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun _ _ => hq, hq⟩,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hq⟩) two_ne_zero,
      ENNReal.sum_ne_top.2 fun _ _ => hq⟩
  refine ⟨Q, E.toNNReal, fun n => le_add_self.trans (hQ n), fun n => ?_⟩
  rw [ENNReal.coe_toNNReal hEt]
  have hsz := hQ n
  unfold dataSize at hsz
  have h1 : ∀ j, eLpNorm ((Z n).Dφ j) 2 volume ≤ Q := fun j =>
    (Finset.single_le_sum (f := fun j => eLpNorm ((Z n).Dφ j) 2 volume) (fun _ _ => zero_le)
      (Finset.mem_univ j)).trans
      (le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans hsz))))
  have h2 : eLpNorm (Z n).F 2 volume ≤ Q :=
    le_add_self.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans hsz)))
  have h3 : eLpNorm (fun x => 1 - ‖(Z n).φ x‖ ^ 2) 2 volume ≤ Q :=
    le_add_self.trans (le_self_add.trans (le_self_add.trans hsz))
  have h4 : ∀ j, eLpNorm ((Z n).dG j) 2 volume ≤ Q := fun j =>
    (Finset.single_le_sum (f := fun j => eLpNorm ((Z n).dG j) 2 volume) (fun _ _ => zero_le)
      (Finset.mem_univ j)).trans (le_add_self.trans (le_self_add.trans hsz))
  unfold FEConfig.fullEnergy FEConfig.higgsEnergy
  refine add_le_add (ENNReal.div_le_div_right (add_le_add (add_le_add
    (Finset.sum_le_sum fun j _ => pow_le_pow_left' (h1 j) 2) (pow_le_pow_left' h2 2))
    (mul_le_mul' le_rfl (pow_le_pow_left' h3 2))) 2)
    (Finset.sum_le_sum fun j _ => pow_le_pow_left' (h4 j) 2)

/-- In caloric-temporal gauge the slice at every time is the caloric extension of its data. -/
theorem weakStep_slice {lam T S : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S) {A : DConn}
    {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig} (h : IsSmoothCT lam T S A φ X) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    ∃ (B : HConn) (ψ : HPlane → ℂ), IsSmoothExt lam S (X t 0) B ψ ∧
      IsSliceEq S B ψ (A.slice t) (dslice φ t) := by
  obtain ⟨B, ψ, h1, -, h3⟩ := h.dp.exists_sliceGauge hlam hT hS ht
  exact ⟨B, ψ, h1, h3 h.gauge.caloric⟩

end Magnetic
