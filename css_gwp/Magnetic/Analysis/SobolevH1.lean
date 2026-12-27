module

public import css_gwp.Magnetic.Analysis.WeakPartial
public import css_gwp.Magnetic.Analysis.H1Density
import css_gwp.Magnetic.Analysis.GNSobolev
import css_gwp.Magnetic.Analysis.Ladyzhenskaya
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Gagliardo–Nirenberg and Ladyzhenskaya inequalities on `H¹(ℝ²)`

The inequalities of `GNSobolev` / `Ladyzhenskaya` (stated for `C¹_c`) extended to
`u ∈ L²` with weak derivatives `g₀, g₁ ∈ L²` (`HasWeakPartial`), by `h1_density` and Fatou.
The size of the gradient is measured by `‖(‖g₀‖ + ‖g₁‖)‖_{L²}` (the `ℓ¹` combination, which
dominates the Euclidean one).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff NNReal

namespace Magnetic

/-- A bounded linear form on the plane is bounded by the sum of its two components. -/
lemma norm_le_partials (L : Plane →L[ℝ] ℂ) : ‖L‖ ≤ ‖L (e 0)‖ + ‖L (e 1)‖ := by
  refine L.opNorm_le_bound (by positivity) fun x => ?_
  have hx : x = x 0 • e 0 + x 1 • e 1 := by
    ext i; fin_cases i <;> simp [e]
  have h0 : ‖x 0‖ ≤ ‖x‖ := PiLp.norm_apply_le x 0
  have h1 : ‖x 1‖ ≤ ‖x‖ := PiLp.norm_apply_le x 1
  calc ‖L x‖ = ‖x 0 • L (e 0) + x 1 • L (e 1)‖ := by
        conv_lhs => rw [hx]
        simp
    _ ≤ ‖x 0‖ * ‖L (e 0)‖ + ‖x 1‖ * ‖L (e 1)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul]
    _ ≤ ‖x‖ * ‖L (e 0)‖ + ‖x‖ * ‖L (e 1)‖ := by gcongr
    _ = _ := by ring

private lemma tendsto_toReal_eLpNorm {F : Type*} [NormedAddCommGroup F] {f : ℕ → Plane → F}
    {u : Plane → F} (hf : ∀ n, MemLp (f n) 2 volume) (hu : MemLp u 2 volume)
    (h : Tendsto (fun n => eLpNorm (f n - u) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => (eLpNorm (f n) 2 volume).toReal) atTop (𝓝 (eLpNorm u 2 volume).toReal) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h0 : Tendsto (fun n => (eLpNorm (f n - u) 2 volume).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    rw [ENNReal.toReal_zero] at this
    exact this
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h0
  have hd := (hf n).sub hu
  have h1 : eLpNorm (f n) 2 volume ≤ eLpNorm u 2 volume + eLpNorm (f n - u) 2 volume := by
    calc _ = eLpNorm (u + (f n - u)) 2 volume := by congr 1; funext x; simp
      _ ≤ _ := eLpNorm_add_le (by norm_num)
  have h2 : eLpNorm u 2 volume ≤ eLpNorm (f n) 2 volume + eLpNorm (f n - u) 2 volume := by
    calc _ = eLpNorm (f n - (f n - u)) 2 volume := by congr 1; funext x; simp
      _ ≤ _ := eLpNorm_sub_le (by norm_num)
  have h1' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hu.eLpNorm_lt_top.ne, hd.eLpNorm_lt_top.ne⟩) h1
  have h2' := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨(hf n).eLpNorm_lt_top.ne, hd.eLpNorm_lt_top.ne⟩) h2
  rw [ENNReal.toReal_add hu.eLpNorm_lt_top.ne hd.eLpNorm_lt_top.ne] at h1'
  rw [ENNReal.toReal_add (hf n).eLpNorm_lt_top.ne hd.eLpNorm_lt_top.ne] at h2'
  rw [Real.dist_eq, abs_le]; constructor <;> linarith

/-- **Gagliardo–Nirenberg inequality on `H¹(ℝ²)`.** For `2 ≤ p < ∞` there is `C` such that for all
`u ∈ L²` with weak derivatives `g₀, g₁ ∈ L²`, `u ∈ L^p` and
`‖u‖_{L^p} ≤ C ‖u‖₂^{2/p} ‖ ‖g₀‖ + ‖g₁‖ ‖₂^{1-2/p}`. -/
theorem gagliardo_nirenberg_R2_H1 {p : ℝ} (hp : 2 ≤ p) :
    ∃ C : ℝ, ∀ (u : Plane → ℂ) (g : Fin 2 → Plane → ℂ), MemLp u 2 volume →
      (∀ j, MemLp (g j) 2 volume) → (∀ j, HasWeakPartial j u (g j)) →
      MemLp u (ENNReal.ofReal p) volume ∧
      (eLpNorm u (ENNReal.ofReal p) volume).toReal ≤
        C * (eLpNorm u 2 volume).toReal ^ (2 / p) *
          (eLpNorm (fun x => ‖g 0 x‖ + ‖g 1 x‖) 2 volume).toReal ^ (1 - 2 / p) := by
  obtain ⟨C, hC⟩ := gagliardo_nirenberg_R2 hp
  have hp0 : 0 < p := by linarith
  have hs : 0 ≤ 1 - 2 / p := by
    rw [sub_nonneg, div_le_one hp0]; exact hp
  refine ⟨max C 0, fun u g hu hg hw => ?_⟩
  obtain ⟨v, hv, hvu, hvg⟩ := h1_density hu hg hw
  set γ : Plane → ℝ := fun x => ‖g 0 x‖ + ‖g 1 x‖ with hγ
  set G : ℕ → Plane → ℝ := fun n x =>
    ‖fderiv ℝ (v n) x (e 0)‖ + ‖fderiv ℝ (v n) x (e 1)‖ with hG
  have hγm : MemLp γ 2 volume := (hg 0).norm.add (hg 1).norm
  have hvm : ∀ (q : ℝ≥0∞) n, MemLp (v n) q volume := fun q n =>
    (hv n).1.continuous.memLp_of_hasCompactSupport (hv n).2
  have hGc : ∀ n, Continuous (G n) := fun n => by
    have := (hv n).1.continuous_fderiv (by simp)
    simp only [hG]; fun_prop
  have hGm : ∀ n, MemLp (G n) 2 volume := fun n => by
    refine (hGc n).memLp_of_hasCompactSupport ?_
    refine ((hv n).2.fderiv ℝ).mono ?_
    intro x hx
    rw [Function.mem_support] at hx ⊢
    intro h0
    exact hx (by simp [hG, h0])
  -- convergence of the `L²` norms
  have ha := tendsto_toReal_eLpNorm (fun n => hvm 2 n) hu hvu
  have hGγ : Tendsto (fun n => eLpNorm (G n - γ) 2 volume) atTop (𝓝 0) := by
    have hD : ∀ j, Tendsto (fun n => eLpNorm (fun x => ‖fderiv ℝ (v n) x (e j) - g j x‖) 2
        volume) atTop (𝓝 0) := fun j => by
      refine (hvg j).congr (fun n => ?_)
      exact (eLpNorm_norm _ (((((hv n).1.continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable).sub (hg j).aestronglyMeasurable)).symm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hD 0).add (hD 1)) (fun n => zero_le) (fun n => ?_)
    refine le_trans (eLpNorm_mono_real
      (g := (fun x => ‖fderiv ℝ (v n) x (e 0) - g 0 x‖) +
        (fun x => ‖fderiv ℝ (v n) x (e 1) - g 1 x‖))
      ((hGc n).aestronglyMeasurable.sub hγm.aestronglyMeasurable) (fun x => ?_))
      (eLpNorm_add_le (by norm_num))
    have h0 := abs_norm_sub_norm_le (fderiv ℝ (v n) x (e 0)) (g 0 x)
    have h1 := abs_norm_sub_norm_le (fderiv ℝ (v n) x (e 1)) (g 1 x)
    simp only [Pi.sub_apply, Pi.add_apply, hG, hγ, Real.norm_eq_abs]
    rw [abs_le] at h0 h1 ⊢
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  have hb := tendsto_toReal_eLpNorm hGm hγm hGγ
  set a : ℕ → ℝ := fun n => (eLpNorm (v n) 2 volume).toReal with ha_def
  set b : ℕ → ℝ := fun n => (eLpNorm (G n) 2 volume).toReal with hb_def
  set B : ℕ → ℝ := fun n => max C 0 * a n ^ (2 / p) * b n ^ (1 - 2 / p) with hB
  set Bl : ℝ := max C 0 * (eLpNorm u 2 volume).toReal ^ (2 / p) *
    (eLpNorm γ 2 volume).toReal ^ (1 - 2 / p) with hBl
  have hBlim : Tendsto B atTop (𝓝 Bl) :=
    (tendsto_const_nhds.mul (ha.rpow_const (Or.inr (by positivity)))).mul
      (hb.rpow_const (Or.inr hs))
  have hB0 : ∀ n, 0 ≤ B n := fun n => by simp only [hB, ha_def, hb_def]; positivity
  have hBl0 : 0 ≤ Bl := by simp only [hBl]; positivity
  have hDv : ∀ n, (eLpNorm (fun x => fderiv ℝ (v n) x) 2 volume).toReal ≤ b n := fun n =>
    ENNReal.toReal_mono (hGm n).eLpNorm_lt_top.ne
      (eLpNorm_mono ((hv n).1.continuous_fderiv (by simp)).aestronglyMeasurable fun x =>
        (norm_le_partials _).trans (by rw [Real.norm_of_nonneg (by positivity)]))
  have hbd : ∀ n, eLpNorm (v n) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (B n) := fun n => by
    rw [ENNReal.le_ofReal_iff_toReal_le (hvm _ n).eLpNorm_lt_top.ne (hB0 n)]
    refine (hC (v n) ((hv n).1.of_le (by simp)) (hv n).2).trans ?_
    have hmax : C ≤ max C 0 := le_max_left _ _
    calc _ ≤ max C 0 * (eLpNorm (v n) 2 volume).toReal ^ (2 / p) *
          (eLpNorm (fun x => fderiv ℝ (v n) x) 2 volume).toReal ^ (1 - 2 / p) := by gcongr
      _ ≤ B n := by
        simp only [hB, ha_def]
        gcongr
        exact hDv n
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) hvu).exists_seq_tendsto_ae
  have hfatou := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal p) (μ := volume)
    (f := fun k => v (ns k)) (fun k => (hv _).1.continuous.aestronglyMeasurable) u
    hu.aestronglyMeasurable hae
  have hle : eLpNorm u (ENNReal.ofReal p) volume ≤ ENNReal.ofReal Bl := by
    refine hfatou.trans ?_
    calc _ ≤ atTop.liminf (fun k => ENNReal.ofReal (B (ns k))) :=
          liminf_le_liminf (Eventually.of_forall fun k => hbd _)
      _ = ENNReal.ofReal Bl :=
          (ENNReal.tendsto_ofReal (hBlim.comp hns.tendsto_atTop)).liminf_eq
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (by simpa using hp0)).2
    (hle.trans_lt ENNReal.ofReal_lt_top), ?_⟩
  exact ENNReal.toReal_le_of_le_ofReal hBl0 hle

/-- **Ladyzhenskaya's inequality on `H¹(ℝ²)`**: `‖u‖_{L⁴}² ≤ C ‖u‖₂ ‖ ‖g₀‖ + ‖g₁‖ ‖₂`
for `u ∈ L²` with weak derivatives `g₀, g₁ ∈ L²`. -/
theorem ladyzhenskaya_H1 :
    ∃ C : ℝ≥0, ∀ (u : Plane → ℂ) (g : Fin 2 → Plane → ℂ), MemLp u 2 volume →
      (∀ j, MemLp (g j) 2 volume) → (∀ j, HasWeakPartial j u (g j)) →
      eLpNorm u 4 volume ^ 2 ≤
        C * eLpNorm u 2 volume * eLpNorm (fun x => ‖g 0 x‖ + ‖g 1 x‖) 2 volume := by
  obtain ⟨C, hC⟩ := gagliardo_nirenberg_R2_H1 (p := 4) (by norm_num)
  refine ⟨Real.toNNReal (C ^ 2), fun u g hu hg hw => ?_⟩
  obtain ⟨hm, hineq⟩ := hC u g hu hg hw
  have h4 : ENNReal.ofReal 4 = 4 := by simp
  rw [h4] at hm hineq
  have hγm : MemLp (fun x => ‖g 0 x‖ + ‖g 1 x‖) 2 volume := (hg 0).norm.add (hg 1).norm
  set X := (eLpNorm u 4 volume).toReal with hX
  set a := (eLpNorm u 2 volume).toReal with ha
  set b := (eLpNorm (fun x => ‖g 0 x‖ + ‖g 1 x‖) 2 volume).toReal with hb
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have h1 : X ^ 2 ≤ C ^ 2 * a * b := by
    have h2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hineq 2
    refine h2.trans (le_of_eq ?_)
    have e1 : (a ^ ((2 : ℝ) / 4)) ^ 2 = a := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha0]; norm_num
    have e2 : (b ^ (1 - (2 : ℝ) / 4)) ^ 2 = b := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb0]; norm_num
    rw [mul_pow, mul_pow, e1, e2]
  have hfin : eLpNorm u 4 volume = ENNReal.ofReal X := (ENNReal.ofReal_toReal hm.eLpNorm_lt_top.ne).symm
  have hfa : eLpNorm u 2 volume = ENNReal.ofReal a := (ENNReal.ofReal_toReal hu.eLpNorm_lt_top.ne).symm
  have hfb : eLpNorm (fun x => ‖g 0 x‖ + ‖g 1 x‖) 2 volume = ENNReal.ofReal b :=
    (ENNReal.ofReal_toReal hγm.eLpNorm_lt_top.ne).symm
  rw [hfin, hfa, hfb, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
  rw [← ENNReal.ofReal, ← ENNReal.ofReal_mul (sq_nonneg C), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h1

end Magnetic
