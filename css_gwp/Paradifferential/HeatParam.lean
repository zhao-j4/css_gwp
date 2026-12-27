module

public import css_gwp.Paradifferential.HeatParam.Closure
public import css_gwp.Paradifferential.HeatParam.Estimates

/-!
# The linear heat equation with complex first order coefficients, with a parameter

`exists_heat_param`: existence in `C^∞([0, S] × [0, T]; H^∞)` for
`∂_s u = Δu + b^k ∂_k u + c u + f`, `u(0) = 0`, with `b^k`, `c` in `CbBox`. The solution is the
limit of the Picard iteration of `css_gwp.Paradifferential.HeatParam.Estimates`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace Magnetic

open Magnetic.HeatParam

/-- The linear heat equation in `s` with bounded smooth complex coefficients, with zero data at
`s = 0`, depending smoothly on the parameter `t`. -/
theorem exists_heat_param {T S : ℝ} (hT : 0 < T) (hS : 0 < S) {b : Fin 2 → DSpace → ℂ}
    (hb : ∀ k, CbBox T S (b k)) {c f : DSpace → ℂ} (hc : CbBox T S c) (hf : HinfBox T S f) :
    ∃ u : DSpace → ℂ, HinfBox T S u ∧
      (∀ y ∈ Icc 0 T ×ˢ (univ : Set Plane), u (0, y) = 0) ∧
      ∀ z ∈ dbox T S, fderiv ℝ u z ds = lap dx u z +
        (∑ k, b k z * fderiv ℝ u z (dx k)) + c z * u z + f z := by
  obtain ⟨v, hv, h0, hspec⟩ := exists_iterates hT hS hb hc hf
  have hsrc : ∀ g : DSpace → ℂ, HinfBox T S g →
      HinfBox T S fun z => lower T S b c g z + f z :=
    fun g hg => (hinfBox_lower hT hS hb hc hg).add hf
  have heqv : ∀ n, EqOn (bD T S [none] (v (n + 1)))
      (fun z => bD T S [xi 0, xi 0] (v (n + 1)) z + bD T S [xi 1, xi 1] (v (n + 1)) z +
        (lower T S b c (v n) z + f z)) (dboxClosed T S) := fun n =>
    eqOn_of_heat hT hS (hv (n + 1)) (hsrc _ (hv n)) (hspec n)
  -- the differences
  set d : ℕ → DSpace → ℂ := fun n z => v (n + 1) z - v n z with hddef
  have hd : ∀ n, HinfBox T S (d n) := fun n => (hv (n + 1)).sub (hv n)
  have hd0 : ∀ n, ∀ y ∈ Icc 0 T ×ˢ (univ : Set Plane), d n (0, y) = 0 := fun n y hy => by
    simp only [hddef, h0 (n + 1) y hy, h0 n y hy, sub_self]
  have heqd : ∀ n, EqOn (bD T S [none] (d (n + 1)))
      (fun z => bD T S [xi 0, xi 0] (d (n + 1)) z + bD T S [xi 1, xi 1] (d (n + 1)) z +
        lower T S b c (d n) z) (dboxClosed T S) := by
    intro n z hz
    have hsub : ∀ J, bD T S J (d (n + 1)) z =
        bD T S J (v (n + 2)) z - bD T S J (v (n + 1)) z :=
      fun J => bD_sub hT hS J (hv (n + 2)) (hv (n + 1)) hz
    have h1 : ∀ j : Fin 2, dBox T S (xi j) (d n) z =
        dBox T S (xi j) (v (n + 1)) z - dBox T S (xi j) (v n) z :=
      fun j => dBox_sub hT hS (xi j) (hv (n + 1)) (hv n) hz
    have e1 := heqv (n + 1) hz
    have e2 := heqv n hz
    simp only at e1 e2 ⊢
    rw [hsub, hsub, hsub, e1, e2]
    simp only [lower, h1]
    simp only [hddef]
    ring
  -- the limit
  obtain ⟨u, hu, hlim⟩ := exists_limit_of_summable hT hS v hv fun J => by
    obtain ⟨a, ha, hab⟩ := exists_summable_SW hT hS hb hc d hd hd0 heqd (J.count none) J.length
    exact ⟨a, ha, fun n s hs t ht =>
      (nm_le_SW le_rfl le_rfl _ s t).trans (hab n s hs t ht)⟩
  refine ⟨u, hu, fun y hy => ?_, fun z hz => ?_⟩
  · have h1 := hlim [] (0, y) ⟨⟨le_rfl, hS.le⟩, hy⟩
    simp only [bD, h0 _ y hy] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm
  · have hzc := dbox_subset_closed T S hz
    have hl : ∀ J, Tendsto (fun n => bD T S J (v (n + 1)) z) atTop (𝓝 (bD T S J u z)) :=
      fun J => (tendsto_add_atTop_iff_nat 1).2 (hlim J z hzc)
    have h1 : Tendsto (fun n => bD T S [none] (v (n + 1)) z) atTop
        (𝓝 (bD T S [xi 0, xi 0] u z + bD T S [xi 1, xi 1] u z +
          (lower T S b c u z + f z))) := by
      have e : (fun n => bD T S [none] (v (n + 1)) z) = fun n =>
          bD T S [xi 0, xi 0] (v (n + 1)) z + bD T S [xi 1, xi 1] (v (n + 1)) z +
            (lower T S b c (v n) z + f z) := funext fun n => heqv n hzc
      rw [e]
      refine ((hl _).add (hl _)).add (Tendsto.add ?_ tendsto_const_nhds)
      exact (((hlim [xi 0] z hzc).const_mul (b 0 z)).add
        ((hlim [xi 1] z hzc).const_mul (b 1 z))).add ((hlim [] z hzc).const_mul (c z))
    have h2 := tendsto_nhds_unique (hl [none]) h1
    have h3 : bD T S [none] u z = fderiv ℝ u z ds := dBox_eq none hz
    have h4 : ∀ k : Fin 2, dBox T S (xi k) u z = fderiv ℝ u z (dx k) := fun k => dBox_eq _ hz
    rw [← h3, h2, lap_eq_bD hz, Fin.sum_univ_two]
    simp only [lower, h4]
    ring

end Magnetic

