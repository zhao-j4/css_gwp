module

public import css_gwp.Caloric.Existence.Traces

/-!
# Facts about the data

The weak gradient `∇φ̄ = g₂ + g₄ ∈ L² + L⁴` of the scalar datum, and the traces of the connection
and of the free heat flow of the bounded part of the datum.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic.Existence

open Magnetic.Heat

/-- `L⁴(K) ⊆ L^∞ · |K|^{1/4}`. -/
theorem eLpNorm_restrict_four_le_top (K : Set Plane) {f : Plane → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 4 (volume.restrict K) ≤ eLpNorm f ⊤ volume * volume K ^ (1 / 4 : ℝ) := by
  have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict K) (p := 4) (q := ⊤)
    le_top hf.restrict
  rw [Measure.restrict_apply_univ] at this
  refine this.trans (mul_le_mul' (eLpNorm_mono_measure _ Measure.restrict_le_self) (le_of_eq ?_))
  congr 1
  simp

/-- `e^{sΔ} u₀ → u₀` in `L⁴_loc` for bounded `u₀`. -/
theorem tendsto_eLpNorm_heat_sub_bounded {u₀ : Plane → ℂ} (hm : StronglyMeasurable u₀)
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (h2 : ∀ x, ‖u₀ x‖ₑ ≤ B) (K : Set Plane) (hK : IsCompact K) :
    Tendsto (fun s : ℝ => eLpNorm (fun x => heat s u₀ x - u₀ x) 4 (volume.restrict K))
      (𝓝[>] 0) (𝓝 0) := by
  have hu0m : AEStronglyMeasurable u₀ volume := hm.aestronglyMeasurable
  have hadu : HeatAdm u₀ := heatAdm_of_bound hu0m (K := B.toReal) (Eventually.of_forall fun y => by
    have := ENNReal.toReal_mono hB (h2 y)
    rwa [toReal_eNorm] at this)
  have hbd : ∀ᵐ y, ‖u₀ y‖ₑ ≤ B := Eventually.of_forall h2
  have hint : Integrable (fun y : Plane => Real.exp (-(1 / 8) * ‖y‖ ^ 2) • u₀ y) := by
    have hg : Integrable (fun x : Plane => Real.exp (-(1 / 8) * ‖x‖ ^ 2)) := by
      have := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Plane) (b := 1 / 8)
        (by norm_num) 0 0
      refine this.norm.congr (Eventually.of_forall fun x => ?_)
      change ‖Complex.exp _‖ = _
      rw [Complex.norm_exp]
      congr 1
      simp [← Complex.ofReal_pow]
    refine (hg.mul_const B.toReal).mono' ((by fun_prop : Measurable fun y : Plane =>
      Real.exp (-(1 / 8) * ‖y‖ ^ 2)).aestronglyMeasurable.smul hu0m)
      (Eventually.of_forall fun y => ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have := ENNReal.toReal_mono hB (h2 y)
    rwa [toReal_eNorm] at this
  have htr := hasTrace_heat (S := 1) (c := 1 / 8) one_pos (by norm_num) hm hint K hK
  refine tendsto_eLpNorm_four_of_bound (M := B + B) (ENNReal.add_ne_top.2 ⟨hB, hB⟩) (q := 1)
    (by norm_num) (eventually_nhdsWithin_of_forall fun s hs =>
      ((continuous_heat hadu hs).aestronglyMeasurable.sub hu0m).restrict)
    (eventually_nhdsWithin_of_forall fun s hs => Eventually.of_forall fun x => ?_) ?_
  · exact eNorm_sub_le.trans (add_le_add ((enorm_heat_le s (le_of_lt hs) u₀ x).trans
      (heatL_le_of_ae_le hs hbd x)) (h2 x))
  · refine htr.congr' (eventually_nhdsWithin_of_forall fun s hs => ?_)
    dsimp only
    rw [eLpNorm_one_eq_lintegral_eNorm (f := fun x => heat s u₀ x - u₀ x)
      ((continuous_heat hadu hs).aestronglyMeasurable.sub hu0m).restrict]
    simp only [pow_one]

/-- The weak gradient of the datum `φ̄ = u₀ + v₀` is `g₂ + g₄` with `g₄ = i a u₀ ∈ L⁴` and
`g₂ = 𝐃φ̄ + i a v₀ ∈ L²`, and it commutes with the heat flow. -/
theorem data_gradient (X : FEConfig) {u₀ v₀ : Plane → ℂ} (hu0 : MemLp u₀ ⊤ volume)
    (hv0 : MemLp v₀ 4 volume) (hsum : (fun x => u₀ x + v₀ x) =ᵐ[volume] X.φ) {B : ℝ≥0∞}
    (hB : B ≠ ⊤) (hA : ∀ k, eLpNorm (X.a k) 4 volume ≤ B) (h2 : ∀ x, ‖u₀ x‖ₑ ≤ B)
    {g4 g2 : Fin 2 → Plane → ℂ}
    (hg4 : g4 = fun j x => Complex.I * (X.a j x : ℂ) * u₀ x)
    (hg2 : g2 = fun j x => X.Dφ j x + Complex.I * (X.a j x : ℂ) * v₀ x) :
    (∀ j, eLpNorm (g4 j) 4 volume ≤ B * B) ∧ (∀ j, MemLp (g4 j) 4 volume) ∧
      (∀ j, MemLp (g2 j) 2 volume) ∧
      ∀ j, ∀ s : ℝ, 0 < s → ∀ x, fderiv ℝ (heat s (u₀ + v₀)) x (e j) =
        heat s (g2 j) x + heat s (g4 j) x := by
  have h14 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have hu0m : AEStronglyMeasurable u₀ volume := hu0.aestronglyMeasurable
  have hv0m : AEStronglyMeasurable v₀ volume := hv0.aestronglyMeasurable
  have hadu : HeatAdm u₀ := heatAdm_of_memLp le_top hu0
  have hadv : HeatAdm v₀ := heatAdm_of_memLp h14 hv0
  have haam : ∀ k, AEStronglyMeasurable (X.a k) volume := fun k =>
    (X.memLp_a k).aestronglyMeasurable
  subst hg4 hg2
  set g4 : Fin 2 → Plane → ℂ := fun j x => Complex.I * (X.a j x : ℂ) * u₀ x with hg4
  set g2 : Fin 2 → Plane → ℂ := fun j x => X.Dφ j x + Complex.I * (X.a j x : ℂ) * v₀ x with hg2
  have haC : ∀ j, AEStronglyMeasurable (fun x => Complex.I * (X.a j x : ℂ)) volume := fun j =>
    (Complex.continuous_ofReal.comp_aestronglyMeasurable (haam j)).const_mul _
  have haC4 : ∀ j, eLpNorm (fun x => Complex.I * (X.a j x : ℂ)) 4 volume ≤ B := by
    intro j
    refine le_of_eq_of_le (eLpNorm_congr_norm_ae (haC j) (haam j)
      (Eventually.of_forall fun x => ?_)) (hA j)
    simp
  have hg4m : ∀ j, AEStronglyMeasurable (g4 j) volume := fun j => (haC j).mul hu0m
  have hg4B : ∀ j, eLpNorm (g4 j) 4 volume ≤ B * B := by
    intro j
    refine le_of_eq_of_le (eLpNorm_congr_ae (g := fun x => u₀ x * (Complex.I * (X.a j x : ℂ)))
      (Eventually.of_forall fun x => mul_comm _ _)) ?_
    exact (eLpNorm_mul_bdd (p := 4) hu0m (haC j) (Eventually.of_forall h2)).trans
      (mul_le_mul_right (haC4 j) _)
  have hg4mem : ∀ j, MemLp (g4 j) 4 volume := fun j =>
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2
      ((hg4B j).trans_lt (ENNReal.mul_lt_top hB.lt_top hB.lt_top))
  have hg2mem : ∀ j, MemLp (g2 j) 2 volume := by
    intro j
    refine (X.memLp_Dφ j).add ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_)
    refine (eLpNorm_mul_four (haC j) hv0m).trans_lt (ENNReal.mul_lt_top ?_ ?_)
    · exact (haC4 j).trans_lt hB.lt_top
    · exact hv0.eLpNorm_lt_top
  have hweak : ∀ j, HasWeakPartial j (u₀ + v₀) (g2 j + g4 j) := by
    intro j
    obtain ⟨-, h1, h2', h3⟩ := X.weak_Dφ j
    rw [locallyIntegrableOn_univ] at h1 h2'
    have e1 : X.φ =ᵐ[volume] u₀ + v₀ := hsum.symm
    have e2 : (fun x => X.Dφ j x + Complex.I * ((conn X.a x (e j) : ℝ) : ℂ) * X.φ x)
        =ᵐ[volume] g2 j + g4 j := by
      filter_upwards [hsum] with x hx
      have hc' : conn X.a x (e j) = X.a j x := by
        fin_cases j <;> simp [conn, e, Fin.sum_univ_two]
      rw [hc', ← hx, Pi.add_apply]
      simp only [hg2, hg4]
      ring
    refine ⟨?_, ?_, fun η hη hηc => ?_⟩
    · exact (hu0.locallyIntegrable le_top).add (hv0.locallyIntegrable h14)
    · exact ((hg2mem j).locallyIntegrable one_le_two).add ((hg4mem j).locallyIntegrable h14)
    · have h := h3 η hη hηc (subset_univ _)
      rw [integral_congr_ae (g := fun x => fderiv ℝ η x (e j) • (u₀ + v₀) x)
          (e1.mono fun x hx => by simp only [hx]),
        integral_congr_ae (μ := volume) (f := fun x => η x •
          (X.Dφ j x + Complex.I * ((conn X.a x (e j) : ℝ) : ℂ) * X.φ x))
          (g := fun x => η x • (g2 j + g4 j) x) (e2.mono fun x hx => by simp only [hx])] at h
      exact h
  have hadφ : HeatAdm (u₀ + v₀) := by
    have : HeatAdm (u₀ + v₀) := by
      unfold HeatAdm
      have h := Integrable.add (show Integrable (fun y => wt 1 y • u₀ y) volume from hadu)
        (show Integrable (fun y => wt 1 y • v₀ y) volume from hadv)
      refine h.congr (Eventually.of_forall fun y => ?_)
      simp only [Pi.add_apply, smul_add]
    exact this
  have hadg2 : ∀ j, HeatAdm (g2 j) := fun j => heatAdm_of_memLp one_le_two (hg2mem j)
  have hadg4 : ∀ j, HeatAdm (g4 j) := fun j => heatAdm_of_memLp h14 (hg4mem j)
  have hDheat : ∀ j, ∀ s : ℝ, 0 < s → ∀ x, fderiv ℝ (heat s (u₀ + v₀)) x (e j) =
      heat s (g2 j) x + heat s (g4 j) x := by
    intro j s hs x
    have hadg : HeatAdm (g2 j + g4 j) := by
      unfold HeatAdm
      have h := Integrable.add (show Integrable (fun y => wt 1 y • g2 j y) volume from hadg2 j)
        (show Integrable (fun y => wt 1 y • g4 j y) volume from hadg4 j)
      refine h.congr (Eventually.of_forall fun y => ?_)
      simp only [Pi.add_apply, smul_add]
    rw [fderiv_heat_of_hasWeakPartial hadφ hadg (hweak j) hs, heat_add (hadg2 j) (hadg4 j) hs]
  exact ⟨hg4B, hg4mem, hg2mem, hDheat⟩

/-- `e^{sΔ} a_k → a_k` in `L¹_loc`. -/
theorem hasTrace_heatConn (X : FEConfig) (k : Fin 2) :
    HasTrace 1 (fun z => heatConn X.a z (ex k)) (X.a k) := by
  intro K hK
  have h14 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have haam : AEStronglyMeasurable (X.a k) volume := (X.memLp_a k).aestronglyMeasurable
  have halim : Tendsto (fun s : ℝ => eLpNorm (fun x => (hc X k (s, x) : ℂ) - (X.a k x : ℂ)) 4
      volume) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_eLpNorm_heat_sub_four ((X.memLp_a k).ofReal (K := ℂ))).congr fun s => ?_
    refine eLpNorm_congr_ae (Eventually.of_forall fun x => ?_)
    change heat s (fun y => (X.a k y : ℂ)) x - (X.a k x : ℂ) = _
    rw [heat_ofReal]
    rfl
  have hI0 : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have hV : volume K ^ (3 / 4 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK.measure_lt_top.ne
  have t := ENNReal.Tendsto.mul_const (b := volume K ^ (3 / 4 : ℝ)) halim (Or.inr hV)
  rw [zero_mul] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hI0] with s hs
  have mh : AEStronglyMeasurable (fun x => heat s (X.a k) x - X.a k x) volume :=
    (continuous_heat (heatAdm_a X k) hs.1).aestronglyMeasurable.sub haam
  have e : (fun x => heatConn X.a (s, x) (ex k) - X.a k x) =
      fun x => heat s (X.a k) x - X.a k x :=
    funext fun x => by
      rw [show heatConn X.a (s, x) (ex k) = hc X k (s, x) from congrFun (heatConn_ex X k) _]
      rfl
  change eLpNorm (fun x => heatConn X.a (s, x) (ex k) - X.a k x) 1 (volume.restrict K) ≤ _
  rw [e]
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict K) (p := 1) (q := 4)
    h14 mh.restrict
  rw [Measure.restrict_apply_univ] at h1
  refine h1.trans (mul_le_mul' ?_ (le_of_eq ?_))
  · refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq ?_
    rw [← eLpNorm_ofReal_comp mh]
    refine eLpNorm_congr_ae (Eventually.of_forall fun x => ?_)
    push_cast
    rfl
  · congr 1
    rw [ENNReal.toReal_one, ENNReal.toReal_ofNat]
    norm_num

end Magnetic.Existence
