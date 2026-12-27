module

public import css_gwp.Caloric.Existence.Assembly
public import css_gwp.Caloric.Energy
public import css_gwp.Caloric.Existence.SourceBounds

/-!
The traces of the magnetic field and of the covariant derivative at `s = 0`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic.Existence

open Magnetic.Heat

variable {X : FEConfig} {S : ℝ}

/-- `c s^α → 0` as `s → 0⁺`. -/
theorem tendsto_const_mul_rpow {M : ℝ≥0∞} (hM : M ≠ ⊤) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun s : ℝ => M * ENNReal.ofReal (s ^ α)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => s ^ α) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto
    rw [Real.zero_rpow hα.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 := ENNReal.Tendsto.const_mul (a := M) (ENNReal.tendsto_ofReal h1) (Or.inr hM)
  rwa [ENNReal.ofReal_zero, mul_zero] at h3

/-- `L²(K) ⊇ L⁴(K)`, with constant `|K|^{1/4}`. -/
theorem eLpNorm_restrict_two_le_four (K : Set Plane) {f : Plane → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 2 (volume.restrict K) ≤ eLpNorm f 4 (volume.restrict K) * volume K ^ (1 / 4 : ℝ) := by
  have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict K) (p := 2) (q := 4)
    (by norm_num) hf.restrict
  rw [Measure.restrict_apply_univ] at this
  refine this.trans_eq ?_
  congr 2
  rw [ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
  norm_num

/-- `F₁₂(s) = e^{sΔ} F₁₂` is a square integrable field on the slab with trace `F₁₂` at `s = 0`. -/
theorem hasMagneticData_heatConn (X : FEConfig) {S : ℝ} (hS : 0 < S) :
    HasMagneticData S (heatConn X.a) X.F := by
  have hslab : MeasurableSet (slab S) := measurableSet_Ioo.prod MeasurableSet.univ
  have hI0 : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo 0 S := Ioo_mem_nhdsGT hS
  have hFm : MemLp X.F 2 volume := X.memLp_F
  have hadF : HeatAdm X.F := heatAdm_of_memLp one_le_two hFm
  have hvol : (volume.restrict (slab S) : Measure HPlane) =
      (volume.restrict (Ioo 0 S)).prod (volume : Measure Plane) := by
    rw [slab, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hmagm : AEStronglyMeasurable (magField (heatConn X.a)) (volume.restrict (slab S)) := by
    have h : ContinuousOn (fun z : HPlane => heat z.1 X.F z.2) (slab S) :=
      (contDiffOn_heat hadF).continuousOn.mono (prod_mono (fun _ h => h.1) Subset.rfl)
    refine (h.aestronglyMeasurable hslab).congr (ae_restrict_of_forall_mem hslab fun z hz => ?_)
    exact (magField_heatConn X hz).symm
  constructor
  · refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmagm]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
    have hb : ∀ s ∈ Ioo 0 S, ∫⁻ x, ‖magField (heatConn X.a) (s, x)‖ₑ ^ (2 : ℝ) ≤
        eLpNorm X.F 2 volume ^ 2 := by
      intro s hs
      have mh : AEStronglyMeasurable (heat s X.F) volume :=
        (continuous_heat hadF hs.1).aestronglyMeasurable
      have h := pow_le_pow_left₀ zero_le
        (eLpNorm_heat_le_self hFm.aestronglyMeasurable hs.1 one_le_two) 2
      refine le_trans (le_of_eq ?_) h
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top mh,
        ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
      refine lintegral_congr fun x => ?_
      rw [magField_heatConn X (S := S) (z := (s, x)) ⟨hs, mem_univ _⟩]
    simp only [ENNReal.toReal_ofNat]
    have hm2' : AEMeasurable (fun z => ‖magField (heatConn X.a) z‖ₑ ^ (2 : ℝ))
        ((volume.restrict (Ioo 0 S)).prod volume) :=
      (hvol ▸ hmagm.eNorm).pow_const _
    rw [hvol, lintegral_prod _ hm2']
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo hb) ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top hFm.eLpNorm_lt_top) measure_Ioo_lt_top
  · intro K hK
    have hFC : MemLp (fun x => (X.F x : ℂ)) 2 volume := hFm.ofReal
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_eLpNorm_heat_sub hFC) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hI0] with s hs
    have mh : AEStronglyMeasurable (fun x => heat s X.F x - X.F x) volume :=
      (continuous_heat hadF hs.1).aestronglyMeasurable.sub hFm.aestronglyMeasurable
    have e : (fun x => magField (heatConn X.a) (s, x) - X.F x) =
        fun x => heat s X.F x - X.F x :=
      funext fun x => by
        rw [magField_heatConn X (S := S) (z := (s, x)) ⟨hs, mem_univ _⟩]
    change eLpNorm (fun x => magField (heatConn X.a) (s, x) - X.F x) 2 (volume.restrict K) ≤ _
    rw [e]
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq ?_
    rw [← eLpNorm_ofReal_comp mh]
    refine eLpNorm_congr_ae (Eventually.of_forall fun x => ?_)
    rw [Pi.sub_apply, heat_ofReal]
    push_cast
    rfl

/-- The covariant derivative `𝐃_j φ(s)` tends to `𝐃_j φ̄` in `L²_loc`: it suffices that
`∇φ(s)` be close to the heat flow of `∇φ̄ = g₂ + g₄`, and that `φ(s) → φ̄` in `L⁴_loc`. -/
theorem hasTrace_covD {X : FEConfig} {S : ℝ} (hS : 0 < S) (j : Fin 2) {φ : HPlane → ℂ}
    (hφs : ContDiffOn ℝ ∞ φ (slab S)) {g2 g4 : Plane → ℂ} (hg2 : MemLp g2 2 volume)
    (hg4 : MemLp g4 4 volume)
    (hsum : ∀ᵐ x, g2 x + g4 x = X.Dφ j x + Complex.I * (X.a j x : ℂ) * X.φ x)
    {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hD : ∀ s ∈ Ioo 0 S, Split (M * ENNReal.ofReal (s ^ (1 / 4 : ℝ)))
      fun x => fderiv ℝ φ (s, x) (ex j) - (heat s g2 x + heat s g4 x))
    (hXm : AEStronglyMeasurable X.φ volume)
    (hXK : ∀ K : Set Plane, IsCompact K → eLpNorm X.φ 4 (volume.restrict K) ≠ ⊤)
    (hφ4 : ∀ K : Set Plane, IsCompact K →
      Tendsto (fun s : ℝ => eLpNorm (fun x => φ (s, x) - X.φ x) 4 (volume.restrict K))
        (𝓝[>] 0) (𝓝 0)) :
    HasTrace 2 (covD (heatConn X.a) (ex j) φ) (X.Dφ j) := by
  intro K hK
  have h14 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have hopen := isOpen_slab' S
  have hslice : ∀ (f : HPlane → ℂ), ContinuousOn f (slab S) →
      ∀ r ∈ Ioo 0 S, Continuous fun x => f (r, x) := fun f hf r hr =>
    hf.comp_continuous (Continuous.prodMk_right r) fun y => ⟨hr, mem_univ _⟩
  set a : Fin 2 → HPlane → ℂ := fun k z => (hc X k z : ℂ) with ha
  have ham : ∀ k, ∀ r ∈ Ioo 0 S, AEStronglyMeasurable (fun x => a k (r, x)) volume :=
    fun k r hr => aestronglyMeasurable_hc k hr
  have hconn : ∀ z, heatConn X.a z (ex j) = hc X j z := fun z => congrFun (heatConn_ex X j) z
  have haam : ∀ k, AEStronglyMeasurable (X.a k) volume := fun k =>
    (X.memLp_a k).aestronglyMeasurable
  have haC' : MemLp (fun x => (X.a j x : ℂ)) 4 volume := (X.memLp_a j).ofReal
  have halim : Tendsto (fun s : ℝ => eLpNorm (fun x => a j (s, x) - (X.a j x : ℂ)) 4 volume)
      (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_eLpNorm_heat_sub_four haC').congr fun s => ?_
    refine eLpNorm_congr_ae (Eventually.of_forall fun x => ?_)
    rw [Pi.sub_apply, heat_ofReal]
    rfl
  set A := eLpNorm (X.a j) 4 volume with hA
  have hAt : A ≠ ⊤ := (X.memLp_a j).eLpNorm_ne_top
  have hφm : ∀ s ∈ Ioo 0 S, AEStronglyMeasurable (fun x => φ (s, x)) volume := fun s hs =>
    (hslice _ hφs.continuousOn s hs).aestronglyMeasurable
  have hI0 : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo 0 S := Ioo_mem_nhdsGT hS
  have hpow0 : ∀ (M : ℝ≥0∞), M ≠ ⊤ → ∀ α : ℝ, 0 < α →
      Tendsto (fun s : ℝ => M * ENNReal.ofReal (s ^ α)) (𝓝[>] 0) (𝓝 0) := by
    intro M hM α hα
    exact tendsto_const_mul_rpow hM hα
  have hadg2 : HeatAdm g2 := heatAdm_of_memLp one_le_two hg2
  have hadg4 : HeatAdm g4 := heatAdm_of_memLp h14 hg4
  have h24 : ∀ (f : Plane → ℂ), AEStronglyMeasurable f volume →
      eLpNorm f 2 (volume.restrict K) ≤ eLpNorm f 4 (volume.restrict K) * volume K ^ (1 / 4 : ℝ) :=
    fun f hf => eLpNorm_restrict_two_le_four K hf
  set V := volume K ^ (1 / 4 : ℝ) with hV
  have hVt : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK.measure_lt_top.ne
  set C := eLpNorm X.φ 4 (volume.restrict K) with hC
  have hCt : C ≠ ⊤ := hXK K hK
  have hC1 : C + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hCt, ENNReal.one_ne_top⟩
  have t1 := hpow0 (M * (V + 1)) (ENNReal.mul_ne_top hM (ENNReal.add_ne_top.2 ⟨hVt, ENNReal.one_ne_top⟩))
    (1 / 4) (by norm_num)
  have t2 := tendsto_eLpNorm_heat_sub hg2
  have t3 := ENNReal.Tendsto.mul_const (b := V) (tendsto_eLpNorm_heat_sub_four hg4)
    (Or.inr hVt)
  have t4 := ENNReal.Tendsto.mul_const (b := C + 1) halim (Or.inr hC1)
  have t5 := ENNReal.Tendsto.const_mul (a := A) (hφ4 K hK) (Or.inr hAt)
  have t := (((t1.add t2).add t3).add (t4.add t5))
  rw [zero_mul, zero_mul, mul_zero] at t
  simp only [add_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (Eventually.of_forall fun _ => zero_le) ?_
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0,
      eLpNorm (fun x => φ (s, x) - X.φ x) 4 (volume.restrict K) < 1 :=
    (hφ4 K hK).eventually (eventually_lt_nhds one_pos)
  filter_upwards [hI0, hev] with s hs hs1
  set W1 : Plane → ℂ := fun x => fderiv ℝ φ (s, x) (ex j) - (heat s g2 x + heat s g4 x) with hW1
  set W2 : Plane → ℂ := heat s (g2) - g2 with hW2
  set W3 : Plane → ℂ := heat s (g4) - g4 with hW3
  set W4 : Plane → ℂ := fun x => (a j (s, x) - (X.a j x : ℂ)) * φ (s, x) with hW4
  set W5 : Plane → ℂ := fun x => (X.a j x : ℂ) * (φ (s, x) - X.φ x) with hW5
  have mW1 : AEStronglyMeasurable W1 volume := by
    refine (hslice _ (show ContinuousOn (fun z => fderiv ℝ φ z (ex j)) (slab S) from
      (hφs.continuousOn_fderiv_of_isOpen hopen (by simp)).clm_apply continuousOn_const)
      s hs).aestronglyMeasurable.sub ?_
    exact (continuous_heat hadg2 hs.1).aestronglyMeasurable.add
      (continuous_heat hadg4 hs.1).aestronglyMeasurable
  have mW2 : AEStronglyMeasurable W2 volume :=
    (continuous_heat hadg2 hs.1).aestronglyMeasurable.sub hg2.aestronglyMeasurable
  have mW3 : AEStronglyMeasurable W3 volume :=
    (continuous_heat hadg4 hs.1).aestronglyMeasurable.sub hg4.aestronglyMeasurable
  have mda : AEStronglyMeasurable (fun x => a j (s, x) - (X.a j x : ℂ)) volume :=
    (ham j s hs).sub (haC').aestronglyMeasurable
  have mW4 : AEStronglyMeasurable W4 volume := mda.mul (hφm s hs)
  have mW5 : AEStronglyMeasurable W5 volume :=
    (haC').aestronglyMeasurable.mul ((hφm s hs).sub hXm)
  have e : (fun x => covD (heatConn X.a) (ex j) φ (s, x) - X.Dφ j x) =ᵐ[volume]
      W1 + W2 + W3 - (Complex.I • W4 + Complex.I • W5) := by
    filter_upwards [hsum] with x hx
    simp only [covD_apply, hconn, ha, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hW1, hW2, hW3, hW4, hW5]
    linear_combination hx
  have hI : ‖Complex.I‖ₑ = 1 := by
    rw [← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one]
  have hsmul : ∀ W : Plane → ℂ, eLpNorm (Complex.I • W) 2 (volume.restrict K) =
      eLpNorm W 2 (volume.restrict K) := fun W => by
    rw [eLpNorm_const_smul, hI, one_mul]
  rw [eLpNorm_congr_ae (ae_restrict_of_ae e)]
  refine (eLpNorm_sub_le one_le_two).trans (add_le_add ?_ ?_)
  · refine (eLpNorm_add_le one_le_two).trans (add_le_add ((eLpNorm_add_le one_le_two).trans
      (add_le_add ?_ (eLpNorm_mono_measure _ Measure.restrict_le_self))) ?_)
    · refine (eLpNorm_restrict_two_le_of_split (hD s hs) mW1 K).trans_eq ?_
      ring
    · exact (h24 _ mW3).trans
        (mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _)
  · refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
    · rw [hsmul]
      refine (eLpNorm_mul_four mda.restrict (hφm s hs).restrict).trans
        (mul_le_mul' (eLpNorm_mono_measure _ Measure.restrict_le_self) ?_)
      have e2 : (fun x => φ (s, x)) =
          (fun x => X.φ x) + fun x => φ (s, x) - X.φ x := by
        funext x; simp only [Pi.add_apply]; ring
      rw [e2]
      exact (eLpNorm_add_le h14).trans (add_le_add le_rfl hs1.le)
    · rw [hsmul]
      refine (eLpNorm_mul_four (haC').aestronglyMeasurable.restrict
        ((hφm s hs).sub hXm).restrict).trans (mul_le_mul_left ?_ _)
      refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
      rw [eLpNorm_ofReal_comp (haam j)]

end Magnetic.Existence
