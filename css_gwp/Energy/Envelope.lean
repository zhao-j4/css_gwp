module

public import css_gwp.Energy.Defs
public import css_gwp.Tension.Main.Envelopes
import css_gwp.Conservation.Conservation
import css_gwp.Continuation.Comparable
import css_gwp.Gauge.Potentials.Decomp
import css_gwp.Tension.TimeRegularity.Basic
import css_gwp.Tension.Slice.Fields
import css_gwp.Magnetic.MaximumPrinciple
import css_gwp.Magnetic.ExpGrowth
import css_gwp.Magnetic.Heat.HeatOp
import css_gwp.Magnetic.Heat.HeatBounds

/-!
# Section 9: conservation laws and frequency envelopes for smooth solutions

* the abelian Higgs energy and the Gauss tension field at `s = 0` do not depend on time;
* below a weak envelope there is a frequency envelope;
* the energy profile is `O(s^{1/2})`, uniformly in time;
* the control parameter `𝒞^♯(t, s)` is bounded by `𝒞^♯(t, 0)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {lam T S s : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}

/-- The abelian Higgs energy is conserved. -/
theorem IsSmoothDP.higgsEnergy_eq (h : IsSmoothDP lam T S A φ X) (hlam : 0 < lam) (hT : 0 < T)
    (hS : 0 < S) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (X t 0).higgsEnergy lam = (X 0 0).higgsEnergy lam :=
  energy_conservation hlam.le (h.isSmoothSolution_zero hT hS) t ht

/-- The Gauss tension field at `s = 0` is transported. -/
theorem IsSmoothDP.G_ae_eq (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S) {t : ℝ}
    (ht : t ∈ Icc 0 T) : (X t 0).G =ᵐ[volume] (X 0 0).G :=
  (h.isSmoothSolution_zero hT hS).gauss_eq t ht

/-- Below a function with the properties `IsWeakEnvelope` there is a frequency envelope, with a
constant which only depends on `K`. -/
theorem IsWeakEnvelope.exists_isPathEnvelope (K : ℝ≥0) : ∃ K' : ℝ≥0, ∀ (lam T S : ℝ) (A : DConn)
    (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (t : ℝ) (c : ℝ → ℝ≥0∞), 0 < lam → 0 < T → 0 < S →
    IsSmoothDP lam T S A φ X → t ∈ Icc 0 T →
    IsWeakEnvelope K lam S (X t 0) (A.slice t) (dslice φ t) c →
    ∃ c', IsPathEnvelope K' lam S (X t 0) (A.slice t) (dslice φ t) c' ∧
      ∀ s ∈ Ioc 0 S, c' s ≤ c s := by
  obtain ⟨K₀, h₀⟩ := Magnetic.exists_isPathEnvelope
  refine ⟨max K K₀, fun lam T S A φ X t c hlam hT hS h ht hc => ?_⟩
  obtain ⟨c₀, hc₀⟩ := h₀ lam T S A φ X t hlam hT hS h ht
  have hK : (K : ℝ≥0∞) ≤ (max K K₀ : ℝ≥0) := ENNReal.coe_le_coe.2 (le_max_left _ _)
  have hK₀ : (K₀ : ℝ≥0∞) ≤ (max K K₀ : ℝ≥0) := ENNReal.coe_le_coe.2 (le_max_right _ _)
  have hSm : S ∈ Ioc 0 S := ⟨hS, le_rfl⟩
  refine ⟨fun s => min (c s) (c₀ s), ?_, fun s _ => min_le_left _ _⟩
  exact
    { finite := fun s hs => ne_top_of_le_ne_top (hc.finite s hs) (min_le_left _ _)
      slow := fun s hs s' hs' =>
        (min_le_min (hc.slow s hs s' hs') (hc₀.slow s hs s' hs')).trans_eq
          (min_mul_mul_left _ _ _)
      under := fun s hs => le_min (hc.under s hs) (hc₀.under s hs)
      low_ge := by
        rw [← min_mul_mul_left]
        exact le_min (hc.low_ge.trans (mul_le_mul' hK le_rfl))
          (hc₀.low_ge.trans (mul_le_mul' hK₀ le_rfl))
      low_le := (min_le_right _ _).trans (hc₀.low_le.trans (mul_le_mul' hK₀ le_rfl))
      energy := by
        refine (lintegral_mono fun s => ?_).trans (hc₀.energy.trans (mul_le_mul' hK₀ le_rfl))
        exact mul_le_mul' (pow_le_pow_left' (min_le_right _ _) 2) le_rfl }

/-- Second derivatives of the heat flow of a smooth real function with derivatives in `L²` are
bounded in `L²` by the second derivatives of the function. -/
private theorem gradNorm_two_heat_le {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g)
    (hm : ∀ L : List (Fin 2), MemLp (iterD e L g) 2 volume) {r : ℝ} (hr : 0 < r) :
    gradNorm 2 2 (Magnetic.heat r g) ≤ gradNorm 2 2 g := by
  have hs : ∀ L, ContDiff ℝ ∞ (iterD e L g) := fun L =>
    contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ hg.contDiffOn e L)
  have hw : ∀ (j : Fin 2) (L : List (Fin 2)),
      HasWeakPartial j (iterD e L g) (iterD e (j :: L) g) := fun j L =>
    hasWeakPartial_iff.2 (hasWeakDeriv_of_contDiffOn isOpen_univ
      ((hs L).of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn (e j))
  have ha : ∀ L, Heat.HeatAdm (iterD e L g) := fun L => Heat.heatAdm_of_memLp one_le_two (hm L)
  have key : ∀ a b : Fin 2,
      eLpNorm (iterD e [a, b] (heat r g)) 2 volume ≤ eLpNorm (iterD e [a, b] g) 2 volume := by
    intro a b
    have e1 : (fun x => fderiv ℝ (heat r g) x (e b)) = heat r (iterD e [b] g) :=
      funext fun x => Heat.fderiv_heat_of_hasWeakPartial (ha []) (ha [b]) (hw b []) hr x
    have e2 : iterD e [a, b] (heat r g) = heat r (iterD e [a, b] g) := by
      funext x
      change fderiv ℝ (fun y => fderiv ℝ (heat r g) y (e b)) x (e a) = _
      rw [e1]
      exact Heat.fderiv_heat_of_hasWeakPartial (ha [b]) (ha [a, b]) (hw a [b]) hr x
    rw [e2]
    exact Heat.eLpNorm_heat_le_self (hm [a, b]).aestronglyMeasurable hr one_le_two
  refine Finset.sum_le_sum fun J _ => ?_
  simp only [List.ofFn_succ, List.ofFn_zero]
  exact key _ _

/-- The energy profile of a smooth solution is `O(s^{1/2})`, uniformly in time. -/
theorem IsSmoothDP.exists_pathProfile_le (h : IsSmoothDP lam T S A φ X) (hlam : 0 < lam)
    (hT : 0 < T) (hS : 0 < S) : ∃ M : ℝ≥0, ∀ t ∈ Icc 0 T, ∀ s ∈ Ioc 0 S,
      pathProfile (X t 0) (A.slice t) (dslice φ t) s ≤ M * ENNReal.ofReal (s ^ (1 / 2 : ℝ)) := by
  have _ := hlam
  have hsol := h.isSmoothSolution_zero hT hS
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  set g : Plane → ℝ := slG (A.atS 0) (fun w => φ (0, w)) 0 with hgdef
  have hg : ContDiff ℝ ∞ g := hsol.contDiff_slG h0
  have hm : ∀ L : List (Fin 2), MemLp (iterD e L g) 2 volume := fun L => hsol.memLp_iterD_slG h0 L
  have hae : (X 0 0).G =ᵐ[volume] g := by
    have h1A : ContDiffOn ℝ 1 (A.atS 0) (Icc 0 T ×ˢ univ) :=
      hsol.smooth_A.of_le (WithTop.coe_le_coe.2 le_top)
    filter_upwards [FEConfig.ae_eq_F_slice h1A h0 (hsol.slice_a 0 h0)] with x hx
    rw [hgdef, FEConfig.G, slG, gaussTension, gaussTension, hx, hsol.slice_φ 0 h0]
    rfl
  set G₂ : ℝ≥0∞ := gradNorm 2 2 g with hG₂
  have hG₂t : G₂ ≠ ⊤ := ENNReal.sum_ne_top.2 fun J _ => (hm _).eLpNorm_ne_top
  obtain ⟨M, hM, hb⟩ := h.exists_jetNorm_le 2
  refine ⟨(G₂ + M).toNNReal, fun t ht s hs => ?_⟩
  have hsS : s ∈ Icc 0 S := Ioc_subset_Icc_self hs
  have hheat : Magnetic.heat s (X t 0).G = Magnetic.heat s g := by
    have h1 : (X t 0).G =ᵐ[volume] g := (h.G_ae_eq hT hS ht).trans hae
    funext x
    refine integral_congr_ae ?_
    filter_upwards [h1] with y hy
    rw [hy]
  have h1 : gradNorm 2 2 (Magnetic.heat s (X t 0).G) ≤ G₂ := hheat ▸ gradNorm_two_heat_le hg hm hs.1
  have h2 : planeNorm (A.slice t s) 2 2 (dslice φ t s) ≤ M :=
    (hb t ht s hsS).2 2 (Finset.mem_Icc.2 ⟨one_le_two, le_rfl⟩)
  have hexp : (-(1 / 2) + ((2 : ℕ) : ℝ) / 2) = (1 / 2 : ℝ) := by norm_num
  rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.2 ⟨hG₂t, hM⟩), add_mul]
  unfold pathProfile pathNorm
  rw [hexp]
  refine (ENNReal.rpow_le_rpow (z := 1 / 2) (add_le_add
    (pow_le_pow_left' (mul_le_mul' le_rfl h1) 2)
    (pow_le_pow_left' (mul_le_mul' le_rfl h2) 2)) (by norm_num)).trans ?_
  have hsq : ∀ a : ℝ≥0∞, (a ^ 2) ^ (1 / 2 : ℝ) = a := fun a => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  refine (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)).trans_eq ?_
  rw [hsq, hsq, mul_comm G₂, mul_comm M]

/-- `𝒞^♯(t, s) ≤ 𝒞^♯(t, 0)`, by the maximum principle. -/
theorem IsSmoothDP.cSharp_le_zero (h : IsSmoothDP lam T S A φ X) (hlam : 0 < lam) (hT : 0 < T)
    (hS : 0 < S) {t : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 S) :
    cSharp S X φ t s ≤ cSharp S X φ t 0 := by
  have _ := hlam
  suffices key : eLpNorm (dslice φ t s) ⊤ volume ≤ eLpNorm (dslice φ t 0) ⊤ volume by
    exact add_le_add (add_le_add le_rfl (pow_le_pow_left' key 2)) le_rfl
  rcases hs.1.eq_or_lt with rfl | hs0
  · exact le_rfl
  set Φ : HPlane → ℂ := atTime φ t with hΦdef
  have hmaps : MapsTo (fun z : HPlane => ((z.1, (t, z.2)) : DSpace)) (Icc 0 S ×ˢ univ)
      (dboxClosed T S) := fun z hz => ⟨hz.1, ht, mem_univ _⟩
  have hin : ContDiff ℝ ∞ fun z : HPlane => ((z.1, (t, z.2)) : DSpace) :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  have hsub : slab S ⊆ Icc 0 S ×ˢ (univ : Set Plane) :=
    prod_mono Ioo_subset_Icc_self Subset.rfl
  have hΦc : ContDiffOn ℝ ∞ Φ (Icc 0 S ×ˢ univ) := h.smooth_φ.comp hin.contDiffOn hmaps
  have hΦ : ContDiffOn ℝ ∞ Φ (slab S) := hΦc.mono hsub
  have hA : ContDiffOn ℝ ∞ (A.atT t) (slab S) :=
    ((ContinuousLinearMap.compL ℝ HPlane DSpace ℝ).flip
      ((ContinuousLinearMap.id ℝ ℝ).prodMap
        (ContinuousLinearMap.inr ℝ ℝ Plane))).contDiff.comp_contDiffOn
      ((h.smooth_A.comp hin.contDiffOn hmaps).mono hsub)
  -- `φ` is bounded on the closed box
  obtain ⟨B, -, hB⟩ := h.exists_norm_boxDs_le hS []
  have hbd : ∀ σ ∈ Icc 0 S, ∀ x : Plane, ‖Φ (σ, x)‖ ≤ B := by
    intro σ hσ x
    have hc : ContinuousOn (fun r => φ (σ, (r, x))) (Icc 0 T) :=
      h.smooth_φ.continuousOn.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
        fun r hr => ⟨hσ, hr, mem_univ x⟩
    have hcl : t ∈ closure (Ioo 0 T) := by rwa [closure_Ioo hT.ne]
    have : (𝓝[Ioo 0 T] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    refine le_of_tendsto (((hc t ht).mono Ioo_subset_Icc_self).norm) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hB σ hσ r hr x
  have hgrowth : ExpGrowth S Φ := by
    refine expGrowth_of_eLpNorm (p := ⊤) le_top
      (hΦ.continuousOn.aestronglyMeasurable
        (isOpen_Ioo.prod isOpen_univ).measurableSet) ?_
    refine (setLIntegral_mono' measurableSet_Ioo
      (g := fun _ => ENNReal.ofReal B) fun σ hσ => ?_).trans_lt ?_
    · have hsl : Continuous fun y : Plane => Φ (σ, y) :=
        hΦ.continuousOn.comp_continuous (Continuous.prodMk_right σ) fun y => ⟨hσ, mem_univ y⟩
      refine (eLpNorm_le_of_ae_bound (C := B) hsl.aestronglyMeasurable
        (Eventually.of_forall fun y => hbd σ (Ioo_subset_Icc_self hσ) y)).trans ?_
      simp
    · rw [setLIntegral_const, Real.volume_Ioo]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have htr : HasTrace 1 Φ fun y => Φ (0, y) := hasTrace_of_continuousOn hS 1 hΦc.continuousOn
  have h0c : Continuous (dslice φ t 0) :=
    hΦc.continuousOn.comp_continuous (Continuous.prodMk_right 0)
      fun y => ⟨⟨le_rfl, hS.le⟩, mem_univ y⟩
  have hsc : Continuous (dslice φ t s) :=
    hΦc.continuousOn.comp_continuous (Continuous.prodMk_right s) fun y => ⟨hs, mem_univ y⟩
  set N : ℝ≥0∞ := eLpNorm (dslice φ t 0) ⊤ volume with hN
  have hae0 : ∀ᵐ y : Plane, ‖Φ (0, y)‖ₑ ≤ N := by
    rw [hN, eLpNorm_exponent_top h0c.aestronglyMeasurable]
    exact eNorm_ae_le_eLpNormEssSup (dslice φ t 0) volume
  have hheat : ∀ x : Plane, heatL s (fun y => ‖Φ (0, y)‖ₑ) x ≤ N := fun x =>
    Heat.heatL_le_of_ae_le hs0 hae0 x
  have hint : ∀ r ≤ S, ∀ x : Plane,
      ∫⁻ σ in Ioo 0 r, heatL (r - σ) (fun y => ‖parOp (A.atT t) Φ (σ, y)‖ₑ) x = 0 := by
    intro r hr x
    rw [← lintegral_zero]
    refine setLIntegral_congr_fun measurableSet_Ioo fun σ hσ => ?_
    have h0 : (fun y => ‖parOp (A.atT t) Φ (σ, y)‖ₑ) = fun _ => 0 := by
      funext y
      rw [hΦdef, h.parOp_atT hT hS ht (σ, y) ⟨⟨hσ.1, hσ.2.trans_le hr⟩, mem_univ y⟩]
      simp
    rw [h0]
    simp [heatL]
  have hpt : ∀ x : Plane, ‖Φ (s, x)‖ₑ ≤ N := by
    intro x
    have hA1 : ContDiffOn ℝ 1 (A.atT t) (slab S) := hA.of_le (WithTop.coe_le_coe.2 le_top)
    have hΦ2 : ContDiffOn ℝ 2 Φ (slab S) := hΦ.of_le (WithTop.coe_le_coe.2 le_top)
    rcases hs.2.eq_or_lt with hsS | hsS
    · subst hsS
      have hw : ContinuousWithinAt Φ (slab s) (s, x) :=
        (hΦc.continuousOn (s, x) ⟨hs, mem_univ x⟩).mono hsub
      have := parabolic_maximum_principle_endpoint hs0 hA1 hΦ2 hgrowth htr x hw
      rw [hint s le_rfl x, add_zero] at this
      exact this.trans (hheat x)
    · have := parabolic_maximum_principle hA1 hΦ2 hgrowth htr ⟨hs0, hsS⟩ x
      rw [hint s hs.2 x, add_zero] at this
      exact this.trans (hheat x)
  rw [eLpNorm_exponent_top hsc.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall hpt)

end Magnetic
