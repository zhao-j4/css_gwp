module

public import css_gwp.Magnetic.HelmholtzTransport.DivFree
import css_gwp.Magnetic.Parabolic.DiffConnection.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Transport of the Helmholtz decomposition along the Yang–Mills heat flow

For a solution of the abelian Yang–Mills heat flow, `ℙ^df A_x` solves the heat equation (in the
sense of distributions, in any gauge; `helmholtz_df_heat`, in
`css_gwp.Magnetic.HelmholtzTransport.DivFree`) and, in caloric gauge, `ℙ^cf A_x` does not depend
on the heat time (`helmholtz_cf_transport`, `helmholtz_cf_transport_zero`, here).
-/

public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff Pointwise

namespace Magnetic

open HelmholtzTransport DiffConnection

/-! ### `ℙ^cf` is independent of the heat time -/

private lemma integral_cf_eq_divPair {A : HPlane → HPlane →L[ℝ] ℝ} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) {B C : Fin 2 → Plane → ℝ} {s : ℝ}
    (hH : IsHelmholtz p (fun j x => A (s, x) (ex j)) B C) {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) :
    ∫ x, (fderiv ℝ ψ x (e 0) * C 0 x + fderiv ℝ ψ x (e 1) * C 1 x) = divPairing A ψ s := by
  have i : ∀ (B : Fin 2 → Plane → ℝ), (∀ k, MemLp (B k) p volume) →
      Integrable (fun x => fderiv ℝ ψ x (e 0) * B 0 x + fderiv ℝ ψ x (e 1) * B 1 x) :=
    fun B hB => (integrable_dirD_mul hψ hc ((hB 0).locallyIntegrable hp1) _).add
      (integrable_dirD_mul hψ hc ((hB 1).locallyIntegrable hp1) _)
  have e1 : (fun x => fderiv ℝ ψ x (e 0) * A (s, x) (ex 0)
        + fderiv ℝ ψ x (e 1) * A (s, x) (ex 1))
      =ᵐ[volume] fun x => (fderiv ℝ ψ x (e 0) * B 0 x + fderiv ℝ ψ x (e 1) * B 1 x)
        + (fderiv ℝ ψ x (e 0) * C 0 x + fderiv ℝ ψ x (e 1) * C 1 x) := by
    filter_upwards [hH.add 0, hH.add 1] with x h0 h1
    rw [h0, h1]; ring
  rw [divPairing, integral_congr_ae e1, integral_add (i B hH.memLp_df) (i C hH.memLp_cf),
    hH.div_free ψ hψ hc, zero_add]

/-- A difference of curl-free fields with equal weak divergence vanishes. -/
private lemma cf_eq_of_div_eq {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {A B C A' B' C' : Fin 2 → Plane → ℝ} (h : IsHelmholtz p A B C) (h' : IsHelmholtz p A' B' C')
    (hdiv : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, (fderiv ℝ ψ x (e 0) * C 0 x + fderiv ℝ ψ x (e 1) * C 1 x)
        = ∫ x, (fderiv ℝ ψ x (e 0) * C' 0 x + fderiv ℝ ψ x (e 1) * C' 1 x))
    (j : Fin 2) : C j =ᵐ[volume] C' j := by
  have key : (fun x => C j x - C' j x) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_div_curl_free (B := fun k x => C k x - C' k x) hp1 hp
      (fun k => (h.memLp_cf k).sub (h'.memLp_cf k)) (fun ψ hψ hc => ?_) (fun ψ hψ hc => ?_) j
    · have i : ∀ (C : Fin 2 → Plane → ℝ), (∀ k, MemLp (C k) p volume) →
          Integrable (fun x => fderiv ℝ ψ x (e 0) * C 0 x + fderiv ℝ ψ x (e 1) * C 1 x) :=
        fun C hC => (integrable_dirD_mul hψ hc ((hC 0).locallyIntegrable hp1) _).add
          (integrable_dirD_mul hψ hc ((hC 1).locallyIntegrable hp1) _)
      have e1 : (fun x => fderiv ℝ ψ x (e 0) * (C 0 x - C' 0 x)
            + fderiv ℝ ψ x (e 1) * (C 1 x - C' 1 x))
          = fun x => (fderiv ℝ ψ x (e 0) * C 0 x + fderiv ℝ ψ x (e 1) * C 1 x)
            - (fderiv ℝ ψ x (e 0) * C' 0 x + fderiv ℝ ψ x (e 1) * C' 1 x) := by
        funext x; ring
      rw [e1, integral_sub (i C h.memLp_cf) (i C' h'.memLp_cf), hdiv ψ hψ hc, sub_self]
    · have i : ∀ (C : Fin 2 → Plane → ℝ), (∀ k, MemLp (C k) p volume) →
          Integrable (fun x => fderiv ℝ ψ x (e 0) * C 1 x - fderiv ℝ ψ x (e 1) * C 0 x) :=
        fun C hC => (integrable_dirD_mul hψ hc ((hC 1).locallyIntegrable hp1) _).sub
          (integrable_dirD_mul hψ hc ((hC 0).locallyIntegrable hp1) _)
      have e1 : (fun x => fderiv ℝ ψ x (e 0) * (C 1 x - C' 1 x)
            - fderiv ℝ ψ x (e 1) * (C 0 x - C' 0 x))
          = fun x => (fderiv ℝ ψ x (e 0) * C 1 x - fderiv ℝ ψ x (e 1) * C 0 x)
            - (fderiv ℝ ψ x (e 0) * C' 1 x - fderiv ℝ ψ x (e 1) * C' 0 x) := by
        funext x; ring
      rw [e1, integral_sub (i C h.memLp_cf) (i C' h'.memLp_cf), h.curl_free ψ hψ hc,
        h'.curl_free ψ hψ hc, sub_zero]
  filter_upwards [key] with x hx
  exact sub_eq_zero.1 hx

/-- `∂_s ℙ^cf A_x = 0` in caloric gauge: `ℙ^cf A_x(s)` does not depend on `s`
(paper: `eq:A-transport`). -/
theorem helmholtz_cf_transport {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ} (hA : IsYMHeatFlow S A)
    (hcal : IsCaloric S A) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {B C : ℝ → Fin 2 → Plane → ℝ}
    (hH : ∀ s ∈ Ioo 0 S, IsHelmholtz p (fun j x => A (s, x) (ex j)) (B s) (C s))
    {s s' : ℝ} (hs : s ∈ Ioo 0 S) (hs' : s' ∈ Ioo 0 S) (j : Fin 2) :
    C s j =ᵐ[volume] C s' j := by
  refine cf_eq_of_div_eq hp1 hp (hH s hs) (hH s' hs') (fun ψ hψ hc => ?_) j
  rw [integral_cf_eq_divPair hp1 (hH s hs) hψ hc, integral_cf_eq_divPair hp1 (hH s' hs') hψ hc,
    divPairing_eq_of_caloric hA hcal hψ hc hs hs']

/-- Transport from the initial time: `ℙ^cf A_x(s) = ℙ^cf A_x(0)`, where the initial data `a` are
attained in `L¹_loc` (paper: `eq:A-transport`). -/
theorem helmholtz_cf_transport_zero {S : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ} (hA : IsYMHeatFlow S A)
    (hcal : IsCaloric S A) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {B C : ℝ → Fin 2 → Plane → ℝ}
    (hH : ∀ s ∈ Ioo 0 S, IsHelmholtz p (fun j x => A (s, x) (ex j)) (B s) (C s))
    {a b c : Fin 2 → Plane → ℝ} (ha : ∀ k, HasTrace 1 (fun z => A z (ex k)) (a k))
    (h0 : IsHelmholtz p a b c) {s : ℝ} (hs : s ∈ Ioo 0 S) (j : Fin 2) :
    C s j =ᵐ[volume] c j := by
  refine cf_eq_of_div_eq hp1 hp (hH s hs) h0 (fun ψ hψ hc => ?_) j
  rw [integral_cf_eq_divPair hp1 (hH s hs) hψ hc]
  have i : ∀ (B : Fin 2 → Plane → ℝ), (∀ k, MemLp (B k) p volume) →
      Integrable (fun x => fderiv ℝ ψ x (e 0) * B 0 x + fderiv ℝ ψ x (e 1) * B 1 x) :=
    fun B hB => (integrable_dirD_mul hψ hc ((hB 0).locallyIntegrable hp1) _).add
      (integrable_dirD_mul hψ hc ((hB 1).locallyIntegrable hp1) _)
  have hal : ∀ k, LocallyIntegrable (a k) volume := fun k =>
    ((((h0.memLp_df k).add (h0.memLp_cf k)).ae_eq (h0.add k).symm)).locallyIntegrable hp1
  -- `divPairing A ψ s = ∫ ∇ψ · a`
  have hlim : ∀ k : Fin 2, Tendsto (fun t => ∫ x, fderiv ℝ ψ x (e k) * A (t, x) (ex k))
      (𝓝[>] 0) (𝓝 (∫ x, fderiv ℝ ψ x (e k) * a k x)) := by
    intro k
    have hd := (contDiff_dirD hψ (e k)).continuous
    have hdc : HasCompactSupport (fun x => fderiv ℝ ψ x (e k)) := hc.fderiv_apply ℝ (e k)
    obtain ⟨M, hM⟩ := hd.bounded_above_of_compact_support hdc
    have hIoo : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 S :=
      Ioo_mem_nhdsGT (hs.1.trans hs.2)
    have htr := ha k (tsupport ψ) hc
    rw [tendsto_iff_eNorm_sub_tendsto_zero]
    have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) htr
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hIoo] with t ht
    have htc : Continuous (fun x => A (t, x) (ex k)) :=
      (contDiff_slice_of_slab ht (contDiffOn_comp_A hA (ex k))).continuous
    have i1 : Integrable (fun x => fderiv ℝ ψ x (e k) * A (t, x) (ex k)) :=
      integrable_dirD_mul hψ hc htc.locallyIntegrable _
    have i2 : Integrable (fun x => fderiv ℝ ψ x (e k) * a k x) :=
      integrable_dirD_mul hψ hc (hal k) _
    have hm : AEStronglyMeasurable (fun x => A (t, x) (ex k) - a k x)
        (volume.restrict (tsupport ψ)) :=
      (htc.aestronglyMeasurable.sub (hal k).aestronglyMeasurable).restrict
    rw [← integral_sub i1 i2, eLpNorm_one_eq_lintegral_eNorm hm,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator (isClosed_tsupport ψ).measurableSet]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x => ?_)
    by_cases hx : x ∈ tsupport ψ
    · rw [indicator_of_mem hx, ← mul_sub, eNorm_mul]
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hM x)
    · have h0 : fderiv ℝ ψ x = 0 := fderiv_of_notMem_tsupport ℝ hx
      simp [h0]
  have hsum : Tendsto (divPairing A ψ) (𝓝[>] 0)
      (𝓝 ((∫ x, fderiv ℝ ψ x (e 0) * a 0 x) + ∫ x, fderiv ℝ ψ x (e 1) * a 1 x)) := by
    refine ((hlim 0).add (hlim 1)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (hs.1.trans hs.2)] with t ht
    have hl : ∀ k : Fin 2, LocallyIntegrable (fun x => A (t, x) (ex k)) volume := fun k =>
      (contDiff_slice_of_slab ht (contDiffOn_comp_A hA (ex k))).continuous.locallyIntegrable
    exact (integral_add (integrable_dirD_mul hψ hc (hl 0) _)
      (integrable_dirD_mul hψ hc (hl 1) _)).symm
  have hconst : Tendsto (divPairing A ψ) (𝓝[>] 0) (𝓝 (divPairing A ψ s)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (hs.1.trans hs.2)] with t ht
      using divPairing_eq_of_caloric hA hcal hψ hc hs ht
  rw [tendsto_nhds_unique hconst hsum,
    ← integral_add (integrable_dirD_mul hψ hc (hal 0) _) (integrable_dirD_mul hψ hc (hal 1) _)]
  have e1 : (fun x => fderiv ℝ ψ x (e 0) * a 0 x + fderiv ℝ ψ x (e 1) * a 1 x)
      =ᵐ[volume] fun x => (fderiv ℝ ψ x (e 0) * b 0 x + fderiv ℝ ψ x (e 1) * b 1 x)
        + (fderiv ℝ ψ x (e 0) * c 0 x + fderiv ℝ ψ x (e 1) * c 1 x) := by
    filter_upwards [h0.add 0, h0.add 1] with x h0 h1
    rw [h0, h1]; ring
  rw [integral_congr_ae e1, integral_add (i b h0.memLp_df) (i c h0.memLp_cf),
    h0.div_free ψ hψ hc, zero_add]

end Magnetic
