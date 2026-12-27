module

public import css_gwp.Tension.Main.Sources
public import css_gwp.Tension.Main.FieldBounds
public import css_gwp.Tension.Ampere
public import css_gwp.Tension.Electric
public import css_gwp.Tension.Schrodinger
import css_gwp.Caloric.FrequencyEnvelope
import css_gwp.Paradifferential.Box.Slices
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Proposition 6.2: envelope bounds for the tension fields

The bounds (6.4), (6.5) and (6.6) for a smooth solution of (dP-CSS), the decomposition
`Amp = HOT + LOT` of the Ampère tension field, and the existence of frequency envelopes.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {lam T S t : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}

/-- A frequency envelope exists at every time, with an absolute constant (`prop:env-stable`). -/
theorem exists_isPathEnvelope : ∃ K : ℝ≥0, ∀ (lam T S : ℝ) (A : DConn) (φ : DSpace → ℂ)
    (X : ℝ → ℝ → FEConfig) (t : ℝ), 0 < lam → 0 < T → 0 < S →
    IsSmoothDP lam T S A φ X → t ∈ Icc 0 T →
    ∃ c, IsPathEnvelope K lam S (X t 0) (A.slice t) (dslice φ t) c := by
  obtain ⟨K, hK⟩ := isFreqEnvelope_freqEnv
  refine ⟨K, fun lam T S A φ X t hlam hT hS h ht => ?_⟩
  obtain ⟨B, ψ, hext, hg, -⟩ := h.exists_sliceGauge hlam hT hS ht
  exact ⟨_, hg.isPathEnvelope (hK lam S (X t 0) B ψ hlam hext)⟩

/-- A path envelope at `s` is at most `(S/s)^{1/1000}` times its value at `S`. -/
theorem IsPathEnvelope.le_endpoint {K : ℝ≥0} {Y : FEConfig}
    {a : ℝ → Plane → Plane →L[ℝ] ℝ} {u : ℝ → Plane → ℂ} {c : ℝ → ℝ≥0∞}
    (hc : IsPathEnvelope K lam S Y a u c) {s : ℝ} (hs : s ∈ Ioc 0 S) :
    c s ≤ ENNReal.ofReal ((S / s) ^ (1 / 1000 : ℝ)) * c S := by
  have hS : S ∈ Ioc 0 S := right_mem_Ioc.2 (hs.1.trans_le hs.2)
  refine (hc.slow s hs S hS).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  refine max_le le_rfl (Real.rpow_le_rpow (div_nonneg hs.1.le hS.1.le) ?_ (by norm_num))
  exact ((div_le_one hS.1).2 hs.2).trans ((one_le_div hs.1).2 hs.2)

/-- `(S/s)^{1/1000} c(S) → c(S)` as `s → S⁻`. -/
theorem tendsto_envelope_bound {S : ℝ} (hS : 0 < S) (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    Tendsto (fun s => ENNReal.ofReal ((S / s) ^ (1 / 1000 : ℝ)) * c) (𝓝[<] S) (𝓝 c) := by
  have h2 : Tendsto (fun s => S / s) (𝓝 S) (𝓝 1) := by
    have := ((continuousAt_inv₀ hS.ne').tendsto).const_mul S
    rw [mul_inv_cancel₀ hS.ne'] at this
    simpa only [div_eq_mul_inv] using this
  have h3 := h2.rpow_const (p := (1 / 1000 : ℝ)) (Or.inr (by norm_num))
  rw [Real.one_rpow] at h3
  have h4 := (ENNReal.tendsto_ofReal h3).mono_left (nhdsWithin_le_nhds (s := Iio S))
  rw [ENNReal.ofReal_one] at h4
  have h5 := ENNReal.Tendsto.mul_const (b := c) h4 (Or.inr hc)
  rwa [one_mul] at h5

/-! ### The Ampère tension field -/

/-- The Ampère tension field in terms of the slices. -/
theorem IsSmoothDP.ampSlice_eq_planar (h : IsSmoothDP lam T S A φ X) (ht : t ∈ Ioo 0 T)
    {s : ℝ} (hs : s ∈ Icc 0 S) (j : Fin 2) (x : Plane) :
    ampSlice A φ t s j x = A.elec t s j x + ∑ k, eps j k *
      (current (A.slice t s) (dslice φ t s) (e k) x +
        ∑ l, fderiv ℝ (curv (A.slice t s) (e l) (e k)) x (e l)) := by
  have hO : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hmaps : MapsTo (fun y : HPlane => ((s, y) : DSpace)) (slab T) (dboxClosed T S) :=
    fun y hy => ⟨hs, Ioo_subset_Icc_self hy.1, mem_univ _⟩
  have hA : ContDiffOn ℝ ∞ (A.atS s) (slab T) :=
    (h.smooth_A.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmaps).clm_comp
      contDiffOn_const
  have hφ : ContDiffOn ℝ ∞ (fun w => φ (s, w)) (slab T) :=
    h.smooth_φ.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmaps
  have hw : ∀ y : Plane, ((t, y) : HPlane) ∈ slab T := fun y => ⟨ht, mem_univ y⟩
  have hdA : ∀ y : Plane, DifferentiableAt ℝ (A.atS s) (t, y) := fun y =>
    (hA.contDiffAt (hO.mem_nhds (hw y))).differentiableAt (by simp)
  have hslice : A.slice t s = sliceA (A.atS s) t := rfl
  have hcurv : ∀ (l k : Fin 2) (y : Plane), curv (A.slice t s) (e l) (e k) y =
      curv (A.atS s) (ex l) (ex k) (t, y) := by
    intro l k y
    have key : ∀ i j : Fin 2, fderiv ℝ (fun z => sliceA (A.atS s) t z (e i)) y (e j) =
        fderiv ℝ (fun z => A.atS s z (ex i)) (t, y) (ex j) := by
      intro i j
      have he : (fun z => sliceA (A.atS s) t z (e i)) = fun z => A.atS s (t, z) (ex i) := by
        funext z
        exact sliceA_apply (A.atS s) t z (e i)
      rw [he]
      exact fderiv_slice (f := fun z => A.atS s z (ex i))
        ((hdA y).clm_apply (differentiableAt_const _)) (e j)
    rw [hslice, curv_apply, curv_apply, key, key]
  have hcur : ∀ k : Fin 2, current (A.atS s) (fun w => φ (s, w)) (ex k) (t, x) =
      current (A.slice t s) (dslice φ t s) (e k) x := by
    intro k
    have h1 : covD (A.atS s) (ex k) (fun w => φ (s, w)) (t, x) =
        covD (A.slice t s) (e k) (dslice φ t s) x :=
      covD_slice (A := A.atS s) (U := fun w => φ (s, w)) (s := t)
        ((hφ.contDiffAt (hO.mem_nhds (hw x))).differentiableAt (by simp)) (e k)
    unfold current
    rw [h1]
    rfl
  have hdcurv : ∀ l k : Fin 2, fderiv ℝ (curv (A.atS s) (ex l) (ex k)) (t, x) (ex l) =
      fderiv ℝ (curv (A.slice t s) (e l) (e k)) x (e l) := by
    intro l k
    have he : curv (A.slice t s) (e l) (e k) = fun y => curv (A.atS s) (ex l) (ex k) (t, y) :=
      funext (hcurv l k)
    rw [he]
    exact (fderiv_slice (f := curv (A.atS s) (ex l) (ex k))
      (((contDiffOn_curv hO hA (ex l) (ex k)).contDiffAt
        (hO.mem_nhds (hw x))).differentiableAt (by simp)) (e l)).symm
  unfold ampSlice ampTension
  simp only [hcur, hdcurv]
  rfl

/-- At heat-times inside, the Ampère tension field of the flow is that of the solution. -/
theorem IsSmoothDP.ampField_eq_ampSlice (h : IsSmoothDP lam T S A φ X) (ht : t ∈ Ioo 0 T)
    {B : HConn} {ψ : HPlane → ℂ} {E : Fin 2 → HPlane → ℝ}
    (hg : IsSliceGauge S B ψ (A.slice t) (dslice φ t)) {s : ℝ} (hs : s ∈ Ioc 0 S)
    (hE : ∀ j, (fun x => E j (s, x)) = A.elec t s j) (j : Fin 2) (x : Plane) :
    ampField B ψ E j (s, x) = ampSlice A φ t s j x := by
  rw [h.ampSlice_eq_planar ht (Ioc_subset_Icc_self hs), ampField, congrFun (hE j) x]
  simp only [hg.current_eq hs, hg.fderiv_curv_eq hs]

/-- The decomposition `Amp = HOT + LOT` (`eq:amp-heat-1`, `eq:amp-heat-2`). -/
theorem ampSlice_eq {lam T S : ℝ} (hlam : 0 < lam) (hS : 0 < S) {A : DConn} {φ : DSpace → ℂ}
    {X : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X) {t s : ℝ} (ht : t ∈ Ioo 0 T)
    (hs : s ∈ Ioc 0 S) (j : Fin 2) (x : Plane) :
    (ampSlice A φ t s j x : ℂ) = ampHigh A φ t s j x + ampLow A φ t s j x := by
  have hT : 0 < T := ht.1.trans ht.2
  obtain ⟨B, ψ, E, Ψ, θ, hts, hg, -, -, hE, -⟩ := h.exists_tensionGauge hlam hS ht
  have hint : ∀ r ∈ Ioo 0 S, (ampSlice A φ t r j x : ℂ) =
      duhamel (fun w => (highSource B ψ j w : ℂ)) (r, x) +
        duhamel (fun w => (lowSource B ψ j w : ℂ)) (r, x) := by
    intro r hr
    rw [← h.ampField_eq_ampSlice ht hg (Ioo_subset_Ioc_self hr) (hE r hr).1]
    exact hts.amp_eq hlam hS j (show (r, x) ∈ slab S from ⟨hr, mem_univ x⟩)
  obtain ⟨e1, e2⟩ := h.amp_duhamel_eq ht hg hs j x
  rw [e1, e2]
  rcases hs.2.lt_or_eq with hlt | rfl
  · exact hint s ⟨hs.1, hlt⟩
  have hcont : Tendsto (fun r => (ampSlice A φ t r j x : ℂ)) (𝓝[<] s)
      (𝓝 (ampSlice A φ t s j x : ℂ)) := by
    have hb := tendsto_box_endpoint (h.smooth_ampBox hT hS j).continuousOn hS
      (Ioo_subset_Icc_self ht) x
    have he : ∀ r ∈ Icc 0 s, ampSlice A φ t r j x = ampBox T s A φ j (r, (t, x)) :=
      fun r hr => congrFun (h.ampSlice_eq_ampBox hT hS hr ht j) x
    rw [he s (right_mem_Icc.2 hS.le)]
    refine (Complex.continuous_ofReal.tendsto _).comp (hb.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT hS] with r hr using (he r (Ioo_subset_Icc_self hr)).symm
  obtain ⟨c1, c2⟩ := hts.ext.tendsto_duhamel_source hlam j x
  refine tendsto_nhds_unique hcont ((c1.add c2).congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT hS] with r hr using (hint r hr).symm

/-- **Proposition 6.2, (6.4)** (`eq:amp-env`). -/
theorem amp_envelope {lam : ℝ} (hlam : 0 < lam) (K : ℝ≥0) : ∃ C : ℝ≥0, ∀ (T S : ℝ) (A : DConn)
    (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (c : ℝ → ℝ≥0∞) (t s : ℝ), 0 < S →
    IsSmoothDP lam T S A φ X → t ∈ Ioo 0 T → s ∈ Ioc 0 S →
    IsPathEnvelope K lam S (X t 0) (A.slice t) (dslice φ t) c →
    ∑ j, eLpNorm (ampSlice A φ t s j) 2 volume ≤
      C * (∑ j, eLpNorm ((X t 0).Dφ j) 2 volume) * c s := by
  obtain ⟨C, hC⟩ := core_amp_envelope hlam K
  refine ⟨C, fun T S A φ X c t s hS h ht hs hc => ?_⟩
  have hT : 0 < T := ht.1.trans ht.2
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨B, ψ, E, Ψ, θ, hts, hg, -, -, hE, -⟩ := h.exists_tensionGauge hlam hS ht
  set D := ∑ j, eLpNorm ((X t 0).Dφ j) 2 volume with hD
  have hDtop : D ≠ ⊤ := (X t 0).dNorm_ne_top
  set F : Fin 2 → ℝ → Plane → ℂ := fun j r x => (ampBox T S A φ j (r, (t, x)) : ℂ) with hF
  have hcont : ∀ j, ContinuousOn (fun z => (ampBox T S A φ j z : ℂ)) (dboxClosed T S) :=
    fun j => Complex.continuous_ofReal.comp_continuousOn (h.smooth_ampBox hT hS j).continuousOn
  have hm : ∀ j, ∀ r ∈ Icc 0 S, AEStronglyMeasurable (F j r) volume := fun j r hr =>
    (continuous_box_slice (hcont j) hr ht').aestronglyMeasurable
  have heq : ∀ r ∈ Icc 0 S, ∀ j,
      eLpNorm (ampSlice A φ t r j) 2 volume = eLpNorm (F j r) 2 volume := by
    intro r hr j
    rw [h.ampSlice_eq_ampBox hT hS hr ht j]
    have c0 : Continuous fun x : Plane => ampBox T S A φ j (r, (t, x)) :=
      continuous_box_slice (h.smooth_ampBox hT hS j).continuousOn hr ht'
    exact eLpNorm_congr_norm_ae c0.aestronglyMeasurable (hm j r hr)
      (Eventually.of_forall fun x => (Complex.norm_real _).symm)
  have hint : ∀ r ∈ Ioo 0 S, ∑ j, eLpNorm (ampSlice A φ t r j) 2 volume ≤ C * D * c r := by
    intro r hr
    have key := hC S (X t 0) B ψ E Ψ c r hS hts (hg.isFreqEnvelope hc) hr
    refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) key
    refine congrArg (fun f => eLpNorm f 2 volume) (funext fun x => ?_)
    exact (h.ampField_eq_ampSlice ht hg (Ioo_subset_Ioc_self hr) (hE r hr).1 j x).symm
  rcases hs.2.lt_or_eq with hlt | rfl
  · exact hint s ⟨hs.1, hlt⟩
  have hsm : s ∈ Icc 0 s := right_mem_Icc.2 hS.le
  have hcS : c s ≠ ⊤ := hc.finite s hs
  have lim := sum_eLpNorm_endpoint (α := 0) (p := 2) hS F
    (fun j r hr => hm j r (Ioc_subset_Icc_self hr))
    (fun j x => tendsto_box_endpoint (hcont j) hS ht' x)
    (B := fun r => C * D * (ENNReal.ofReal ((s / r) ^ (1 / 1000 : ℝ)) * c s))
    (B0 := C * D * c s)
    (ENNReal.Tendsto.const_mul (tendsto_envelope_bound hS _ hcS)
      (Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top hDtop))) (by
        filter_upwards [Ioo_mem_nhdsLT hS] with r hr
        rw [Real.rpow_zero, ENNReal.ofReal_one, one_mul]
        simp only [← heq r (Ioo_subset_Icc_self hr)]
        exact (hint r hr).trans (mul_le_mul' le_rfl (hc.le_endpoint (Ioo_subset_Ioc_self hr))))
  rw [Real.rpow_zero, ENNReal.ofReal_one, one_mul] at lim
  simpa only [heq s hsm] using lim

/-! ### The electric field -/

/-- **Proposition 6.2, (6.5)** (`eq:Ftx-env`). -/
theorem elec_envelope {lam : ℝ} (hlam : 0 < lam) (K : ℝ≥0) (n : ℕ) : ∃ C : ℝ≥0, ∀ (T S : ℝ)
    (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (c : ℝ → ℝ≥0∞) (t s : ℝ), 0 < S →
    IsSmoothDP lam T S A φ X → t ∈ Ioo 0 T → s ∈ Ioc 0 S →
    IsPathEnvelope K lam S (X t 0) (A.slice t) (dslice φ t) c →
    ENNReal.ofReal (s ^ (((n : ℝ) + 1) / 2)) * ∑ j, gradNorm (n + 1) 2 (A.elec t s j) ≤
      C * (1 + eLpNorm (dslice φ t s) ⊤ volume + ∑ j, eLpNorm ((X t 0).Dφ j) 2 volume) * c s := by
  obtain ⟨C, hC⟩ := core_elec_envelope hlam K n
  obtain ⟨C', hC'⟩ := IsSmoothExt.eLpNorm_scalar_top_le
  refine ⟨C, fun T S A φ X c t s hS h ht hs hc => ?_⟩
  have hT : 0 < T := ht.1.trans ht.2
  obtain ⟨B, ψ, E, Ψ, θ, hts, hg, -, -, hE, -⟩ := h.exists_tensionGauge hlam hS ht
  set D := ∑ j, eLpNorm ((X t 0).Dφ j) 2 volume with hD
  have hDtop : D ≠ ⊤ := (X t 0).dNorm_ne_top
  have hint : ∀ r ∈ Ioo 0 S,
      ENNReal.ofReal (r ^ (((n : ℝ) + 1) / 2)) * ∑ j, gradNorm (n + 1) 2 (A.elec t r j) ≤
        C * (1 + eLpNorm (fun x : Plane => ψ (r, x)) ⊤ volume + D) * c r := by
    intro r hr
    have key := hC S (X t 0) B ψ E Ψ c r hS hts (hg.isFreqEnvelope hc) hr
    have hjet : ∀ j, parNorm 0 0 (n + 1) 2 (fun z => (E j z : ℂ)) r =
        ENNReal.ofReal (r ^ (((n : ℝ) + 1) / 2)) * gradNorm (n + 1) 2 (A.elec t r j) := by
      intro j
      rw [parNorm_zero_ofReal (hts.smooth_E j) hr, (hE r hr).1 j, zero_add, Nat.cast_add,
        Nat.cast_one]
    simp only [hjet, ← Finset.mul_sum] at key
    exact key
  rcases hs.2.lt_or_eq with hlt | rfl
  · rw [← hg.eLpNorm_eq hs]
    exact hint s ⟨hs.1, hlt⟩
  · rw [← hg.eLpNorm_eq hs]
    have hel : ∀ r ∈ Icc 0 s, ∀ j, A.elec t r j = fun x => elecBox T s A j (r, (t, x)) :=
      fun r hr j => h.elec_eq_elecBox hr ht j
    simp only [hel s (right_mem_Icc.2 hS.le)]
    set P := eLpNorm (fun x : Plane => ψ (s, x)) ⊤ volume with hP
    have hPtop : P ≠ ⊤ := hts.ext.eLpNorm_scalar_top_ne_top hlam hs
    have hcS : c s ≠ ⊤ := hc.finite s hs
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ≥0∞))).add
      (tendsto_scalar_bound hS P D C' hDtop)).add (tendsto_const_nhds (x := D))
    have h1top : 1 + P + D ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hPtop⟩, hDtop⟩
    have h2 := ENNReal.Tendsto.mul
      (ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) h1 (Or.inr ENNReal.coe_ne_top))
      (Or.inr hcS) (tendsto_envelope_bound hS _ hcS)
      (Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top h1top))
    refine sum_gradNorm_endpoint hT hS (g := elecBox T s A) (fun j => h.smooth_elecBox hT hS j)
      ht _ (n + 1) 2 h2 ?_
    filter_upwards [Ioo_mem_nhdsLT hS] with r hr
    simp only [← hel r (Ioo_subset_Icc_self hr)]
    refine (hint r hr).trans ?_
    refine mul_le_mul' (mul_le_mul' le_rfl (add_le_add (add_le_add le_rfl ?_) le_rfl))
      (hc.le_endpoint (Ioo_subset_Ioc_self hr))
    exact hC' lam s (X t 0) B ψ r s hlam hts.ext hr.1 hr.2.le le_rfl

/-! ### The Schrödinger tension field -/

/-- **Proposition 6.2, (6.6)** (`eq:css-env`). -/
theorem schr_envelope {lam : ℝ} (hlam : 0 < lam) (K : ℝ≥0) (n : ℕ) : ∃ C : ℝ≥0, ∀ (T S : ℝ)
    (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (c : ℝ → ℝ≥0∞) (t s : ℝ), 0 < S →
    IsSmoothDP lam T S A φ X → t ∈ Ioo 0 T → s ∈ Ioc 0 S →
    IsPathEnvelope K lam S (X t 0) (A.slice t) (dslice φ t) c →
    pathNorm (A.slice t) (-(1 / 2)) n 2 (schrSlice lam A φ t) s ≤
      C * (eLpNorm (dslice φ t s) ⊤ volume * ∑ j, eLpNorm ((X t 0).Dφ j) 2 volume +
        ENNReal.ofReal S⁻¹) * c s := by
  obtain ⟨C, hC⟩ := core_schr_envelope hlam K n
  obtain ⟨C', hC'⟩ := IsSmoothExt.eLpNorm_scalar_top_le
  refine ⟨C, fun T S A φ X c t s hS h ht hs hc => ?_⟩
  have hT : 0 < T := ht.1.trans ht.2
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨B, ψ, E, Ψ, θ, hts, hg, hθ, hsl, hE, -⟩ := h.exists_tensionGauge hlam hS ht
  set D := ∑ j, eLpNorm ((X t 0).Dφ j) 2 volume with hD
  have hDtop : D ≠ ⊤ := (X t 0).dNorm_ne_top
  have hbox : ∀ r ∈ Icc 0 S,
      schrSlice lam A φ t r = dslice (schrBox lam T S A φ) t r :=
    fun r hr => h.schrSlice_eq_schrBox hT hS hr ht
  have hint : ∀ r ∈ Ioo 0 S,
      pathNorm (A.slice t) (-(1 / 2)) n 2 (schrSlice lam A φ t) r ≤
        C * (eLpNorm (fun x : Plane => ψ (r, x)) ⊤ volume * D + ENNReal.ofReal S⁻¹) * c r := by
    intro r hr
    have key := hC S (X t 0) B ψ E Ψ c r hS hts (hg.isFreqEnvelope hc) hr
    obtain ⟨T', hT', hB, -⟩ := hg.flow
    have hv : ContDiff ℝ ∞ (schrSlice lam A φ t r) := by
      rw [hbox r (Ioo_subset_Icc_self hr)]
      exact contDiff_slice_box (h.smooth_schrBox hT hS) (Ioo_subset_Icc_self hr) ht'
    rw [parNorm_of_gauge (hB.mono (prod_mono (Ioo_subset_Ioo_right hT'.le) Subset.rfl))
      hts.smooth_Ψ hr (hg.smooth_a r (Ioo_subset_Ioc_self hr))
      (hθ r (Ioo_subset_Ioc_self hr)) hv (hsl r (Ioo_subset_Ioc_self hr)) (hE r hr).2] at key
    exact key
  rcases hs.2.lt_or_eq with hlt | rfl
  · rw [← hg.eLpNorm_eq hs]
    exact hint s ⟨hs.1, hlt⟩
  · rw [← hg.eLpNorm_eq hs]
    have hpn : ∀ r ∈ Icc 0 s, pathNorm (A.slice t) (-(1 / 2)) n 2 (schrSlice lam A φ t) r =
        pathNorm (A.slice t) (-(1 / 2)) n 2 (dslice (schrBox lam T s A φ) t) r := by
      intro r hr
      unfold pathNorm
      rw [hbox r hr]
    rw [hpn s (right_mem_Icc.2 hS.le)]
    set P := eLpNorm (fun x : Plane => ψ (s, x)) ⊤ volume with hP
    have hPtop : P ≠ ⊤ := hts.ext.eLpNorm_scalar_top_ne_top hlam hs
    have hcS : c s ≠ ⊤ := hc.finite s hs
    have h1top : P * D + ENNReal.ofReal s⁻¹ ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hPtop hDtop, ENNReal.ofReal_ne_top⟩
    have h2 := ENNReal.Tendsto.mul
      (tendsto_scalar_rhs hS P D (ENNReal.ofReal s⁻¹) C C' hDtop)
      (Or.inr hcS) (tendsto_envelope_bound hS _ hcS)
      (Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top h1top))
    refine pathNorm_endpoint hT hS h.smooth_A (h.smooth_schrBox hT hS) ht _ n 2 h2 ?_
    filter_upwards [Ioo_mem_nhdsLT hS] with r hr
    rw [← hpn r (Ioo_subset_Icc_self hr)]
    refine (hint r hr).trans ?_
    refine mul_le_mul' (mul_le_mul' le_rfl (add_le_add (mul_le_mul' ?_ le_rfl) le_rfl))
      (hc.le_endpoint (Ioo_subset_Ioc_self hr))
    exact hC' lam s (X t 0) B ψ r s hlam hts.ext hr.1 hr.2.le le_rfl

end Magnetic
