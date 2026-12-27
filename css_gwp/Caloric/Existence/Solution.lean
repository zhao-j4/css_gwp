module

public import css_gwp.Caloric.Existence.Bound
public import css_gwp.Caloric.Existence.SourceBounds
public import css_gwp.Caloric.Existence.Traces
public import css_gwp.Caloric.Existence.Data
public import css_gwp.Caloric.Existence.FirstPass

/-!
# The solution built from the linear theory is a caloric flow

`φ = u + v`, where `u` and `v` solve the covariant heat equation with data in `L^∞` and `L⁴`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic.Existence

open Magnetic.Heat

/-- The data of the construction: `u` and `v` solve the covariant heat equation for the heat
connection of `X`, with data `u₀ ∈ L^∞` and `v₀ ∈ L⁴` adding up to `φ̄`, all bounded by `B`. -/
private structure Pair (X : FEConfig) (S : ℝ) (u₀ v₀ : Plane → ℂ) (u v : HPlane → ℂ)
    (B : ℝ≥0∞) : Prop where
  hB : B ≠ ⊤
  hB1 : 1 ≤ B
  hA : ∀ k, eLpNorm (X.a k) 4 volume ≤ B
  hu : LinSol X.a S ⊤ u₀ B u
  hv : LinSol X.a S 4 v₀ B v
  hsum : (fun x => u₀ x + v₀ x) =ᵐ[volume] X.φ
  h2 : ∀ x, ‖u₀ x‖ₑ ≤ B

variable {X : FEConfig} {S : ℝ} {u₀ v₀ : Plane → ℂ} {u v : HPlane → ℂ} {B : ℝ≥0∞}

/-- The constant `max {1, S}` which absorbs the differences of powers of `r ∈ (0, S)`. -/
private def cT (S : ℝ) : ℝ≥0∞ := ENNReal.ofReal (max 1 S)

private theorem cT_ne_top : cT S ≠ ⊤ := ENNReal.ofReal_ne_top

private theorem one_le_cT : 1 ≤ cT S := by
  rw [cT, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (le_max_left _ _)

/-- A function continuous on the slab has continuous time slices. -/
private theorem continuous_slice {F : Type*} [TopologicalSpace F] {f : HPlane → F}
    (hf : ContinuousOn f (slab S)) {r : ℝ} (hr : r ∈ Ioo 0 S) : Continuous fun x => f (r, x) :=
  hf.comp_continuous (Continuous.prodMk_right r) fun _ => ⟨hr, mem_univ _⟩

/-- A function smooth on the slab is differentiable at each of its points. -/
private theorem differentiableAt_of_slab {w : HPlane → ℂ} (hw : ContDiffOn ℝ ∞ w (slab S))
    {z : HPlane} (hz : z ∈ slab S) : DifferentiableAt ℝ w z :=
  (hw.contDiffAt ((isOpen_slab' S).mem_nhds hz)).differentiableAt (by simp)

/-- The spatial derivatives of a smooth function are continuous on the slab. -/
private theorem continuousOn_fderiv_ex {w : HPlane → ℂ} (hw : ContDiffOn ℝ ∞ w (slab S))
    (k : Fin 2) : ContinuousOn (fun z => fderiv ℝ w z (ex k)) (slab S) :=
  (hw.continuousOn_fderiv_of_isOpen (isOpen_slab' S) (by simp)).clm_apply continuousOn_const

/-- The components of the heat connection are continuous on the slab. -/
private theorem continuousOn_hc (X : FEConfig) (k : Fin 2) :
    ContinuousOn (fun z => (hc X k z : ℂ)) (slab S) :=
  Complex.continuous_ofReal.comp_continuousOn (hc_smooth X k S).continuousOn

/-- A continuous function on the slab gives a measurable `‖·‖` there. -/
private theorem aemeasurable_enorm_slab {f : HPlane → ℂ} (hf : ContinuousOn f (slab S)) :
    AEMeasurable (fun z => ‖f z‖ₑ) (volume.restrict (slab S)) :=
  (hf.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)).eNorm

/-- `u + v` is smooth on the slab. -/
private theorem Pair.smooth (H : Pair X S u₀ v₀ u v B) : ContDiffOn ℝ ∞ (u + v) (slab S) :=
  H.hu.smooth.add H.hv.smooth

/-- The source of `u + v` is bounded in `L⁴` by `12 c B³ r^{-3/4}`. -/
private theorem Pair.source_four (H : Pair X S u₀ v₀ u v B) : ∀ r ∈ Ioo 0 S,
    eLpNorm (fun x => picardSource (heatConn X.a) (u + v) (r, x)) 4 volume ≤
      (12 * (cT S * B * B * B)) * ENNReal.ofReal (r ^ (-(3 / 4) : ℝ)) := by
  intro r hr
  have e : (fun x => picardSource (heatConn X.a) (u + v) (r, x)) =
      (fun x => picardSource (heatConn X.a) u (r, x)) +
        fun x => picardSource (heatConn X.a) v (r, x) :=
    funext fun x => picardSource_add _
      (differentiableAt_of_slab H.hu.smooth ⟨hr, mem_univ _⟩)
      (differentiableAt_of_slab H.hv.smooth ⟨hr, mem_univ _⟩)
  rw [e, show (12 : ℝ≥0∞) = 6 + 6 by norm_num, add_mul, add_mul]
  exact (eLpNorm_add_le (by norm_num)).trans (add_le_add
    (eLpNorm_source_top_le H.hB1 H.hA H.hu r hr) (eLpNorm_source_four_le H.hB1 H.hA H.hv r hr))

private theorem Pair.source_const_ne_top (H : Pair X S u₀ v₀ u v B) :
    (12 * (cT S * B * B * B)) ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top cT_ne_top H.hB) H.hB) H.hB)

private theorem Pair.memLp_u₀ (H : Pair X S u₀ v₀ u v B) : MemLp u₀ ⊤ volume :=
  (memLp_iff_eLpNorm_of_ne_zero (by simp)).2 (H.hu.data.trans_lt H.hB.lt_top)

private theorem Pair.memLp_v₀ (H : Pair X S u₀ v₀ u v B) : MemLp v₀ 4 volume :=
  (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 (H.hv.data.trans_lt H.hB.lt_top)

/-- The Duhamel formula for the sum: `u + v = e^{sΔ}(u₀ + v₀) + ∫₀^s e^{(s-r)Δ} N(r) dr`,
where `N` is the source of `u + v`. -/
private theorem Pair.duhamel_add (H : Pair X S u₀ v₀ u v B) : ∀ z ∈ slab S,
    (u + v) z = heat z.1 (u₀ + v₀) z.2 + duhamel (picardSource (heatConn X.a) (u + v)) z := by
  intro z hz
  have h14 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have hs : z.1 ∈ Ioo 0 S := hz.1
  set N : HPlane → ℂ := picardSource (heatConn X.a) (u + v) with hN
  set Nu : HPlane → ℂ := picardSource (heatConn X.a) u with hNu
  set Nv : HPlane → ℂ := picardSource (heatConn X.a) v with hNv
  have hNuc : ContinuousOn Nu (slab S) := continuousOn_picardSource X H.hu.smooth
  have hNvc : ContinuousOn Nv (slab S) := continuousOn_picardSource X H.hv.smooth
  have h6 : (6 * (cT S * B * B * B)) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top cT_ne_top H.hB) H.hB) H.hB)
  have hNu4 : ∀ r ∈ Ioo 0 S, eLpNorm (fun x => Nu (r, x)) 4 volume ≤
      (6 * (cT S * B * B * B)) * ENNReal.ofReal (r ^ (-(3 / 4) : ℝ)) :=
    eLpNorm_source_top_le H.hB1 H.hA H.hu
  have hNv4 : ∀ r ∈ Ioo 0 S, eLpNorm (fun x => Nv (r, x)) 4 volume ≤
      (6 * (cT S * B * B * B)) * ENNReal.ofReal (r ^ (-(3 / 4) : ℝ)) :=
    eLpNorm_source_four_le H.hB1 H.hA H.hv
  have hadd : duhamel N z = duhamel Nu z + duhamel Nv z := by
    unfold duhamel
    have i1 := integrable_duhamel_integrand hNuc h6 hNu4 hs z.2
    have i2 := integrable_duhamel_integrand hNvc h6 hNv4 hs z.2
    rw [← integral_add i1 i2]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hrS : r ∈ Ioo 0 S := ⟨hr.1, hr.2.trans hs.2⟩
    have m : ∀ (G : HPlane → ℂ), ContinuousOn G (slab S) →
        eLpNorm (fun x => G (r, x)) 4 volume ≤
          (6 * (cT S * B * B * B)) * ENNReal.ofReal (r ^ (-(3 / 4) : ℝ)) →
        HeatAdm fun x => G (r, x) := fun G _ h =>
      heatAdm_of_memLp h14 ((memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2
        (h.trans_lt (ENNReal.mul_lt_top h6.lt_top ENNReal.ofReal_lt_top)))
    have e : (fun y => N (r, y)) = (fun y => Nu (r, y)) + fun y => Nv (r, y) :=
      funext fun x => picardSource_add _
        (differentiableAt_of_slab H.hu.smooth ⟨hrS, mem_univ _⟩)
        (differentiableAt_of_slab H.hv.smooth ⟨hrS, mem_univ _⟩)
    change heat (z.1 - r) (fun y => N (r, y)) z.2 = _
    rw [e]
    exact heat_add (m Nu hNuc (hNu4 r hrS)) (m Nv hNvc (hNv4 r hrS)) (sub_pos.2 hr.2) z.2
  rw [hadd, Pi.add_apply, H.hu.duh z hz, H.hv.duh z hz,
    heat_add (heatAdm_of_memLp le_top H.memLp_u₀) (heatAdm_of_memLp h14 H.memLp_v₀) hs.1]
  change _ + duhamel Nu z + (_ + duhamel Nv z) = _
  ring

/-- The part `i a_j u₀` of `∂_j` of the data. -/
private def g4 (X : FEConfig) (u₀ : Plane → ℂ) : Fin 2 → Plane → ℂ :=
  fun j x => Complex.I * (X.a j x : ℂ) * u₀ x

/-- The part `D_j φ̄ + i a_j v₀` of `∂_j` of the data. -/
private def g2 (X : FEConfig) (v₀ : Plane → ℂ) : Fin 2 → Plane → ℂ :=
  fun j x => X.Dφ j x + Complex.I * (X.a j x : ℂ) * v₀ x

/-- `∂_j (u₀ + v₀)`, propagated by the heat flow, is `e^{sΔ} g₂ + e^{sΔ} g₄` with `g₄ ∈ L⁴` and
`g₂ ∈ L²`. -/
private theorem Pair.data (H : Pair X S u₀ v₀ u v B) :
    (∀ j, eLpNorm (g4 X u₀ j) 4 volume ≤ B * B) ∧ (∀ j, MemLp (g4 X u₀ j) 4 volume) ∧
      (∀ j, MemLp (g2 X v₀ j) 2 volume) ∧
      ∀ j, ∀ s : ℝ, 0 < s → ∀ x, fderiv ℝ (heat s (u₀ + v₀)) x (e j) =
        heat s (g2 X v₀ j) x + heat s (g4 X u₀ j) x :=
  data_gradient X H.memLp_u₀ H.memLp_v₀ H.hsum H.hB H.hA H.h2 rfl rfl

/-- The derivative of `u + v` differs from the free evolution of the derivative of the data by at
most the derivative of the Duhamel term. -/
private theorem Pair.enorm_fderiv_sub_le (H : Pair X S u₀ v₀ u v B) (j : Fin 2) {s : ℝ}
    (hs : s ∈ Ioo 0 S) (x : Plane) :
    ‖fderiv ℝ (u + v) (s, x) (ex j) - (heat s (g2 X v₀ j) x + heat s (g4 X u₀ j) x)‖ₑ ≤
      ∫⁻ r in Ioo 0 s, ‖fderiv ℝ (heat (s - r)
        (fun y => picardSource (heatConn X.a) (u + v) (r, y))) x (e j)‖ₑ := by
  have hz : ((s, x) : HPlane) ∈ slab S := ⟨hs, mem_univ _⟩
  have hd := differentiableAt_of_slab H.smooth hz
  have h := fderiv_duhamel (continuousOn_picardSource X H.smooth) H.source_const_ne_top
    H.source_four hs x j
  have hadφ : HeatAdm (u₀ + v₀) := by
    have h1 : HeatAdm u₀ := heatAdm_of_memLp le_top H.memLp_u₀
    have h2 : HeatAdm v₀ := heatAdm_of_memLp (by norm_num) H.memLp_v₀
    unfold HeatAdm at h1 h2 ⊢
    refine (h1.add h2).congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.add_apply, smul_add]
  have eφ : (fun y => (u + v) (s, y)) = fun y => heat s (u₀ + v₀) y +
        duhamel (picardSource (heatConn X.a) (u + v)) (s, y) :=
    funext fun y => H.duhamel_add (s, y) ⟨hs, mem_univ _⟩
  have e' : fderiv ℝ (u + v) (s, x) (ex j) = heat s (g2 X v₀ j) x + heat s (g4 X u₀ j) x +
      fderiv ℝ (fun y => duhamel (picardSource (heatConn X.a) (u + v)) (s, y)) x (e j) := by
    rw [fderiv_ex_slice hd]
    change fderiv ℝ (fun y => (u + v) (s, y)) x (e j) = _
    rw [eφ, fderiv_fun_add ((differentiable_heat hadφ hs.1) x) h.1, add_apply,
      H.data.2.2.2 j s hs.1 x]
  rw [e', add_sub_cancel_left]
  exact h.2

/-- A pointwise splitting `‖N(r)‖ ≤ n₄(r) + n₂(r)` of a source into an `L⁴` part and an `L²` part,
both of size `M r^{-β}`. -/
private structure SourceSplit (S : ℝ) (N : HPlane → ℂ) (M : ℝ≥0∞) (β : ℝ)
    (n4 n2 : ℝ → Plane → ℝ≥0∞) : Prop where
  meas4 : Measurable (Function.uncurry n4)
  meas2 : Measurable (Function.uncurry n2)
  le : ∀ᵐ r ∂(volume.restrict (Ioo 0 S)), ∀ᵐ y, ‖N (r, y)‖ₑ ≤ n4 r y + n2 r y
  norm : ∀ᵐ r ∂(volume.restrict (Ioo 0 S)),
    eLpNorm (n4 r) 4 volume ≤ M * ENNReal.ofReal (r ^ (-β)) ∧
      eLpNorm (n2 r) 2 volume ≤ M * ENNReal.ofReal (r ^ (-β))

/-- A splitting of the source gives a splitting of the derivative of the Duhamel term, with a gain
of `s^{1/2}`. -/
private theorem Pair.split_of_sourceSplit (H : Pair X S u₀ v₀ u v B) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    {β : ℝ} (hβ : β ≤ 1 / 2) {n4 n2 : ℝ → Plane → ℝ≥0∞}
    (hn : SourceSplit S (picardSource (heatConn X.a) (u + v)) M β n4 n2) {s : ℝ}
    (hs : s ∈ Ioo 0 S) :
    (∀ j x, ‖fderiv ℝ (u + v) (s, x) (ex j) -
        (heat s (g2 X v₀ j) x + heat s (g4 X u₀ j) x)‖ₑ ≤ dW n4 s x + dW n2 s x) ∧
      eLpNorm (dW n4 s) 4 volume ≤ 16 * M * ENNReal.ofReal (s ^ (1 / 2 - β)) ∧
      eLpNorm (dW n2 s) 2 volume ≤ 16 * M * ENNReal.ofReal (s ^ (1 / 2 - β)) := by
  have hsub : Ioo 0 s ⊆ Ioo 0 S := Ioo_subset_Ioo_right hs.2.le
  have hb' := ae_restrict_of_ae_restrict_of_subset hsub hn.le
  have hn' := ae_restrict_of_ae_restrict_of_subset hsub hn.norm
  have hNmem : ∀ r ∈ Ioo 0 S,
      MemLp (fun x => picardSource (heatConn X.a) (u + v) (r, x)) 4 volume := fun r hr =>
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 ((H.source_four r hr).trans_lt
      (ENNReal.mul_lt_top H.source_const_ne_top.lt_top ENNReal.ofReal_lt_top))
  refine ⟨fun j x => (H.enorm_fderiv_sub_le j hs x).trans
    (lintegral_dheat_le_dW hn.meas4 (fun r hr => hNmem r (hsub hr)) hb' x j), ?_, ?_⟩
  · exact eLpNorm_dW_le hn.meas4 (by norm_num) (by norm_num) hM hs.1 hβ
      (hn'.mono fun r h => h.1)
  · exact eLpNorm_dW_le hn.meas2 (by norm_num) ENNReal.ofNat_ne_top hM hs.1 hβ
      (hn'.mono fun r h => h.2)

/-- `‖N(u + v)‖ ≤ Σ_k (2 |a_k| |∂_k(u + v)| + |a_k|² |u + v|)`, after bounding `|∂_k(u + v)|`
by `d k` and using `|u + v| ≤ |u| + |v|`. -/
private theorem enorm_source_add_le (X : FEConfig) (u v : HPlane → ℂ) (z : HPlane)
    {d : Fin 2 → ℝ≥0∞} (hd : ∀ k, ‖fderiv ℝ (u + v) z (ex k)‖ₑ ≤ d k) :
    ‖picardSource (heatConn X.a) (u + v) z‖ₑ ≤
      ∑ k, (2 * (‖(hc X k z : ℂ)‖ₑ * d k) +
        ‖(hc X k z : ℂ)‖ₑ * ‖(hc X k z : ℂ)‖ₑ * (‖u z‖ₑ + ‖v z‖ₑ)) := by
  refine (enorm_picardSource_le X (u + v) z).trans (Finset.sum_le_sum fun k _ => ?_)
  exact add_le_add (mul_le_mul_right (mul_le_mul_right (hd k) _) _)
    (mul_le_mul_right (eNorm_add_le _ _) _)

/-- First pass: using only the a priori bounds `|∂u| ≲ r^{-1/2}` and `‖∂v‖_{L⁴} ≲ r^{-1/2}`, the
source splits into `L⁴ + L²` with size `r^{-1/2}`. -/
private theorem Pair.first_pass (H : Pair X S u₀ v₀ u v B) :
    ∃ n4 n2, SourceSplit S (picardSource (heatConn X.a) (u + v))
      (8 * (cT S * cT S * B * B * B)) (1 / 2) n4 n2 := by
  set T1u : Fin 2 → HPlane → ℂ := fun k z => (hc X k z : ℂ) * fderiv ℝ u z (ex k) with hT1u
  set T1v : Fin 2 → HPlane → ℂ := fun k z => (hc X k z : ℂ) * fderiv ℝ v z (ex k) with hT1v
  set T2u : Fin 2 → HPlane → ℂ := fun k z => (hc X k z : ℂ) * (hc X k z : ℂ) * u z with hT2u
  set T2v : Fin 2 → HPlane → ℂ := fun k z => (hc X k z : ℂ) * (hc X k z : ℂ) * v z with hT2v
  have c1u : ∀ k, ContinuousOn (T1u k) (slab S) := fun k =>
    (continuousOn_hc X k).mul (continuousOn_fderiv_ex H.hu.smooth k)
  have c1v : ∀ k, ContinuousOn (T1v k) (slab S) := fun k =>
    (continuousOn_hc X k).mul (continuousOn_fderiv_ex H.hv.smooth k)
  have c2u : ∀ k, ContinuousOn (T2u k) (slab S) := fun k =>
    ((continuousOn_hc X k).mul (continuousOn_hc X k)).mul H.hu.smooth.continuousOn
  have c2v : ∀ k, ContinuousOn (T2v k) (slab S) := fun k =>
    ((continuousOn_hc X k).mul (continuousOn_hc X k)).mul H.hv.smooth.continuousOn
  have haem := @aemeasurable_enorm_slab S
  obtain ⟨n4, hn4m, hn4e⟩ := exists_measurable_rep (S := S)
    (F := fun z => ∑ k, (‖T1u k z‖ₑ + ‖T1u k z‖ₑ))
    (Finset.aemeasurable_fun_sum _ fun k _ => (haem (c1u k)).add (haem (c1u k)))
  obtain ⟨n2, hn2m, hn2e⟩ := exists_measurable_rep (S := S)
    (F := fun z => ∑ k, (‖T2u k z‖ₑ + (‖T1v k z‖ₑ + ‖T1v k z‖ₑ) + ‖T2v k z‖ₑ))
    (Finset.aemeasurable_fun_sum _ fun k _ => ((haem (c2u k)).add
      ((haem (c1v k)).add (haem (c1v k)))).add (haem (c2v k)))
  refine ⟨n4, n2, hn4m, hn2m, ?_, ?_⟩
  · filter_upwards [hn4e, hn2e, ae_restrict_mem measurableSet_Ioo] with r h4 h2' hr
    filter_upwards [h4, h2'] with y hy4 hy2
    have hz : ((r, y) : HPlane) ∈ slab S := ⟨hr, mem_univ _⟩
    have e1 : ∀ k, ‖fderiv ℝ (u + v) (r, y) (ex k)‖ₑ ≤
        ‖fderiv ℝ u (r, y) (ex k)‖ₑ + ‖fderiv ℝ v (r, y) (ex k)‖ₑ := by
      intro k
      rw [fderiv_add (differentiableAt_of_slab H.hu.smooth hz)
        (differentiableAt_of_slab H.hv.smooth hz), add_apply]
      exact eNorm_add_le _ _
    rw [← hy4, ← hy2, ← Finset.sum_add_distrib]
    refine (enorm_source_add_le X u v (r, y) e1).trans_eq (Finset.sum_congr rfl fun k _ => ?_)
    simp only [hT1u, hT1v, hT2u, hT2v, eNorm_mul]
    ring
  · filter_upwards [hn4e, hn2e, ae_restrict_mem measurableSet_Ioo] with r h4 h2' hr
    rw [eLpNorm_congr_ae (h4.mono fun x hx => hx.symm),
      eLpNorm_congr_ae (h2'.mono fun x hx => hx.symm)]
    exact eLpNorm_first_pass H.hB1 H.hA H.hu H.hv hr

/-- A uniform in time splitting `|∂_j φ(r)| ≤ h₄ + h₂` with `‖h₄‖_{L⁴}, ‖h₂‖_{L²} ≤ M`. -/
private structure GradSplit (S : ℝ) (φ : HPlane → ℂ) (M : ℝ≥0∞)
    (h4 h2 : Fin 2 → ℝ → Plane → ℝ≥0∞) : Prop where
  meas4 : ∀ j, Measurable (Function.uncurry (h4 j))
  meas2 : ∀ j, Measurable (Function.uncurry (h2 j))
  le : ∀ j, ∀ r ∈ Ioo 0 S, ∀ x, ‖fderiv ℝ φ (r, x) (ex j)‖ₑ ≤ h4 j r x + h2 j r x
  norm4 : ∀ j, ∀ r ∈ Ioo 0 S, eLpNorm (h4 j r) 4 volume ≤ M
  norm2 : ∀ j, ∀ r ∈ Ioo 0 S, eLpNorm (h2 j r) 2 volume ≤ M

/-- The first pass gives a uniform splitting of the derivative of `u + v`: the free part is bounded
by the norms of the data, and the Duhamel part gains `s^{1/2}`, which compensates `r^{-1/2}`. -/
private theorem Pair.gradSplit (H : Pair X S u₀ v₀ u v B) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    {n4 n2 : ℝ → Plane → ℝ≥0∞}
    (hn : SourceSplit S (picardSource (heatConn X.a) (u + v)) M (1 / 2) n4 n2) :
    GradSplit S (u + v)
      (B * B + (eLpNorm (g2 X v₀ 0) 2 volume + eLpNorm (g2 X v₀ 1) 2 volume) + 16 * M)
      (fun j r x => ‖heat r (g4 X u₀ j) x‖ₑ + dW n4 r x)
      (fun j r x => ‖heat r (g2 X v₀ j) x‖ₑ + dW n2 r x) := by
  have h14 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  obtain ⟨hg4B, hg4mem, hg2mem, -⟩ := H.data
  have hg4m : ∀ j, AEStronglyMeasurable (g4 X u₀ j) volume := fun j =>
    (hg4mem j).aestronglyMeasurable
  have hD : ∀ r ∈ Ioo 0 S, _ := fun r hr => H.split_of_sourceSplit hM le_rfl hn hr
  simp only [sub_self, Real.rpow_zero, ENNReal.ofReal_one, mul_one] at hD
  refine ⟨fun j => (measurable_heat_uncurry (hg4m j)).measurable.eNorm.add
      (measurable_dW hn.meas4),
    fun j => (measurable_heat_uncurry (hg2mem j).aestronglyMeasurable).measurable.eNorm.add
      (measurable_dW hn.meas2), fun j r hr x => ?_, fun j r hr => ?_, fun j r hr => ?_⟩
  · have e : fderiv ℝ (u + v) (r, x) (ex j) =
        heat r (g4 X u₀ j) x + heat r (g2 X v₀ j) x + (fderiv ℝ (u + v) (r, x) (ex j) -
          (heat r (g2 X v₀ j) x + heat r (g4 X u₀ j) x)) := by
      ring
    nth_rw 1 [e]
    refine (eNorm_add_le _ _).trans
      ((add_le_add (eNorm_add_le _ _) ((hD r hr).1 j x)).trans_eq ?_)
    ring
  · have mh : AEStronglyMeasurable (heat r (g4 X u₀ j)) volume :=
      (continuous_heat (heatAdm_of_memLp h14 (hg4mem j)) hr.1).aestronglyMeasurable
    refine (eLpNorm_add_le h14).trans (add_le_add ?_ (hD r hr).2.1)
    rw [eLpNorm_eNorm _ mh]
    exact (eLpNorm_heat_le_self (hg4m j) hr.1 h14).trans ((hg4B j).trans le_self_add)
  · have mh : AEStronglyMeasurable (heat r (g2 X v₀ j)) volume :=
      (continuous_heat (heatAdm_of_memLp one_le_two (hg2mem j)) hr.1).aestronglyMeasurable
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ (hD r hr).2.2)
    rw [eLpNorm_eNorm _ mh]
    refine (eLpNorm_heat_le_self (hg2mem j).aestronglyMeasurable hr.1 one_le_two).trans ?_
    refine le_trans ?_ le_add_self
    fin_cases j
    · exact le_self_add
    · exact le_add_self

/-- Multiplying by the connection costs `r^{-1/4} B`, since `|a_k(r)| ≤ r^{-1/4} B`. -/
private theorem eLpNorm_hc_mul_le {B : ℝ≥0∞} (hA : ∀ k, eLpNorm (X.a k) 4 volume ≤ B)
    (k : Fin 2) {r : ℝ} (hr : r ∈ Ioo 0 S) {h : Plane → ℝ≥0∞} (hh : Measurable h) (p : ℝ≥0∞) :
    eLpNorm (fun x => ‖(hc X k (r, x) : ℂ)‖ₑ * h x) p volume ≤
      (ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) * B) * eLpNorm h p volume := by
  have mn : AEMeasurable (fun x => ‖(hc X k (r, x) : ℂ)‖ₑ) volume :=
    (continuous_slice (continuousOn_hc X k) hr).aestronglyMeasurable.eNorm
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (g := h) p
    (mn.mul hh.aemeasurable).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  simp only [eNorm_eq_self]
  exact mul_le_mul_left ((enorm_hc_le k hr.1 x).trans (mul_le_mul_right (hA k) _)) _

/-- The `L⁴` part of the second pass: `Σ_k 2 |a_k| h₄`. -/
private theorem Pair.second_pass_four (H : Pair X S u₀ v₀ u v B) {M1 : ℝ≥0∞}
    {h4 : Fin 2 → ℝ → Plane → ℝ≥0∞} (h4m : ∀ j, Measurable (Function.uncurry (h4 j)))
    {r : ℝ} (hr : r ∈ Ioo 0 S) (n4 : ∀ j, eLpNorm (h4 j r) 4 volume ≤ M1) :
    eLpNorm (fun x => ∑ k, (‖(hc X k (r, x) : ℂ)‖ₑ * h4 k r x +
        ‖(hc X k (r, x) : ℂ)‖ₑ * h4 k r x)) 4 volume ≤
      (8 * (cT S * B * B * B + cT S * B * M1)) * ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) := by
  have h14 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have hk : ∀ k, eLpNorm (fun x => ‖(hc X k (r, x) : ℂ)‖ₑ * h4 k r x) 4 volume ≤
      (cT S * B * M1) * ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) := by
    intro k
    refine (eLpNorm_hc_mul_le H.hA k hr ((h4m k).comp measurable_prodMk_left) 4).trans
      ((mul_le_mul_right (n4 k) _).trans ?_)
    calc ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) * B * M1
        = (1 * B * M1) * ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) := by ring
      _ ≤ _ := by gcongr; exact one_le_cT
  rw [show (fun x => ∑ k, (‖(hc X k (r, x) : ℂ)‖ₑ * h4 k r x +
      ‖(hc X k (r, x) : ℂ)‖ₑ * h4 k r x)) = fun x => _ from
    funext fun x => Fin.sum_univ_two _]
  refine (eLpNorm_add_le h14).trans ((add_le_add
    ((eLpNorm_add_le h14).trans (add_le_add (hk 0) (hk 0)))
    ((eLpNorm_add_le h14).trans (add_le_add (hk 1) (hk 1)))).trans ?_)
  calc _ = 4 * ((cT S * B * M1) * ENNReal.ofReal (r ^ (-(1 / 4) : ℝ))) := by ring
    _ ≤ 8 * ((cT S * B * B * B + cT S * B * M1) * ENNReal.ofReal (r ^ (-(1 / 4) : ℝ))) := by
      gcongr
      · norm_num
      · exact le_add_self
    _ = _ := by ring

/-- The `L²` part of the second pass: `Σ_k (|a_k|² |u| + 2 |a_k| h₂ + |a_k|² |v|)`. -/
private theorem Pair.second_pass_two (H : Pair X S u₀ v₀ u v B) {M1 : ℝ≥0∞}
    {h2f : Fin 2 → ℝ → Plane → ℝ≥0∞} (h2m : ∀ j, Measurable (Function.uncurry (h2f j)))
    {r : ℝ} (hr : r ∈ Ioo 0 S) (n2 : ∀ j, eLpNorm (h2f j r) 2 volume ≤ M1) :
    eLpNorm (fun x => ∑ k, (‖(hc X k (r, x) : ℂ) * (hc X k (r, x) : ℂ) * u (r, x)‖ₑ +
        (‖(hc X k (r, x) : ℂ)‖ₑ * h2f k r x + ‖(hc X k (r, x) : ℂ)‖ₑ * h2f k r x) +
        ‖(hc X k (r, x) : ℂ) * (hc X k (r, x) : ℂ) * v (r, x)‖ₑ)) 2 volume ≤
      (8 * (cT S * B * B * B + cT S * B * M1)) * ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) := by
  set Z := (cT S * B * B * B + cT S * B * M1) * ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) with hZ
  have hq : (1 : ℝ≥0∞) ≤ cT S * ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) := by
    have h : ENNReal.ofReal (r ^ (-(0 : ℝ))) ≤
        cT S * ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) :=
      rpow_le_max hr (by norm_num) (by norm_num)
    simpa using h
  have cw : ∀ (k : Fin 2) (w : HPlane → ℂ), ContinuousOn w (slab S) →
      Continuous fun x => (hc X k (r, x) : ℂ) * (hc X k (r, x) : ℂ) * w (r, x) :=
    fun k w hw => continuous_slice (((continuousOn_hc X k).mul (continuousOn_hc X k)).mul hw) hr
  have hk : ∀ k, eLpNorm (fun x => ‖(hc X k (r, x) : ℂ) * (hc X k (r, x) : ℂ) * u (r, x)‖ₑ +
      (‖(hc X k (r, x) : ℂ)‖ₑ * h2f k r x + ‖(hc X k (r, x) : ℂ)‖ₑ * h2f k r x) +
      ‖(hc X k (r, x) : ℂ) * (hc X k (r, x) : ℂ) * v (r, x)‖ₑ) 2 volume ≤ 4 * Z := by
    intro k
    have haav := eLpNorm_sq_mul_le H.hA H.hu H.hv k hr
    have h1 : eLpNorm (fun x => ‖(hc X k (r, x) : ℂ) * (hc X k (r, x) : ℂ) * u (r, x)‖ₑ)
        2 volume ≤ Z := by
      rw [eLpNorm_eNorm _ (cw k u H.hu.smooth.continuousOn).aestronglyMeasurable]
      refine haav.1.trans ?_
      calc B * B * B = B * B * B * 1 := by ring
        _ ≤ B * B * B * (cT S * ENNReal.ofReal (r ^ (-(1 / 4) : ℝ))) := by gcongr
        _ = (cT S * B * B * B) * ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) := by ring
        _ ≤ Z := mul_le_mul_left le_self_add _
    have h3 : eLpNorm (fun x => ‖(hc X k (r, x) : ℂ)‖ₑ * h2f k r x) 2 volume ≤ Z := by
      refine (eLpNorm_hc_mul_le H.hA k hr ((h2m k).comp measurable_prodMk_left) 2).trans
        ((mul_le_mul_right (n2 k) _).trans ?_)
      calc ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) * B * M1
          = (1 * B * M1) * ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) := by ring
        _ ≤ (cT S * B * M1) * ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) := by
          gcongr; exact one_le_cT
        _ ≤ Z := mul_le_mul_left le_add_self _
    have h5 : eLpNorm (fun x => ‖(hc X k (r, x) : ℂ) * (hc X k (r, x) : ℂ) * v (r, x)‖ₑ)
        2 volume ≤ Z := by
      rw [eLpNorm_eNorm _ (cw k v H.hv.smooth.continuousOn).aestronglyMeasurable]
      refine haav.2.trans ?_
      calc ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) * B * B * B
          = (1 * B * B * B) * ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) := by ring
        _ ≤ (cT S * B * B * B) * ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) := by
          gcongr; exact one_le_cT
        _ ≤ Z := mul_le_mul_left le_self_add _
    have m3 : AEStronglyMeasurable
        (fun x => ‖(hc X k (r, x) : ℂ)‖ₑ * h2f k r x) volume :=
      ((continuous_slice (continuousOn_hc X k) hr).aestronglyMeasurable.eNorm.mul
        ((h2m k).comp measurable_prodMk_left).aemeasurable).aestronglyMeasurable
    refine (eLpNorm_add_le one_le_two).trans ((add_le_add ((eLpNorm_add_le one_le_two).trans
      (add_le_add h1 ((eLpNorm_add_le one_le_two).trans (add_le_add h3 h3))))
      h5).trans_eq ?_)
    ring
  rw [show (fun x => ∑ k, (‖(hc X k (r, x) : ℂ) * (hc X k (r, x) : ℂ) * u (r, x)‖ₑ +
      (‖(hc X k (r, x) : ℂ)‖ₑ * h2f k r x + ‖(hc X k (r, x) : ℂ)‖ₑ * h2f k r x) +
      ‖(hc X k (r, x) : ℂ) * (hc X k (r, x) : ℂ) * v (r, x)‖ₑ)) = fun x => _ from
    funext fun x => Fin.sum_univ_two _]
  refine (eLpNorm_add_le one_le_two).trans ((add_le_add (hk 0) (hk 1)).trans_eq ?_)
  rw [hZ]
  ring

/-- Second pass: inserting the uniform splitting of `∂(u + v)` into the source improves the time
singularity from `r^{-1/2}` to `r^{-1/4}`. -/
private theorem Pair.second_pass (H : Pair X S u₀ v₀ u v B) {M1 : ℝ≥0∞}
    {h4 h2f : Fin 2 → ℝ → Plane → ℝ≥0∞} (hg : GradSplit S (u + v) M1 h4 h2f) :
    ∃ m4 m2, SourceSplit S (picardSource (heatConn X.a) (u + v))
      (8 * (cT S * B * B * B + cT S * B * M1)) (1 / 4) m4 m2 := by
  have haem := @aemeasurable_enorm_slab S
  have c2 : ∀ (k : Fin 2) (w : HPlane → ℂ), ContinuousOn w (slab S) →
      ContinuousOn (fun z => (hc X k z : ℂ) * (hc X k z : ℂ) * w z) (slab S) := fun k w hw =>
    ((continuousOn_hc X k).mul (continuousOn_hc X k)).mul hw
  have hac : ∀ k, AEMeasurable (fun z => ‖(hc X k z : ℂ)‖ₑ) (volume.restrict (slab S)) :=
    fun k => haem (continuousOn_hc X k)
  obtain ⟨m4, hm4m, hm4e⟩ := exists_measurable_rep (S := S)
    (F := fun z => ∑ k, (‖(hc X k z : ℂ)‖ₑ * h4 k z.1 z.2 + ‖(hc X k z : ℂ)‖ₑ * h4 k z.1 z.2))
    (Finset.aemeasurable_fun_sum _ fun k _ =>
      ((hac k).mul (hg.meas4 k).aemeasurable).add ((hac k).mul (hg.meas4 k).aemeasurable))
  obtain ⟨m2, hm2m, hm2e⟩ := exists_measurable_rep (S := S)
    (F := fun z => ∑ k, (‖(hc X k z : ℂ) * (hc X k z : ℂ) * u z‖ₑ +
      (‖(hc X k z : ℂ)‖ₑ * h2f k z.1 z.2 + ‖(hc X k z : ℂ)‖ₑ * h2f k z.1 z.2) +
      ‖(hc X k z : ℂ) * (hc X k z : ℂ) * v z‖ₑ))
    (Finset.aemeasurable_fun_sum _ fun k _ => ((haem (c2 k u H.hu.smooth.continuousOn)).add
      (((hac k).mul (hg.meas2 k).aemeasurable).add
        ((hac k).mul (hg.meas2 k).aemeasurable))).add (haem (c2 k v H.hv.smooth.continuousOn)))
  refine ⟨m4, m2, hm4m, hm2m, ?_, ?_⟩
  · filter_upwards [hm4e, hm2e, ae_restrict_mem measurableSet_Ioo] with r g4' g2' hr
    filter_upwards [g4', g2'] with y hy4 hy2
    rw [← hy4, ← hy2, ← Finset.sum_add_distrib]
    refine (enorm_source_add_le X u v (r, y) fun k => hg.le k r hr y).trans_eq
      (Finset.sum_congr rfl fun k _ => ?_)
    simp only [eNorm_mul]
    ring
  · filter_upwards [hm4e, hm2e, ae_restrict_mem measurableSet_Ioo] with r g4' g2' hr
    rw [eLpNorm_congr_ae (g4'.mono fun x hx => hx.symm),
      eLpNorm_congr_ae (g2'.mono fun x hx => hx.symm)]
    exact ⟨H.second_pass_four hg.meas4 hr fun j => hg.norm4 j r hr,
      H.second_pass_two hg.meas2 hr fun j => hg.norm2 j r hr⟩

/-- A uniform splitting of `∂_j(u + v)` gives a uniform `L⁴ + L²` splitting of the covariant
derivative `D_j(u + v) = ∂_j(u + v) - i a_j (u + v)`. -/
private theorem Pair.split_covD (H : Pair X S u₀ v₀ u v B) {M1 : ℝ≥0∞}
    {h4 h2f : Fin 2 → ℝ → Plane → ℝ≥0∞} (hg : GradSplit S (u + v) M1 h4 h2f) (j : Fin 2) {r : ℝ}
    (hr : r ∈ Ioo 0 S) :
    Split (M1 + B * B) fun x => covD (heatConn X.a) (ex j) (u + v) (r, x) := by
  have h14 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have ham : AEStronglyMeasurable (fun x => (hc X j (r, x) : ℂ)) volume :=
    (continuous_slice (continuousOn_hc X j) hr).aestronglyMeasurable
  have ha4 : eLpNorm (fun x => (hc X j (r, x) : ℂ)) 4 volume ≤ B :=
    (eLpNorm_hc_le j hr.1).trans (H.hA j)
  have hum : AEStronglyMeasurable (fun x => u (r, x)) volume :=
    (continuous_slice H.hu.smooth.continuousOn hr).aestronglyMeasurable
  have hvm : AEStronglyMeasurable (fun x => v (r, x)) volume :=
    (continuous_slice H.hv.smooth.continuousOn hr).aestronglyMeasurable
  have hui : ∀ x, ‖u (r, x)‖ₑ ≤ B := fun x =>
    (eNorm_le_eLpNorm_top (continuous_slice H.hu.smooth.continuousOn hr) x).trans
      (H.hu.bound r hr)
  have mu : AEStronglyMeasurable (fun x => (hc X j (r, x) : ℂ) * u (r, x)) volume := ham.mul hum
  have mv : AEStronglyMeasurable (fun x => (hc X j (r, x) : ℂ) * v (r, x)) volume := ham.mul hvm
  refine ⟨fun x => h4 j r x + ‖(hc X j (r, x) : ℂ) * u (r, x)‖ₑ,
    fun x => h2f j r x + ‖(hc X j (r, x) : ℂ) * v (r, x)‖ₑ,
    ((hg.meas4 j).comp measurable_prodMk_left).aemeasurable.add mu.eNorm,
    ((hg.meas2 j).comp measurable_prodMk_left).aemeasurable.add mv.eNorm,
    Eventually.of_forall fun x => ?_, ?_, ?_⟩
  · have e : covD (heatConn X.a) (ex j) (u + v) (r, x) = fderiv ℝ (u + v) (r, x) (ex j) -
        Complex.I * ((hc X j (r, x) : ℂ) * u (r, x) + (hc X j (r, x) : ℂ) * v (r, x)) := by
      rw [covD_apply, show heatConn X.a (r, x) (ex j) = hc X j (r, x) from
        congrFun (heatConn_ex X j) (r, x), Pi.add_apply]
      ring
    have hI : ‖Complex.I‖ₑ = 1 := by
      rw [← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one]
    change ‖covD (heatConn X.a) (ex j) (u + v) (r, x)‖ₑ ≤ _
    rw [e]
    refine eNorm_sub_le.trans ?_
    rw [eNorm_mul, hI, one_mul]
    refine (add_le_add (hg.le j r hr x) (eNorm_add_le _ _)).trans_eq ?_
    ring
  · refine (eLpNorm_add_le h14).trans (add_le_add (hg.norm4 j r hr) ?_)
    rw [eLpNorm_eNorm _ mu, eLpNorm_congr_ae (g := fun x => u (r, x) * (hc X j (r, x) : ℂ))
      (Eventually.of_forall fun x => mul_comm _ _)]
    exact (eLpNorm_mul_bdd hum ham (Eventually.of_forall hui)).trans (mul_le_mul_right ha4 _)
  · refine (eLpNorm_add_le one_le_two).trans (add_le_add (hg.norm2 j r hr) ?_)
    rw [eLpNorm_eNorm _ mv]
    exact (eLpNorm_mul_four ham hvm).trans (mul_le_mul' ha4 (H.hv.bound r hr))

/-- `u + v → φ̄` in `L⁴` on compact sets as `s → 0`. -/
private theorem Pair.tendsto_four (H : Pair X S u₀ v₀ u v B) (hS : 0 < S) {K : Set Plane}
    (hK : IsCompact K) :
    Tendsto (fun s : ℝ => eLpNorm (fun x => (u + v) (s, x) - X.φ x) 4 (volume.restrict K))
      (𝓝[>] 0) (𝓝 0) := by
  have h14 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  have hfin : volume K ^ (1 / 4 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK.measure_lt_top.ne
  have t1 := tendsto_const_mul_rpow (α := 1 / 4)
    (ENNReal.mul_ne_top H.hB hfin) (by norm_num)
  have t2 := tendsto_const_mul_rpow (α := 1 / 4) H.hB (by norm_num)
  have t3 := tendsto_eLpNorm_heat_sub_bounded H.hu.data_meas H.hB H.h2 K hK
  have t4 := tendsto_eLpNorm_heat_sub_four H.memLp_v₀
  have t := ((t1.add t2).add t3).add t4
  rw [add_zero, add_zero, add_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT hS] with s hs
  have e : (fun x => (u + v) (s, x) - X.φ x) =ᵐ[volume]
      (fun x => u (s, x) - heat s u₀ x) + (fun x => v (s, x) - heat s v₀ x) +
        (fun x => heat s u₀ x - u₀ x) + (fun x => heat s v₀ x - v₀ x) := by
    filter_upwards [H.hsum] with x hx
    simp only [Pi.add_apply, ← hx]
    ring
  have m1 : AEStronglyMeasurable (fun x => u (s, x) - heat s u₀ x) volume :=
    (continuous_slice H.hu.smooth.continuousOn hs).aestronglyMeasurable.sub
      (continuous_heat (heatAdm_of_memLp le_top H.memLp_u₀) hs.1).aestronglyMeasurable
  rw [eLpNorm_congr_ae (ae_restrict_of_ae e)]
  refine (eLpNorm_add_le h14).trans (add_le_add ((eLpNorm_add_le h14).trans
    (add_le_add ((eLpNorm_add_le h14).trans (add_le_add ?_ ?_)) le_rfl)) ?_)
  · refine (eLpNorm_restrict_four_le_top K m1).trans ?_
    refine (mul_le_mul_left (H.hu.near s hs) _).trans_eq ?_
    ring
  · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (H.hv.near s hs)
  · exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-- `φ̄` is measurable. -/
private theorem Pair.aestronglyMeasurable_φ (H : Pair X S u₀ v₀ u v B) :
    AEStronglyMeasurable X.φ volume :=
  (H.hu.data_meas.aestronglyMeasurable.add H.hv.data_meas.aestronglyMeasurable).congr H.hsum

/-- The trace of `u + v` in `L²` on compact sets is `φ̄`. -/
private theorem Pair.hasTrace_φ (H : Pair X S u₀ v₀ u v B) (hS : 0 < S) :
    HasTrace 2 (u + v) X.φ := by
  intro K hK
  have hfin : volume K ^ (1 / 4 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK.measure_lt_top.ne
  have t := ENNReal.Tendsto.mul_const (b := volume K ^ (1 / 4 : ℝ)) (H.tendsto_four hS hK)
    (Or.inr hfin)
  rw [zero_mul] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT hS] with s hs
  exact eLpNorm_restrict_two_le_four K
    ((continuous_slice H.smooth.continuousOn hs).aestronglyMeasurable.sub
      H.aestronglyMeasurable_φ)

/-- The trace of `D_j(u + v)` is `D_j φ̄`, by the second pass. -/
private theorem Pair.hasTrace_Dφ (H : Pair X S u₀ v₀ u v B) (hS : 0 < S) {M : ℝ≥0∞}
    (hM : M ≠ ⊤) {m4 m2 : ℝ → Plane → ℝ≥0∞}
    (hm : SourceSplit S (picardSource (heatConn X.a) (u + v)) M (1 / 4) m4 m2) (j : Fin 2) :
    HasTrace 2 (covD (heatConn X.a) (ex j) (u + v)) (X.Dφ j) := by
  have hD : ∀ s ∈ Ioo 0 S, Split (16 * M * ENNReal.ofReal (s ^ (1 / 4 : ℝ))) fun x =>
      fderiv ℝ (u + v) (s, x) (ex j) - (heat s (g2 X v₀ j) x + heat s (g4 X u₀ j) x) := by
    intro s hs
    obtain ⟨hDr, n4b, n2b⟩ := H.split_of_sourceSplit hM (by norm_num) hm hs
    rw [show (1 / 2 - 1 / 4 : ℝ) = 1 / 4 by norm_num] at n4b n2b
    exact ⟨dW m4 s, dW m2 s,
      ((measurable_dW hm.meas4).comp measurable_prodMk_left).aemeasurable,
      ((measurable_dW hm.meas2).comp measurable_prodMk_left).aemeasurable,
      Eventually.of_forall (hDr j), n4b, n2b⟩
  refine hasTrace_covD hS j H.smooth (H.data.2.2.1 j) (H.data.2.1 j) ?_
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hM) hD H.aestronglyMeasurable_φ
    (fun K hK => ?_) fun K hK => H.tendsto_four hS hK
  · filter_upwards [H.hsum] with x hx
    simp only [g2, g4, ← hx]
    ring
  · have hfin : volume K ^ (1 / 4 : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK.measure_lt_top.ne
    have h : eLpNorm X.φ 4 (volume.restrict K) ≤
        eLpNorm u₀ ⊤ volume * volume K ^ (1 / 4 : ℝ) + eLpNorm v₀ 4 volume := by
      rw [eLpNorm_congr_ae (ae_restrict_of_ae H.hsum.symm)]
      refine (eLpNorm_add_le (by norm_num)).trans (add_le_add
        (eLpNorm_restrict_four_le_top K H.hu.data_meas.aestronglyMeasurable) ?_)
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top H.memLp_u₀.eLpNorm_ne_top hfin, H.memLp_v₀.eLpNorm_ne_top⟩) h

/-- The covariant heat operator is additive, so `u + v` solves the equation. -/
private theorem Pair.parOp_add (H : Pair X S u₀ v₀ u v B) : ∀ z ∈ slab S,
    parOp (heatConn X.a) (u + v) z = 0 := by
  intro z hz
  have hopen := isOpen_slab' S
  have hadd : ∀ d : HPlane, ∀ y ∈ slab S, covD (heatConn X.a) d (u + v) y =
      covD (heatConn X.a) d u y + covD (heatConn X.a) d v y := by
    intro d y hy
    simp only [covD_apply, fderiv_add (differentiableAt_of_slab H.hu.smooth hy)
      (differentiableAt_of_slab H.hv.smooth hy), add_apply, Pi.add_apply]
    ring
  have hadd2 : ∀ d : HPlane, covD (heatConn X.a) d (covD (heatConn X.a) d (u + v)) z =
      covD (heatConn X.a) d (covD (heatConn X.a) d u) z +
        covD (heatConn X.a) d (covD (heatConn X.a) d v) z := by
    intro d
    have e : covD (heatConn X.a) d (u + v) =ᶠ[𝓝 z]
        covD (heatConn X.a) d u + covD (heatConn X.a) d v := by
      filter_upwards [hopen.mem_nhds hz] with y hy using hadd d y hy
    have du := differentiableAt_of_slab
      (contDiffOn_covD hopen (heatConn_smooth X S) H.hu.smooth d) hz
    have dv := differentiableAt_of_slab
      (contDiffOn_covD hopen (heatConn_smooth X S) H.hv.smooth d) hz
    rw [covD_apply (heatConn X.a) d (covD (heatConn X.a) d (u + v)), e.fderiv_eq,
      fderiv_add du dv, e.eq_of_nhds, covD_apply (heatConn X.a) d (covD (heatConn X.a) d u),
      covD_apply (heatConn X.a) d (covD (heatConn X.a) d v)]
    simp only [add_apply, Pi.add_apply]
    ring
  have h1 := H.hu.eq z hz
  have h2' := H.hv.eq z hz
  simp only [parOp, covLap, Fin.sum_univ_two] at h1 h2' ⊢
  rw [hadd es z hz, hadd2, hadd2]
  linear_combination h1 + h2'

/-- The sum `u + v` of the two linear solutions, with data `u₀ ∈ L^∞` and `v₀ ∈ L⁴` adding up to
`φ̄`, is a caloric flow for the data in Coulomb gauge. -/
theorem isCaloricFlow_of {X : FEConfig} (hX : X.IsCoulomb) {S : ℝ} (hS : 0 < S)
    {u₀ v₀ : Plane → ℂ} {u v : HPlane → ℂ} {B : ℝ≥0∞} (hB : B ≠ ⊤) (hB1 : 1 ≤ B)
    (hA : ∀ k, eLpNorm (X.a k) 4 volume ≤ B)
    (hu : LinSol X.a S ⊤ u₀ B u) (hv : LinSol X.a S 4 v₀ B v)
    (hsum : (fun x => u₀ x + v₀ x) =ᵐ[volume] X.φ) (h2 : ∀ x, ‖u₀ x‖ₑ ≤ B) :
    IsCaloricFlow S X (heatConn X.a) (u + v) := by
  have H : Pair X S u₀ v₀ u v B := ⟨hB, hB1, hA, hu, hv, hsum, h2⟩
  have hM0t : 8 * (cT S * cT S * B * B * B) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top cT_ne_top cT_ne_top) hB) hB) hB)
  -- Step 1: first pass, an `L⁴ + L²` splitting of the source of size `r^{-1/2}`
  obtain ⟨n4, n2, hn⟩ := H.first_pass
  -- Step 2: hence `∂(u + v)` splits into `L⁴ + L²` uniformly in time
  have hg := H.gradSplit hM0t hn
  set M1 : ℝ≥0∞ := B * B + (eLpNorm (g2 X v₀ 0) 2 volume + eLpNorm (g2 X v₀ 1) 2 volume) +
    16 * (8 * (cT S * cT S * B * B * B)) with hM1
  have hM1t : M1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top hB hB, ENNReal.add_ne_top.2
      ⟨(H.data.2.2.1 0).eLpNorm_ne_top, (H.data.2.2.1 1).eLpNorm_ne_top⟩⟩,
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top hM0t⟩
  -- Step 3: second pass, the source has size `r^{-1/4}`
  obtain ⟨m4, m2, hm⟩ := H.second_pass hg
  have hM2t : 8 * (cT S * B * B * B + cT S * B * M1) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top cT_ne_top hB) hB) hB,
        ENNReal.mul_ne_top (ENNReal.mul_ne_top cT_ne_top hB) hM1t⟩)
  -- Step 4: the traces of `φ` and of its covariant derivative
  have htrψ := H.hasTrace_Dφ hS hM2t hm
  -- Step 5: the equation and the uniform `L²` bound on the covariant derivative
  have heq := H.parOp_add
  exact
    { ym := isYM_heatConn hX S
      caloric := isCaloric_heatConn X S
      smooth := H.smooth
      eq := heq
      mag := hasMagneticData_heatConn X hS
      trace_a := fun k => hasTrace_heatConn X k
      trace_φ := H.hasTrace_φ hS
      trace_Dφ := htrψ
      bound_Dφ := exists_bound_covD hS hX H.smooth heq
        (ENNReal.add_ne_top.2 ⟨hM1t, ENNReal.mul_ne_top hB hB⟩)
        (fun j _ hr => H.split_covD hg j hr) htrψ }

end Magnetic.Existence
