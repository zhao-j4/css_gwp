module

public import css_gwp.Tension.Defs
public import css_gwp.Caloric.MetricDefs
import css_gwp.Magnetic.GaugeCovariance
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Passage between a flow on heat-time × space and the slices of a solution

A flow `(B, ψ)` on heat-time × space whose slices are gauge transforms of the planar fields
`(a(s), u(s))` has the same norms, envelopes and curvature. In the same gauge it also has the same
weak distance and the same sources of the heat equation for the Ampère tension field.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-! ### Gauge invariance on the plane -/

/-- The covariant derivative commutes with gauge transformations of the plane. -/
theorem covD_gaugeΦ_gaugeA {a : Plane → Plane →L[ℝ] ℝ} {θ : Plane → ℝ} {w : Plane → ℂ}
    {x : Plane} (hw : DifferentiableAt ℝ w x) (hθ : DifferentiableAt ℝ θ x) (v : Plane) :
    covD (gaugeA θ a) v (gaugeΦ θ w) x = gaugeΦ θ (covD a v w) x := by
  rw [gaugeΦ, covD_gauge (A := a) hw hθ v, ← mul_assoc, ← Complex.exp_add]
  simp

/-- `𝐃_J` commutes with gauge transformations of the plane. -/
theorem iterCovD_gaugeΦ {a : Plane → Plane →L[ℝ] ℝ} {θ : Plane → ℝ} {u : Plane → ℂ}
    (ha : ContDiff ℝ ∞ a) (hθ : ContDiff ℝ ∞ θ) (hu : ContDiff ℝ ∞ u) (J : List (Fin 2)) :
    iterCovD (gaugeA θ a) e J (gaugeΦ θ u) = gaugeΦ θ (iterCovD a e J u) := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    funext x
    have hd : ContDiff ℝ ∞ (iterCovD a e J u) :=
      contDiffOn_univ.1 (contDiffOn_iterCovD isOpen_univ ha.contDiffOn hu.contDiffOn e J)
    change covD (gaugeA θ a) (e j) (iterCovD (gaugeA θ a) e J (gaugeΦ θ u)) x = _
    rw [ih]
    exact covD_gaugeΦ_gaugeA (hd.differentiable (by simp) x) (hθ.differentiable (by simp) x) _

private theorem norm_gaugeΦ (θ : Plane → ℝ) (u : Plane → ℂ) (x : Plane) :
    ‖gaugeΦ θ u x‖ = ‖u x‖ := by
  rw [gaugeΦ, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

/-! ### Slices of a flow -/

/-- The flow `(B, ψ)` is smooth past `S`, and at every heat-time `s ∈ (0, S]` its slice is a gauge
transform of the planar fields `(a s, u s)`. -/
structure IsSliceGauge (S : ℝ) (B : HConn) (ψ : HPlane → ℂ) (a : ℝ → Plane → Plane →L[ℝ] ℝ)
    (u : ℝ → Plane → ℂ) : Prop where
  flow : ∃ T, S < T ∧ ContDiffOn ℝ ∞ B (slab T) ∧ ContDiffOn ℝ ∞ ψ (slab T)
  smooth_a : ∀ s ∈ Ioc 0 S, ContDiff ℝ ∞ (a s)
  smooth_u : ∀ s ∈ Ioc 0 S, ContDiff ℝ ∞ (u s)
  gauge : ∀ s ∈ Ioc 0 S, ∃ θ : Plane → ℝ, ContDiff ℝ ∞ θ ∧ sliceA B s = gaugeA θ (a s) ∧
    (fun x => ψ (s, x)) = gaugeΦ θ (u s)

/-- A caloric extension is smooth past `S`. -/
theorem IsSmoothExt.exists_contDiffOn {lam S : ℝ} {X : FEConfig} {A : HConn} {φ : HPlane → ℂ}
    (h : IsSmoothExt lam S X A φ) :
    ∃ T, S < T ∧ ContDiffOn ℝ ∞ A (slab T) ∧ ContDiffOn ℝ ∞ φ (slab T) := by
  obtain ⟨T, hT, hf⟩ := h.flow
  exact ⟨T, hT, hf.ym.smooth, hf.smooth⟩

namespace IsSliceGauge

variable {S : ℝ} {B : HConn} {ψ : HPlane → ℂ} {a : ℝ → Plane → Plane →L[ℝ] ℝ}
  {u : ℝ → Plane → ℂ} {s : ℝ}

/-- The jets of the flow and of the planar fields have the same modulus. -/
theorem norm_iterCovD (h : IsSliceGauge S B ψ a u) (hs : s ∈ Ioc 0 S) (J : List (Fin 2))
    (x : Plane) : ‖iterCovD B ex J ψ (s, x)‖ = ‖iterCovD (a s) e J (u s) x‖ := by
  obtain ⟨T, hT, hB, hψ⟩ := h.flow
  obtain ⟨θ, hθ, h1, h2⟩ := h.gauge s hs
  rw [iterCovD_slice hB hψ ⟨hs.1, hs.2.trans_lt hT⟩, h1, h2,
    iterCovD_gaugeΦ (h.smooth_a s hs) hθ (h.smooth_u s hs), norm_gaugeΦ]

/-- The jets of the flow and of the planar fields have the same norms. -/
theorem eLpNorm_iterCovD (h : IsSliceGauge S B ψ a u) (hs : s ∈ Ioc 0 S) (J : List (Fin 2))
    (p : ℝ≥0∞) : eLpNorm (fun x : Plane => iterCovD B ex J ψ (s, x)) p volume =
      eLpNorm (iterCovD (a s) e J (u s)) p volume := by
  obtain ⟨T, hT, hB, hψ⟩ := h.flow
  have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_lt hT⟩
  have c1 : Continuous fun x : Plane => iterCovD B ex J ψ (s, x) :=
    (contDiffOn_iterCovD (isOpen_Ioo.prod isOpen_univ) hB hψ ex J).continuousOn.comp_continuous
      (Continuous.prodMk_right s) fun x => ⟨hsT, mem_univ x⟩
  have c2 : Continuous (iterCovD (a s) e J (u s)) :=
    (contDiffOn_univ.1 (contDiffOn_iterCovD isOpen_univ (h.smooth_a s hs).contDiffOn
      (h.smooth_u s hs).contDiffOn e J)).continuous
  exact eLpNorm_congr_norm_ae c1.aestronglyMeasurable c2.aestronglyMeasurable
    (Eventually.of_forall (h.norm_iterCovD hs J))

/-- `‖ψ(s)‖_p = ‖u(s)‖_p`. -/
theorem eLpNorm_eq (h : IsSliceGauge S B ψ a u) (hs : s ∈ Ioc 0 S) (p : ℝ≥0∞) :
    eLpNorm (fun x : Plane => ψ (s, x)) p volume = eLpNorm (u s) p volume :=
  h.eLpNorm_iterCovD hs [] p

/-- The weighted norms of the flow are those of the planar fields. -/
theorem parNorm_eq (h : IsSliceGauge S B ψ a u) (hs : s ∈ Ioc 0 S) (α : ℝ) (n : ℕ)
    (p : ℝ≥0∞) : parNorm B α n p ψ s = pathNorm a α n p u s := by
  unfold parNorm pathNorm planeNorm
  exact congrArg _ (Finset.sum_congr rfl fun J _ => h.eLpNorm_iterCovD hs _ p)

/-- The energy profiles agree. -/
theorem rootProfile_eq (h : IsSliceGauge S B ψ a u) (hs : s ∈ Ioc 0 S) (X : FEConfig) :
    rootProfile X B ψ s = pathProfile X a u s := by
  unfold rootProfile energyProfile pathProfile
  rw [h.parNorm_eq hs]

/-- A frequency envelope of the flow is one of the planar fields. -/
theorem isPathEnvelope (h : IsSliceGauge S B ψ a u) {K : ℝ≥0} {lam : ℝ} {X : FEConfig}
    {c : ℝ → ℝ≥0∞} (hc : IsFreqEnvelope K lam S X B ψ c) : IsPathEnvelope K lam S X a u c :=
  { finite := hc.finite
    slow := hc.slow
    under := fun s hs => h.rootProfile_eq hs X ▸ hc.under s hs
    low_ge := hc.low_ge
    low_le := hc.low_le
    energy := hc.energy }

/-- A frequency envelope of the planar fields is one of the flow. -/
theorem isFreqEnvelope (h : IsSliceGauge S B ψ a u) {K : ℝ≥0} {lam : ℝ} {X : FEConfig}
    {c : ℝ → ℝ≥0∞} (hc : IsPathEnvelope K lam S X a u c) : IsFreqEnvelope K lam S X B ψ c :=
  { finite := hc.finite
    slow := hc.slow
    under := fun s hs => (h.rootProfile_eq hs X).symm ▸ hc.under s hs
    low_ge := hc.low_ge
    low_le := hc.low_le
    energy := hc.energy }

/-- The magnetic field is gauge invariant. -/
theorem curv_eq (h : IsSliceGauge S B ψ a u) (hs : s ∈ Ioc 0 S) (i j : Fin 2) (x : Plane) :
    curv B (ex i) (ex j) (s, x) = curv (a s) (e i) (e j) x := by
  obtain ⟨T, hT, hB, -⟩ := h.flow
  obtain ⟨θ, hθ, h1, -⟩ := h.gauge s hs
  have hd : DifferentiableAt ℝ B (s, x) :=
    (hB.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show (s, x) ∈ slab T from ⟨⟨hs.1, hs.2.trans_lt hT⟩, mem_univ x⟩))).differentiableAt
      (by simp)
  have key : ∀ k l : Fin 2, fderiv ℝ (fun y => B y (ex k)) (s, x) (ex l) =
      fderiv ℝ (fun y => sliceA B s y (e k)) x (e l) := by
    intro k l
    have he : (fun y => sliceA B s y (e k)) = fun y => B (s, y) (ex k) := by
      funext y
      exact sliceA_apply B s y (e k)
    rw [he]
    exact (fderiv_slice (f := fun y => B y (ex k))
      (hd.clm_apply (differentiableAt_const _)) (e l)).symm
  rw [curv_gaugeA (A := a s) (χ := θ) ((h.smooth_a s hs).differentiable (by simp) x)
    (hθ.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)), ← h1, curv_apply, curv_apply, key, key]

/-- The Gauss tension field of the flow. -/
theorem gaussField_eq (h : IsSliceGauge S B ψ a u) (hs : s ∈ Ioc 0 S) :
    (fun x : Plane => gaussField B ψ (s, x)) =
      gaussTension (u s) fun x => curv (a s) (e 0) (e 1) x := by
  obtain ⟨θ, -, -, h2⟩ := h.gauge s hs
  funext x
  have h3 : ‖ψ (s, x)‖ = ‖u s x‖ := by
    rw [congrFun h2 x, norm_gaugeΦ]
  simp only [gaussField, gaussTension, magField, h.curv_eq hs, h3]

/-- Gauge invariance of `conj(𝐃_J ψ) 𝐃_K ψ`. -/
theorem conj_mul_eq (h : IsSliceGauge S B ψ a u) (hs : s ∈ Ioc 0 S) (J K : List (Fin 2))
    (x : Plane) : conj (iterCovD B ex J ψ (s, x)) * iterCovD B ex K ψ (s, x) =
      conj (iterCovD (a s) e J (u s) x) * iterCovD (a s) e K (u s) x := by
  obtain ⟨T, hT, hB, hψ⟩ := h.flow
  obtain ⟨θ, hθ, h1, h2⟩ := h.gauge s hs
  have key : ∀ J : List (Fin 2), iterCovD B ex J ψ (s, x) =
      Complex.exp (Complex.I * (θ x : ℂ)) * iterCovD (a s) e J (u s) x := by
    intro J
    rw [iterCovD_slice hB hψ ⟨hs.1, hs.2.trans_lt hT⟩, h1, h2,
      iterCovD_gaugeΦ (h.smooth_a s hs) hθ (h.smooth_u s hs), gaugeΦ]
  have hph : conj (Complex.exp (Complex.I * (θ x : ℂ))) *
      Complex.exp (Complex.I * (θ x : ℂ)) = 1 := by
    rw [Complex.conj_mul', mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    simp
  rw [key, key, map_mul]
  linear_combination (conj (iterCovD (a s) e J (u s) x) * iterCovD (a s) e K (u s) x) * hph

/-- The current is gauge invariant. -/
theorem current_eq (h : IsSliceGauge S B ψ a u) (hs : s ∈ Ioc 0 S) (k : Fin 2) (x : Plane) :
    current B ψ (ex k) (s, x) = current (a s) (u s) (e k) x :=
  congrArg Complex.im (h.conj_mul_eq hs [] [k] x)

/-- The derivatives of the curvature are gauge invariant. -/
theorem fderiv_curv_eq (h : IsSliceGauge S B ψ a u) (hs : s ∈ Ioc 0 S) (k l : Fin 2)
    (x : Plane) : fderiv ℝ (curv B (ex l) (ex k)) (s, x) (ex l) =
      fderiv ℝ (curv (a s) (e l) (e k)) x (e l) := by
  obtain ⟨T, hT, hB, -⟩ := h.flow
  have hd : DifferentiableAt ℝ (curv B (ex l) (ex k)) (s, x) :=
    ((contDiffOn_curv (isOpen_Ioo.prod isOpen_univ) hB (ex l) (ex k)).contDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show (s, x) ∈ slab T from ⟨⟨hs.1, hs.2.trans_lt hT⟩, mem_univ x⟩))).differentiableAt
      (by simp)
  have he : curv (a s) (e l) (e k) = fun y => curv B (ex l) (ex k) (s, y) :=
    funext fun y => (h.curv_eq hs l k y).symm
  rw [he]
  exact (fderiv_slice (f := curv B (ex l) (ex k)) hd (e l)).symm

/-- The sources of the heat equation for the Ampère tension field are gauge invariant. -/
theorem source_eq {B' : HConn} {ψ' : HPlane → ℂ} (h : IsSliceGauge S B ψ a u)
    (h' : IsSliceGauge S B' ψ' a u) (j : Fin 2) (hs : s ∈ Ioc 0 S) (x : Plane) :
    highSource B ψ j (s, x) = highSource B' ψ' j (s, x) ∧
      lowSource B ψ j (s, x) = lowSource B' ψ' j (s, x) := by
  have c1 : ∀ J K : List (Fin 2),
      conj (iterCovD B ex J ψ (s, x)) * iterCovD B ex K ψ (s, x) =
        conj (iterCovD B' ex J ψ' (s, x)) * iterCovD B' ex K ψ' (s, x) := fun J K => by
    rw [h.conj_mul_eq hs, h'.conj_mul_eq hs]
  have c2 : ∀ k l : Fin 2, conj (covD B (ex l) ψ (s, x)) *
      covD B (ex l) (covD B (ex k) ψ) (s, x) =
        conj (covD B' (ex l) ψ' (s, x)) * covD B' (ex l) (covD B' (ex k) ψ') (s, x) :=
    fun k l => c1 [l] [l, k]
  have c3 : ∀ l : Fin 2, conj (ψ (s, x)) * covD B (ex l) ψ (s, x) =
      conj (ψ' (s, x)) * covD B' (ex l) ψ' (s, x) := fun l => c1 [] [l]
  have c4 : ∀ k l : Fin 2, curv B (ex k) (ex l) (s, x) = curv B' (ex k) (ex l) (s, x) :=
    fun k l => by rw [h.curv_eq hs, h'.curv_eq hs]
  constructor
  · simp only [highSource, c2]
  · simp only [lowSource, c3, c4]

end IsSliceGauge

/-- The weighted norms of a field in the same gauge as the connection, at one heat-time. -/
theorem parNorm_of_gauge {T s : ℝ} {B : HConn} {F : HPlane → ℂ} (hB : ContDiffOn ℝ ∞ B (slab T))
    (hF : ContDiffOn ℝ ∞ F (slab T)) (hs : s ∈ Ioo 0 T) {a : Plane → Plane →L[ℝ] ℝ}
    {θ : Plane → ℝ} {v : Plane → ℂ} (ha : ContDiff ℝ ∞ a) (hθ : ContDiff ℝ ∞ θ)
    (hv : ContDiff ℝ ∞ v) (h1 : sliceA B s = gaugeA θ a)
    (h2 : (fun x => F (s, x)) = gaugeΦ θ v) (α : ℝ) (n : ℕ) (p : ℝ≥0∞) :
    parNorm B α n p F s = ENNReal.ofReal (s ^ (α + n / 2)) * planeNorm a n p v := by
  unfold parNorm planeNorm
  refine congrArg _ (Finset.sum_congr rfl fun J _ => ?_)
  have c1 : Continuous fun x : Plane => iterCovD B ex (List.ofFn J) F (s, x) :=
    (contDiffOn_iterCovD (isOpen_Ioo.prod isOpen_univ) hB hF ex _).continuousOn.comp_continuous
      (Continuous.prodMk_right s) fun x => ⟨hs, mem_univ x⟩
  have c2 : Continuous (iterCovD a e (List.ofFn J) v) :=
    (contDiffOn_univ.1 (contDiffOn_iterCovD isOpen_univ ha.contDiffOn hv.contDiffOn e _)).continuous
  refine eLpNorm_congr_norm_ae c1.aestronglyMeasurable c2.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [iterCovD_slice hB hF hs, h1, h2, iterCovD_gaugeΦ ha hθ hv, norm_gaugeΦ]

/-- For a smooth real function `f` on `(0, T) × ℝ²` the weighted norms without connection are the
norms of the derivatives of the slice. -/
theorem parNorm_zero_ofReal {T s : ℝ} {f : HPlane → ℝ} (hf : ContDiffOn ℝ ∞ f (slab T))
    (hs : s ∈ Ioo 0 T) (α : ℝ) (n : ℕ) (p : ℝ≥0∞) :
    parNorm 0 α n p (fun z => (f z : ℂ)) s =
      ENNReal.ofReal (s ^ (α + n / 2)) * gradNorm n p (fun x => f (s, x)) := by
  unfold parNorm gradNorm
  refine congrArg _ (Finset.sum_congr rfl fun J _ => ?_)
  have hg : ContDiff ℝ ∞ fun x : Plane => f (s, x) := contDiff_slice hf hs
  have hc : ContDiffOn ℝ ∞ (fun z => (f z : ℂ)) (slab T) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hf
  have he : (fun x : Plane => iterCovD 0 ex (List.ofFn J) (fun z => (f z : ℂ)) (s, x)) =
      fun x => ((iterD e (List.ofFn J) (fun y => f (s, y)) x : ℝ) : ℂ) := by
    funext x
    rw [iterCovD_slice (A := 0) contDiffOn_const hc hs, sliceA_zero, iterCovD_zero]
    exact iterD_ofReal isOpen_univ hg.contDiffOn e _ (mem_univ x)
  have cg : Continuous (iterD e (List.ofFn J) fun y => f (s, y)) :=
    (contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ hg.contDiffOn e _)).continuous
  rw [he]
  exact eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp cg).aestronglyMeasurable
    cg.aestronglyMeasurable (Eventually.of_forall fun x => Complex.norm_real _)

/-! ### The same gauge -/

/-- The flow `(B, ψ)` is smooth past `S`, and its slices at `s ∈ (0, S]` are the planar fields. -/
structure IsSliceEq (S : ℝ) (B : HConn) (ψ : HPlane → ℂ) (a : ℝ → Plane → Plane →L[ℝ] ℝ)
    (u : ℝ → Plane → ℂ) : Prop extends IsSliceGauge S B ψ a u where
  eq_a : ∀ s ∈ Ioc 0 S, sliceA B s = a s
  eq_u : ∀ s ∈ Ioc 0 S, (fun x => ψ (s, x)) = u s

namespace IsSliceEq

variable {S : ℝ} {B B' : HConn} {ψ ψ' : HPlane → ℂ} {a a' : ℝ → Plane → Plane →L[ℝ] ℝ}
  {u u' : ℝ → Plane → ℂ} {s : ℝ}

/-- The jets of the flow are those of the planar fields. -/
theorem iterCovD_eq (h : IsSliceEq S B ψ a u) (hs : s ∈ Ioc 0 S) (J : List (Fin 2))
    (x : Plane) : iterCovD B ex J ψ (s, x) = iterCovD (a s) e J (u s) x := by
  obtain ⟨T, hT, hB, hψ⟩ := h.flow
  rw [iterCovD_slice hB hψ ⟨hs.1, hs.2.trans_lt hT⟩, h.eq_a s hs, h.eq_u s hs]

/-- The weighted norms of differences agree. -/
theorem parNormDiff_eq (h : IsSliceEq S B ψ a u) (h' : IsSliceEq S B' ψ' a' u')
    (hs : s ∈ Ioc 0 S) (α : ℝ) (n : ℕ) (p : ℝ≥0∞) :
    parNormDiff B B' α n p ψ ψ' s = pathNormDiff a a' α n p u u' s := by
  unfold parNormDiff pathNormDiff planeNormDiff
  simp only [h.iterCovD_eq hs, h'.iterCovD_eq hs]

/-- The weak distances agree. -/
theorem distE0_eq (h : IsSliceEq S B ψ a u) (h' : IsSliceEq S B' ψ' a' u') (hS : 0 < S)
    (N M : ℕ) (X X' : FEConfig) :
    distE0 N M S X X' B B' ψ ψ' = distPathE0 N M S X X' a a' u u' := by
  have hS' : S ∈ Ioc 0 S := right_mem_Ioc.2 hS
  unfold distE0 distPathE0
  have h1 : ∀ m : ℕ, scaleNorm (Ioo 0 S) 2 (parNormDiff B B' 0 (m + 1) 2 ψ ψ') =
      scaleNorm (Ioo 0 S) 2 (pathNormDiff a a' 0 (m + 1) 2 u u') := by
    intro m
    refine eLpNorm_congr_ae ?_
    have hae : ∀ᵐ s ∂heatMeasure (Ioo 0 S), s ∈ Ioo 0 S :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hae] with s hs
    exact h.parNormDiff_eq h' (Ioo_subset_Ioc_self hs) _ _ _
  have h2 : ∀ m : ℕ, jetDiff B B' (m + 1) 2 ψ ψ' S =
      planeNormDiff (a S) (a' S) (m + 1) 2 (u S) (u' S) := by
    intro m
    unfold jetDiff planeNormDiff
    simp only [h.iterCovD_eq hS', h'.iterCovD_eq hS']
  have h3 : distAS M S B B' =
      ∑ k, eLpNorm (fun x => a S x (e k) - a' S x (e k)) 4 volume +
        ∑ m ∈ Finset.range (M + 1), ∑ k, gradNorm (m + 1) 2
          fun x => a S x (e k) - a' S x (e k) := by
    have hk : ∀ (k : Fin 2) (x : Plane), B (S, x) (ex k) - B' (S, x) (ex k) =
        a S x (e k) - a' S x (e k) := by
      intro k x
      rw [← h.eq_a S hS', ← h'.eq_a S hS', sliceA_apply, sliceA_apply]
      rfl
    obtain ⟨T, hT, hB, -⟩ := h.flow
    obtain ⟨T', hT', hB', -⟩ := h'.flow
    have hsm : ∀ k : Fin 2, ContDiffOn ℝ ∞ (fun z => B z (ex k) - B' z (ex k))
        (slab (min T T')) := fun k =>
      ((hB.mono (prod_mono (Ioo_subset_Ioo_right (min_le_left _ _)) Subset.rfl)).clm_apply
        contDiffOn_const).sub
      ((hB'.mono (prod_mono (Ioo_subset_Ioo_right (min_le_right _ _)) Subset.rfl)).clm_apply
        contDiffOn_const)
    unfold distAS gradNorm
    simp only [hk]
    refine congrArg _ (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun J _ => ?_)
    have he : (fun x : Plane => iterD ex (List.ofFn J) (fun z => B z (ex k) - B' z (ex k))
        (S, x)) = iterD e (List.ofFn J) fun x => a S x (e k) - a' S x (e k) := by
      funext x
      rw [iterD_slice (hsm k) ⟨hS, lt_min hT hT'⟩]
      simp only [hk]
    rw [he]
  have h4 : (fun x : Plane => ψ (S, x) - ψ' (S, x)) = fun x => u S x - u' S x := by
    funext x
    rw [← h.eq_u S hS', ← h'.eq_u S hS']
  simp only [h1, h2, h3, h4]

end IsSliceEq

end Magnetic
