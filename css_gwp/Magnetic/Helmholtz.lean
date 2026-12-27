module

public import css_gwp.Magnetic.Analysis.Liouville
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import css_gwp.Magnetic.Covariant.Iterated

/-!
# The Helmholtz decomposition on `ℝ²`

Uniqueness of the decomposition `A = ℙ^df A + ℙ^cf A` in `L^p`, `1 ≤ p < ∞`, and its existence in
`L²`. The transport identities along the Yang–Mills heat flow are in
`css_gwp.Magnetic.HelmholtzTransport`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff InnerProductSpace

namespace Magnetic

/-! ### Test functions -/

/-- The directional derivative of a test function. -/
lemma contDiff_dirD {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (v : Plane) :
    ContDiff ℝ ∞ (fun y => fderiv ℝ ψ y v) :=
  (hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Second derivatives of a test function commute. -/
lemma dirD_comm {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (x v w : Plane) :
    fderiv ℝ (fun y => fderiv ℝ ψ y v) x w = fderiv ℝ (fun y => fderiv ℝ ψ y w) x v :=
  fderiv_apply_comm (hψ.contDiffAt.of_le (by norm_cast)) w v

/-- A test function derivative times a locally integrable function is integrable. -/
lemma integrable_dirD_mul {ψ h : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hh : LocallyIntegrable h volume) (v : Plane) :
    Integrable (fun x => fderiv ℝ ψ x v * h x) := by
  have := hh.integrable_smul_left_of_hasCompactSupport (contDiff_dirD hψ v).continuous
    (hc.fderiv_apply ℝ v)
  simpa only [smul_eq_mul] using this

/-! ### A field which is divergence free and curl free vanishes -/

/-- A locally integrable field which is weakly divergence free and curl free has weakly harmonic
components. -/
theorem integral_mul_lap_eq_zero_of_div_curl_free {B : Fin 2 → Plane → ℝ}
    (hl : ∀ k, LocallyIntegrable (B k) volume)
    (hdiv : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, (fderiv ℝ ψ x (e 0) * B 0 x + fderiv ℝ ψ x (e 1) * B 1 x) = 0)
    (hcurl : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, (fderiv ℝ ψ x (e 0) * B 1 x - fderiv ℝ ψ x (e 1) * B 0 x) = 0)
    (j : Fin 2) {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∫ x, B j x * lap e ψ x = 0 := by
  have h0 := contDiff_dirD hψ (e 0)
  have h1 := contDiff_dirD hψ (e 1)
  have c0 : HasCompactSupport (fun y => fderiv ℝ ψ y (e 0)) := hc.fderiv_apply ℝ (e 0)
  have c1 : HasCompactSupport (fun y => fderiv ℝ ψ y (e 1)) := hc.fderiv_apply ℝ (e 1)
  have i00 := fun k => integrable_dirD_mul h0 c0 (hl k) (e 0)
  have i01 := fun k => integrable_dirD_mul h0 c0 (hl k) (e 1)
  have i11 := fun k => integrable_dirD_mul h1 c1 (hl k) (e 1)
  have hsym : ∀ x, fderiv ℝ (fun y => fderiv ℝ ψ y (e 1)) x (e 0)
      = fderiv ℝ (fun y => fderiv ℝ ψ y (e 0)) x (e 1) := fun x => dirD_comm hψ x _ _
  have hlap : ∀ x, B j x * lap e ψ x
      = fderiv ℝ (fun y => fderiv ℝ ψ y (e 0)) x (e 0) * B j x
        + fderiv ℝ (fun y => fderiv ℝ ψ y (e 1)) x (e 1) * B j x := by
    intro x
    simp only [lap, Fin.sum_univ_two]
    ring
  simp only [hlap]
  rw [integral_add (i00 j) (i11 j)]
  fin_cases j
  · have a := hdiv _ h0 c0
    have b := hcurl _ h1 c1
    simp only [hsym] at b
    rw [integral_add (i00 0) (i01 1)] at a
    rw [integral_sub (by simpa only [hsym] using i01 1) (i11 0)] at b
    simp only [Fin.zero_eta, Fin.isValue]
    linarith
  · have a := hdiv _ h1 c1
    have b := hcurl _ h0 c0
    simp only [hsym] at a
    rw [integral_add (by simpa only [hsym] using i01 0) (i11 1)] at a
    rw [integral_sub (i00 1) (i01 0)] at b
    simp only [Fin.mk_one, Fin.isValue]
    linarith

/-- A vector field in `L^p`, `1 ≤ p < ∞`, which is divergence free and curl free vanishes. -/
theorem ae_eq_zero_of_div_curl_free {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {B : Fin 2 → Plane → ℝ} (hB : ∀ j, MemLp (B j) p volume)
    (hdiv : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, (fderiv ℝ ψ x (e 0) * B 0 x + fderiv ℝ ψ x (e 1) * B 1 x) = 0)
    (hcurl : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, (fderiv ℝ ψ x (e 0) * B 1 x - fderiv ℝ ψ x (e 1) * B 0 x) = 0)
    (j : Fin 2) : B j =ᵐ[volume] 0 := by
  have hl : ∀ k, LocallyIntegrable (B k) volume := fun k => (hB k).locallyIntegrable hp1
  exact ae_eq_zero_of_weakly_harmonic hp1 hp (hB j) fun ψ hψ hc =>
    integral_mul_lap_eq_zero_of_div_curl_free hl hdiv hcurl j hψ hc

/-! ### Uniqueness -/

/-- Uniqueness of the Helmholtz decomposition in `L^p`, `1 ≤ p < ∞`. -/
theorem IsHelmholtz.unique {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {A B C B' C' : Fin 2 → Plane → ℝ}
    (h : IsHelmholtz p A B C) (h' : IsHelmholtz p A B' C') (j : Fin 2) :
    B j =ᵐ[volume] B' j ∧ C j =ᵐ[volume] C' j := by
  have heq : ∀ k, (fun x => B k x - B' k x) =ᵐ[volume] fun x => C' k x - C k x := by
    intro k
    filter_upwards [h.add k, h'.add k] with x hx hx'
    linarith
  have hD : ∀ k, MemLp (fun x => B k x - B' k x) p volume := fun k =>
    (h.memLp_df k).sub (h'.memLp_df k)
  have key : (fun x => B j x - B' j x) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_div_curl_free (B := fun k x => B k x - B' k x) hp1 hp hD
      (fun ψ hψ hc => ?_) (fun ψ hψ hc => ?_) j
    · have i : ∀ (B : Fin 2 → Plane → ℝ), (∀ k, MemLp (B k) p volume) →
          Integrable (fun x => fderiv ℝ ψ x (e 0) * B 0 x + fderiv ℝ ψ x (e 1) * B 1 x) :=
        fun B hB => (integrable_dirD_mul hψ hc ((hB 0).locallyIntegrable hp1) _).add
          (integrable_dirD_mul hψ hc ((hB 1).locallyIntegrable hp1) _)
      have e1 : (fun x => fderiv ℝ ψ x (e 0) * (B 0 x - B' 0 x)
            + fderiv ℝ ψ x (e 1) * (B 1 x - B' 1 x))
          = fun x => (fderiv ℝ ψ x (e 0) * B 0 x + fderiv ℝ ψ x (e 1) * B 1 x)
            - (fderiv ℝ ψ x (e 0) * B' 0 x + fderiv ℝ ψ x (e 1) * B' 1 x) := by
        funext x; ring
      rw [e1, integral_sub (i B h.memLp_df) (i B' h'.memLp_df), h.div_free ψ hψ hc,
        h'.div_free ψ hψ hc, sub_zero]
    · have i : ∀ (C : Fin 2 → Plane → ℝ), (∀ k, MemLp (C k) p volume) →
          Integrable (fun x => fderiv ℝ ψ x (e 0) * C 1 x - fderiv ℝ ψ x (e 1) * C 0 x) :=
        fun C hC => (integrable_dirD_mul hψ hc ((hC 1).locallyIntegrable hp1) _).sub
          (integrable_dirD_mul hψ hc ((hC 0).locallyIntegrable hp1) _)
      have e1 : (fun x => fderiv ℝ ψ x (e 0) * (B 1 x - B' 1 x)
            - fderiv ℝ ψ x (e 1) * (B 0 x - B' 0 x))
          =ᵐ[volume] fun x => (fderiv ℝ ψ x (e 0) * C' 1 x - fderiv ℝ ψ x (e 1) * C' 0 x)
            - (fderiv ℝ ψ x (e 0) * C 1 x - fderiv ℝ ψ x (e 1) * C 0 x) := by
        filter_upwards [heq 0, heq 1] with x h0 h1
        rw [h0, h1]; ring
      rw [integral_congr_ae e1, integral_sub (i C' h'.memLp_cf) (i C h.memLp_cf),
        h.curl_free ψ hψ hc, h'.curl_free ψ hψ hc, sub_zero]
  constructor
  · filter_upwards [key] with x hx
    exact sub_eq_zero.1 hx
  · filter_upwards [key, heq j] with x hx hx'
    rw [hx'] at hx
    exact (sub_eq_zero.1 hx).symm

/-! ### Existence in `L²` -/

private abbrev L2Field := PiLp 2 (fun _ : Fin 2 => Lp ℝ 2 (volume : Measure Plane))

lemma inner_toLp_eq_integral {f g : Plane → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, f x * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma inner_field (f g : L2Field) : ⟪f, g⟫_ℝ = ⟪f 0, g 0⟫_ℝ + ⟪f 1, g 1⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]

private lemma inner_coe (g : Lp ℝ 2 (volume : Measure Plane)) {f : Plane → ℝ}
    (hf : MemLp f 2 volume) : ⟪hf.toLp f, g⟫_ℝ = ∫ x, f x * g x := by
  have := inner_toLp_eq_integral hf (Lp.memLp g)
  rwa [Lp.toLp_coeFn] at this

private lemma memLp_dirD {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (v : Plane) : MemLp (fun x => fderiv ℝ ψ x v) 2 volume :=
  (contDiff_dirD hψ v).continuous.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ v)

/-- The gradients of test functions, as elements of `L²(ℝ²; ℝ²)`. -/
private def gradSet : Set L2Field :=
  {g | ∃ (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ),
    ∀ j : Fin 2, g j = (memLp_dirD hψ hc (e j)).toLp _}

/-- The curl of a gradient vanishes weakly: `∫ (∂₀ψ ∂₁χ - ∂₁ψ ∂₀χ) = 0` for test functions. -/
lemma integral_dirD_cross_eq_zero {ψ χ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    ∫ x, (fderiv ℝ ψ x (e 0) * fderiv ℝ χ x (e 1) -
      fderiv ℝ ψ x (e 1) * fderiv ℝ χ x (e 0)) = 0 := by
  have hχl : LocallyIntegrable χ volume := hχ.continuous.locallyIntegrable
  have parts : ∀ v u : Plane, ∫ x, fderiv ℝ ψ x v * fderiv ℝ χ x u
      = -∫ x, fderiv ℝ (fun y => fderiv ℝ ψ y v) x u * χ x := by
    intro v u
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure Plane)) (f := fun x => fderiv ℝ ψ x v) (g := χ) (v := u)
      (integrable_dirD_mul (contDiff_dirD hψ v) (hψc.fderiv_apply ℝ v) hχl u)
      ?_ ?_ (fun x _ => ((contDiff_dirD hψ v).differentiable (by simp)).differentiableAt)
      (fun x _ => (hχ.differentiable (by simp)).differentiableAt)
    · exact h
    · exact (((contDiff_dirD hψ v).continuous).mul
        (contDiff_dirD hχ u).continuous).integrable_of_hasCompactSupport
        (hχc.fderiv_apply ℝ u).mul_left
    · exact ((contDiff_dirD hψ v).continuous.mul hχ.continuous).integrable_of_hasCompactSupport
        hχc.mul_left
  have iχ : ∀ v u : Plane, Integrable (fun x => fderiv ℝ ψ x v * fderiv ℝ χ x u) :=
    fun v u => integrable_dirD_mul hψ hψc (contDiff_dirD hχ u).continuous.locallyIntegrable v
  rw [integral_sub (iχ _ _) (iχ _ _), parts, parts]
  simp only [dirD_comm hψ _ (e 0) (e 1), sub_self]

/-- Existence of the Helmholtz decomposition in `L²`. -/
theorem exists_isHelmholtz_two {A : Fin 2 → Plane → ℝ} (hA : ∀ j, MemLp (A j) 2 volume) :
    ∃ B C, IsHelmholtz 2 A B C := by
  set K : Submodule ℝ L2Field := (Submodule.span ℝ gradSet).topologicalClosure with hK
  have : CompleteSpace K :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  set a : L2Field := WithLp.toLp 2 fun j => (hA j).toLp (A j) with ha
  set c : L2Field := K.starProjection a with hc
  set b : L2Field := a - c with hb
  have hcK : c ∈ K := K.starProjection_apply_mem a
  have hbK : b ∈ Kᗮ := K.sub_starProjection_mem_orthogonal a
  refine ⟨fun j => b j, fun j => c j, ⟨fun j => Lp.memLp _, fun j => Lp.memLp _, fun j => ?_,
    fun ψ hψ hψc => ?_, fun ψ hψ hψc => ?_⟩⟩
  · have h1 : b j + c j = (hA j).toLp (A j) := by
      have : b + c = a := by rw [hb]; abel
      exact congrArg (fun f : L2Field => f j) this
    filter_upwards [(hA j).coeFn_toLp, Lp.coeFn_add (b j) (c j)] with x hx hx'
    rw [← hx, ← h1, hx']
    rfl
  · set g : L2Field := WithLp.toLp 2 fun j => (memLp_dirD hψ hψc (e j)).toLp _ with hg
    have hgK : g ∈ K :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ψ, hψ, hψc, fun j => rfl⟩)
    have h0 := Submodule.inner_right_of_mem_orthogonal hgK hbK
    rw [inner_field] at h0
    change ⟪(memLp_dirD hψ hψc (e 0)).toLp _, b 0⟫_ℝ
      + ⟪(memLp_dirD hψ hψc (e 1)).toLp _, b 1⟫_ℝ = 0 at h0
    rw [inner_coe, inner_coe] at h0
    rw [integral_add, h0]
    · exact integrable_dirD_mul hψ hψc ((Lp.memLp (b 0)).locallyIntegrable one_le_two) _
    · exact integrable_dirD_mul hψ hψc ((Lp.memLp (b 1)).locallyIntegrable one_le_two) _
  · set w : L2Field := WithLp.toLp 2 ![-(memLp_dirD hψ hψc (e 1)).toLp _,
      (memLp_dirD hψ hψc (e 0)).toLp _] with hw
    have hinner : ∀ f : L2Field, ⟪w, f⟫_ℝ
        = ∫ x, (fderiv ℝ ψ x (e 0) * f 1 x - fderiv ℝ ψ x (e 1) * f 0 x) := by
      intro f
      rw [inner_field]
      change ⟪-(memLp_dirD hψ hψc (e 1)).toLp _, f 0⟫_ℝ
        + ⟪(memLp_dirD hψ hψc (e 0)).toLp _, f 1⟫_ℝ = _
      rw [inner_neg_left, inner_coe, inner_coe, integral_sub, neg_add_eq_sub]
      · exact integrable_dirD_mul hψ hψc ((Lp.memLp (f 1)).locallyIntegrable one_le_two) _
      · exact integrable_dirD_mul hψ hψc ((Lp.memLp (f 0)).locallyIntegrable one_le_two) _
    have hspan : K ≤ (Submodule.span ℝ {w})ᗮ := by
      refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
      refine Submodule.span_le.2 fun g hg => ?_
      obtain ⟨χ, hχ, hχc, hgj⟩ := hg
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, hinner]
      have e1 : (fun x => fderiv ℝ ψ x (e 0) * g 1 x - fderiv ℝ ψ x (e 1) * g 0 x)
          =ᵐ[volume] fun x => fderiv ℝ ψ x (e 0) * fderiv ℝ χ x (e 1)
            - fderiv ℝ ψ x (e 1) * fderiv ℝ χ x (e 0) := by
        filter_upwards [(memLp_dirD hχ hχc (e 0)).coeFn_toLp,
          (memLp_dirD hχ hχc (e 1)).coeFn_toLp] with x h0 h1
        rw [hgj 0, hgj 1, h0, h1]
      rw [integral_congr_ae e1]
      exact integral_dirD_cross_eq_zero hψ hψc hχ hχc
    have hcw := hspan hcK
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hinner] at hcw
    exact hcw

end Magnetic
