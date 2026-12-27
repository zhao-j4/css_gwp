module

public import css_gwp.Picard.ExistsIterate.Basic
public import css_gwp.Picard.PathHelmholtz
public import css_gwp.Picard.Background
public import css_gwp.Picard.Background.Bounded
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The magnetic potential of an iterate

Fields of the data and of the previous iterate as paths in `C^∞([0, T]; H^∞)`, the time derivative
`M` of the divergence free part of the new potential and the divergence free part itself.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {T : ℝ} {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ} {a : Pot}
  {φ : HPlane → ℂ}

/-- The background configuration, constant in time, is an affine path. -/
theorem IsAffinePath.background (hI : IsAffineDatum X₀ aI φI) :
    IsAffinePath T X₀ (fun k z => X₀.a k z.2) (fun z => X₀.φ z.2) where
  a k := by
    have h := hinfPath_space (T := T) (hI.a k)
    exact (h.sub h).congr fun z _ => by simp
  φ := by
    have h := hinfPath_space (T := T) hI.φ
    exact (h.sub h).congr fun z _ => by simp

/-- The initial data, constant in time, are an affine path. -/
theorem IsAffinePath.datum (hI : IsAffineDatum X₀ aI φI) :
    IsAffinePath T X₀ (fun k z => aI k z.2) (fun z => φI z.2) :=
  ⟨fun k => hinfPath_space (hI.a k), hinfPath_space hI.φ⟩

/-- The components of an affine path are smooth on the closed slab. -/
theorem IsAffinePath.contDiffOn_a_closed (h : IsAffinePath T X₀ a φ) (hX₀ : IsBackground X₀)
    (k : Fin 2) : ContDiffOn ℝ ∞ (a k) (Icc 0 T ×ˢ univ) := by
  refine ((h.a k).1.add ((hX₀.smooth_a k).comp contDiff_snd).contDiffOn).congr fun z _ => ?_
  simp

/-- The scalar field of an affine path is smooth on the closed slab. -/
theorem IsAffinePath.contDiffOn_φ_closed (h : IsAffinePath T X₀ a φ) (hX₀ : IsBackground X₀) :
    ContDiffOn ℝ ∞ φ (Icc 0 T ×ˢ univ) := by
  refine (h.φ.1.add (hX₀.smooth_φ.comp contDiff_snd).contDiffOn).congr fun z _ => ?_
  simp

/-- The curvature of a potential on `ℝ²` in components. -/
theorem curv_conn_eq (b : Fin 2 → Plane → ℝ) (x : Plane) :
    curv (conn b) (e 0) (e 1) x = fderiv ℝ (b 1) x (e 0) - fderiv ℝ (b 0) x (e 1) := by
  have h : ∀ k : Fin 2, (fun y => conn b y (e k)) = b k := fun k => by
    funext y
    fin_cases k <;> simp [conn, e, Fin.sum_univ_two]
  simp only [curv, h]

/-- The Gauss tension field of the data, constant in time, is a path in `C^∞_t H^∞_x`. -/
theorem hinfPath_gaussI (hT : 0 < T) (hX₀ : IsBackground X₀) (hI : IsAffineDatum X₀ aI φI) :
    HinfPath T fun z : HPlane => gaussI aI φI z.2 := by
  obtain ⟨-, -, hρ, hc, -⟩ := (IsAffinePath.datum (T := T) hI).fields hT hX₀
  refine (hρ.sub hc).congr fun z _ => ?_
  simp only [gaussI, gaussTension, curv_conn_eq aI]
  rfl

/-- The derivative in time of the charge density of the previous iterate is the curl of a
divergence free path `M`: `M = ℙ^df (φ · 𝐃φ)`, or `M = 0` if `φ` does not depend on `t`. -/
theorem exists_transport_field (hT : 0 < T) (hX₀ : IsBackground X₀)
    (hI : IsAffineDatum X₀ aI φI) (h : IsAffinePath T X₀ a φ) (hp : IsPrev T aI φI a φ) :
    ∃ M : Pot, (∀ k, HinfPath T (M k)) ∧
      (∀ z ∈ Icc 0 T ×ˢ (univ : Set Plane), sderiv 0 (M 0) z + sderiv 1 (M 1) z = 0) ∧
      ∀ z ∈ slab T, fderiv ℝ (chargeField φ) z es = sderiv 0 (M 1) z - sderiv 1 (M 0) z := by
  have hO := isOpen_slab_path T
  have ha : ∀ k, ContDiffOn ℝ ∞ (a k) (slab T) := fun k =>
    h.contDiffOn_a hX₀ k
  have hφ : ContDiffOn ℝ ∞ φ (slab T) := h.contDiffOn_φ hX₀
  rcases hp with ⟨⟨V, hV⟩, -⟩ | ⟨-, hc⟩
  swap
  · have h0 : HinfPath T fun _ : HPlane => (0 : ℝ) := by
      have h1 := hinfPath_gaussI hT hX₀ hI
      exact (h1.sub h1).congr fun z _ => by simp
    refine ⟨fun _ _ => 0, fun _ => h0, fun z _ => by simp [sderiv], fun z hz => ?_⟩
    have h1 : HasDerivAt (fun s => chargeField φ (s, z.2)) 0 z.1 := by
      have : (fun s : ℝ => chargeField φ (s, z.2)) = fun _ => (1 - ‖φI z.2‖ ^ 2) / 2 := by
        funext s
        simp [chargeField, hc]
      rw [this]
      exact hasDerivAt_const _ _
    have h2 : ContDiffOn ℝ ∞ (chargeField φ) (slab T) := by
      unfold chargeField
      exact (contDiffOn_const.sub (hφ.norm_sq ℝ)).div_const 2
    have h3 : HasDerivAt (fun s => chargeField φ (s, z.2)) (fderiv ℝ (chargeField φ) z es) z.1 := by
      have h4 : HasFDerivAt (chargeField φ) (fderiv ℝ (chargeField φ) z) (z.1, z.2) :=
        (differentiableAt_of_isOpen hO h2 hz).hasFDerivAt
      exact h4.comp_hasDerivAt z.1
        (HasDerivAt.prodMk (hasDerivAt_id z.1) (hasDerivAt_const z.1 z.2))
    rw [h3.unique h1]
    simp [sderiv]
  · obtain ⟨-, -, -, -, -, -, hK, -⟩ := h.fields hT hX₀
    choose K hKp hKe using hK
    obtain ⟨B, C, hB, hC, -, he⟩ := HinfPath.helmholtz hT hKp
    refine ⟨B, hB, fun z hz => (he z hz).2.1, fun z hz => ?_⟩
    have hz' := slab_subset_closed T hz
    have hKs : ∀ j i : Fin 2, fderiv ℝ (fluxK a φ j) z (ex i) =
        sderiv i (B j) z + sderiv i (C j) z := by
      intro j i
      have h1 : fluxK a φ j =ᶠ[𝓝 z] K j := by
        filter_upwards [hO.mem_nhds hz] with y hy using hKe j y hy
      have h2 : K j =ᶠ[𝓝 z] fun y => B j y + C j y := by
        filter_upwards [closedSlab_mem_nhds hz] with y hy using (he y hy).1 j
      rw [(h1.trans h2).fderiv_eq, ← sderiv_eq ((hB j).1.add (hC j).1) i z hz,
        sderiv_add_apply (hB j).1 (hC j).1 i hz']
    rw [charge_transport_of_real_potential hO ha hφ hV z hz,
      ← curl_fluxK hO ha hφ hz, hKs 1 0, hKs 0 1]
    linear_combination (he z hz').2.2

/-- The primitive in time `I` of the divergence free transport field `M`: it is divergence free and
its curl is the increment of the charge density. -/
theorem exists_potential_increment (hT : 0 < T) (hX₀ : IsBackground X₀)
    (hI : IsAffineDatum X₀ aI φI) (h : IsAffinePath T X₀ a φ) (hp : IsPrev T aI φI a φ)
    (hφ0 : ∀ x, φ (0, x) = φI x) :
    ∃ I : Pot, (∀ k, HinfPath T (I k)) ∧ (∀ k x, I k (0, x) = 0) ∧
      (∀ z ∈ slab T, sderiv 0 (I 0) z + sderiv 1 (I 1) z = 0) ∧
      ∀ z ∈ slab T, sderiv 0 (I 1) z - sderiv 1 (I 0) z =
        chargeField φ z - (1 - ‖φI z.2‖ ^ 2) / 2 := by
  obtain ⟨M, hM, hdiv, hcurl⟩ := exists_transport_field hT hX₀ hI h hp
  have hP := fun k => HinfPath.primitive hT (hM k)
  set I : Pot := fun k z => ∫ s in (0 : ℝ)..z.1, M k (s, z.2) with hIdef
  have hIp : ∀ k, HinfPath T (I k) := fun k => (hP k).1
  have h0 : ∀ k x, I k (0, x) = 0 := fun k x => by simp [hIdef]
  have h0d : ∀ (j k : Fin 2) (x : Plane), sderiv j (I k) (0, x) = 0 := by
    intro j k x
    have : (fun y => I k (0, y)) = fun _ => 0 := funext (h0 k)
    unfold sderiv
    rw [this]
    simp
  have hd : ∀ (j k : Fin 2) (z : HPlane), z ∈ slab T →
      HasDerivAt (fun s => sderiv j (I k) (s, z.2)) (sderiv j (M k) z) z.1 := fun j k z hz =>
    hasDerivAt_sderiv (hIp k).1 (hM k).1 (hP k).2 j hz
  have hcI : ∀ (j k : Fin 2) (x : Plane),
      ContinuousOn (fun s => sderiv j (I k) (s, x)) (Icc 0 T) := fun j k x =>
    continuousOn_time (HinfPath.sderiv hT (hIp k) j).1 x
  obtain ⟨-, -, hρ, -⟩ := h.fields hT hX₀
  refine ⟨I, hIp, h0, fun z hz => ?_, fun z hz => ?_⟩
  · have hz1 : z.1 ∈ Icc 0 T := Ioo_subset_Icc_self hz.1
    have := eq_of_hasDerivAt_zero_Ioo (T := T)
      (g := fun s => sderiv 0 (I 0) (s, z.2) + sderiv 1 (I 1) (s, z.2))
      ((hcI 0 0 z.2).add (hcI 1 1 z.2))
      (fun t ht => by
        have hw : (t, z.2) ∈ slab T := ⟨ht, mem_univ _⟩
        have h1 := (hd 0 0 _ hw).add (hd 1 1 _ hw)
        rw [hdiv _ (slab_subset_closed T hw)] at h1
        exact h1) hz1
    simpa [h0d] using this
  · have hz1 : z.1 ∈ Icc 0 T := Ioo_subset_Icc_self hz.1
    have := eq_of_hasDerivAt_zero_Ioo (T := T)
      (g := fun s => sderiv 0 (I 1) (s, z.2) - sderiv 1 (I 0) (s, z.2) -
        chargeField φ (s, z.2))
      (((hcI 0 1 z.2).sub (hcI 1 0 z.2)).sub (continuousOn_time hρ.1 z.2))
      (fun t ht => by
        have hw : (t, z.2) ∈ slab T := ⟨ht, mem_univ _⟩
        have h1 := ((hd 0 1 _ hw).sub (hd 1 0 _ hw)).sub (hasDerivAt_time_of_closed hρ.1 hw)
        rw [hcurl _ hw, sub_self] at h1
        exact h1) hz1
    simp only [h0d, sub_self, zero_sub] at this
    have h2 : chargeField φ (0, z.2) = (1 - ‖φI z.2‖ ^ 2) / 2 := by
      simp [chargeField, hφ0]
    rw [h2] at this
    have hzz : ((z.1, z.2) : HPlane) = z := rfl
    rw [hzz] at this
    linarith

end Magnetic
