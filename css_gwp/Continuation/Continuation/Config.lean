module

public import css_gwp.Continuation.Comparable
public import css_gwp.Magnetic.Analysis.WeakDeriv.Basic

/-!
# Finite-energy configurations which agree up to null sets

The weak derivatives `∂_j A_k`, `𝐃_j φ`, `∂_j G` of a finite-energy configuration are determined,
almost everywhere, by `(A, φ)`. Hence the quantities built from them (the sizes of the data, the
energy, the Coulomb condition, the metric of `𝔈`) only depend on the a.e. classes of `A` and `φ`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ComplexConjugate

public section

namespace Magnetic

namespace FEConfig

variable {Z W : FEConfig}

private theorem ex_ae_of_weak {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {v : Plane} {f g f' g' : Plane → F} (hf : HasWeakDeriv univ v f f')
    (hg : HasWeakDeriv univ v g g') (h : f =ᵐ[volume] g) : f' =ᵐ[volume] g' := by
  have h1 := hf.congr_ae (ae_restrict_of_ae h) Filter.EventuallyEq.rfl
  have h2 := h1.ae_unique isOpen_univ hg
  rwa [Measure.restrict_univ] at h2

/-- The weak derivatives `∂_j A_k` only depend on the a.e. class of `A`. -/
theorem da_ae_congr (ha : ∀ k, Z.a k =ᵐ[volume] W.a k) (j k : Fin 2) :
    Z.da j k =ᵐ[volume] W.da j k :=
  ex_ae_of_weak (Z.weak_da j k) (W.weak_da j k) (ha k)

/-- The magnetic field only depends on the a.e. class of `A`. -/
theorem F_ae_congr (ha : ∀ k, Z.a k =ᵐ[volume] W.a k) : Z.F =ᵐ[volume] W.F := by
  filter_upwards [da_ae_congr ha 0 1, da_ae_congr ha 1 0] with x h1 h2
  simp only [FEConfig.F, h1, h2]

/-- The Gauss tension field only depends on the a.e. classes of `A` and `φ`. -/
theorem G_ae_congr (ha : ∀ k, Z.a k =ᵐ[volume] W.a k) (hφ : Z.φ =ᵐ[volume] W.φ) :
    Z.G =ᵐ[volume] W.G := by
  filter_upwards [F_ae_congr ha, hφ] with x h1 h2
  simp only [FEConfig.G, gaussTension, h1, h2]

/-- The weak derivatives of the Gauss tension field only depend on the a.e. classes of `A`
and `φ`. -/
theorem dG_ae_congr (ha : ∀ k, Z.a k =ᵐ[volume] W.a k) (hφ : Z.φ =ᵐ[volume] W.φ) (j : Fin 2) :
    Z.dG j =ᵐ[volume] W.dG j :=
  ex_ae_of_weak (Z.weak_dG j) (W.weak_dG j) (G_ae_congr ha hφ)

/-- The weak covariant derivatives only depend on the a.e. classes of `A` and `φ`. -/
theorem Dφ_ae_congr (ha : ∀ k, Z.a k =ᵐ[volume] W.a k) (hφ : Z.φ =ᵐ[volume] W.φ) (j : Fin 2) :
    Z.Dφ j =ᵐ[volume] W.Dφ j := by
  have h := ex_ae_of_weak (Z.weak_Dφ j).2 (W.weak_Dφ j).2 hφ
  have hc : ∀ (V : FEConfig) (x : Plane), conn V.a x (e j) = V.a j x := fun V x => by
    fin_cases j <;> simp [conn, e, Fin.sum_univ_two]
  filter_upwards [h, ha j, hφ] with x hx h1 h2
  rw [hc, hc, h1, h2] at hx
  exact add_right_cancel hx

/-- The size `‖G‖_{L^∞ ∩ H¹}` only depends on the a.e. classes of `A` and `φ`. -/
theorem gaussSize_congr (ha : ∀ k, Z.a k =ᵐ[volume] W.a k) (hφ : Z.φ =ᵐ[volume] W.φ) :
    gaussSize Z = gaussSize W := by
  unfold gaussSize
  rw [eLpNorm_congr_ae (G_ae_congr ha hφ), eLpNorm_congr_ae (G_ae_congr ha hφ),
    Finset.sum_congr rfl fun j _ => eLpNorm_congr_ae (dG_ae_congr ha hφ j)]

/-- The abelian Higgs energy only depends on the a.e. classes of `A` and `φ`. -/
theorem higgsEnergy_congr (lam : ℝ) (ha : ∀ k, Z.a k =ᵐ[volume] W.a k)
    (hφ : Z.φ =ᵐ[volume] W.φ) : Z.higgsEnergy lam = W.higgsEnergy lam := by
  have hc : (fun x => 1 - ‖Z.φ x‖ ^ 2) =ᵐ[volume] fun x => 1 - ‖W.φ x‖ ^ 2 := by
    filter_upwards [hφ] with x hx
    rw [hx]
  unfold FEConfig.higgsEnergy
  rw [eLpNorm_congr_ae (F_ae_congr ha), eLpNorm_congr_ae hc,
    Finset.sum_congr rfl fun j _ => by rw [eLpNorm_congr_ae (Dφ_ae_congr ha hφ j)]]

/-- The Coulomb condition only depends on the a.e. class of `A`. -/
theorem IsCoulomb.congr (h : Z.IsCoulomb) (ha : ∀ k, W.a k =ᵐ[volume] Z.a k) : W.IsCoulomb := by
  unfold FEConfig.IsCoulomb at h ⊢
  filter_upwards [h, da_ae_congr ha 0 0, da_ae_congr ha 1 1] with x hx h0 h1
  rw [h0, h1, hx]

/-- The metric of `𝔈` between two configurations only depends on the functions `A` and `φ`. -/
theorem distE_congr {Z' W' : FEConfig} (ha : Z'.a = Z.a) (hφ : Z'.φ = Z.φ) (hb : W'.a = W.a)
    (hψ : W'.φ = W.φ) : distE Z' W' = distE Z W := by
  have ha' : ∀ k, Z'.a k =ᵐ[volume] Z.a k := fun k => by rw [ha]
  have hb' : ∀ k, W'.a k =ᵐ[volume] W.a k := fun k => by rw [hb]
  have hφ' : Z'.φ =ᵐ[volume] Z.φ := by rw [hφ]
  have hψ' : W'.φ =ᵐ[volume] W.φ := by rw [hψ]
  have h1 : distDφ Z' W' = distDφ Z W := by
    refine Finset.sum_congr rfl fun j _ => eLpNorm_congr_ae ?_
    filter_upwards [Dφ_ae_congr ha' hφ' j, Dφ_ae_congr hb' hψ' j] with x h h'
    rw [h, h']
  have h2 : distG Z' W' = distG Z W := by
    unfold distG
    congr 1
    · refine eLpNorm_congr_ae ?_
      filter_upwards [G_ae_congr ha' hφ', G_ae_congr hb' hψ'] with x h h'
      rw [h, h']
    · refine Finset.sum_congr rfl fun j _ => eLpNorm_congr_ae ?_
      filter_upwards [dG_ae_congr ha' hφ' j, dG_ae_congr hb' hψ' j] with x h h'
      rw [h, h']
  have h3 : distA Z' W' = distA Z W := by
    unfold distA
    congr 1
    · rw [ha, hb]
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
        eLpNorm_congr_ae ?_
      filter_upwards [da_ae_congr ha' j k, da_ae_congr hb' j k] with x h h'
      rw [h, h']
  unfold distE
  rw [h1, h2, h3, hφ, hψ]

end FEConfig

/-- A smooth solution remains one if the time slices are replaced by smooth configurations with the
same potential and scalar field. -/
theorem IsSmoothSolution.congr_slices {lam T : ℝ} {A : HConn} {φ : HPlane → ℂ}
    {X Y : ℝ → FEConfig} (h : IsSmoothSolution lam T A φ X)
    (ha : ∀ t ∈ Icc 0 T, (Y t).a = (X t).a) (hφ : ∀ t ∈ Icc 0 T, (Y t).φ = (X t).φ)
    (hs : ∀ t ∈ Icc 0 T, IsSmoothConfig (Y t)) : IsSmoothSolution lam T A φ Y where
  smooth_A := h.smooth_A
  smooth_φ := h.smooth_φ
  eq := h.eq
  slice_a t ht k := by rw [ha t ht]; exact h.slice_a t ht k
  slice_φ t ht := by rw [hφ t ht]; exact h.slice_φ t ht
  smooth_slice := hs
  energy := h.energy
  continuous t ht := by
    refine (h.continuous t ht).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs'
    exact (FEConfig.distE_congr (ha s hs') (hφ s hs') (ha t ht) (hφ t ht)).symm
  potential_t := h.potential_t
  potential_x := h.potential_x

end Magnetic
