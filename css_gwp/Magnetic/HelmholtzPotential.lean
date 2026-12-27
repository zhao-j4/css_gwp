module

public import css_gwp.Magnetic.LinearDefs
public import css_gwp.Magnetic.Analysis.WeakPoincare

/-!
# The Helmholtz decomposition in terms of potentials

For a Helmholtz decomposition `A = B + C` in `L^p(ℝ²)`, `1 ≤ p < ∞`, the formulas
`C = ∇Δ⁻¹ ∂^ℓ A_ℓ` and `B = ∇^⊥ Δ⁻¹ F₁₂`, where the potentials `Δ⁻¹ ∂^ℓ A_ℓ` and `Δ⁻¹ F₁₂` are
understood as locally integrable solutions of the corresponding Poisson equations in the sense of
distributions (`IsInvLapDiv`, `IsInvLapCurl`).

* `IsHelmholtz.exists_potentials`: such potentials exist, with the two parts as gradients;
* `IsHelmholtz.cf_eq`, `IsHelmholtz.df_eq`: every such potential whose gradient is in `L^p` gives
  the corresponding part.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace Magnetic

/-- `∫ φ Δη = -∫ ∇η · g` for a test function `η`, where `g` is the weak gradient of `φ`. -/
private lemma integral_mul_lap_of_weakGrad {φ : Plane → ℝ} {g : Fin 2 → Plane → ℝ}
    (hg : ∀ j, HasWeakDeriv univ (e j) φ (g j)) {η : Plane → ℝ} (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) :
    ∫ x, φ x * lap e η x = -∫ x, (fderiv ℝ η x (e 0) * g 0 x + fderiv ℝ η x (e 1) * g 1 x) := by
  have hφ : LocallyIntegrable φ := locallyIntegrableOn_univ.1 (hg 0).1
  have hgl : ∀ j, LocallyIntegrable (g j) := fun j => locallyIntegrableOn_univ.1 (hg j).2.1
  have h : ∀ j, ∫ x, fderiv ℝ (fun y => fderiv ℝ η y (e j)) x (e j) * φ x
      = -∫ x, fderiv ℝ η x (e j) * g j x := fun j => by
    simpa only [smul_eq_mul] using (hg j).2.2 _ (contDiff_dirD hη (e j))
      (hc.fderiv_apply ℝ (e j)) (subset_univ _)
  have hi : ∀ j, Integrable fun x => fderiv ℝ (fun y => fderiv ℝ η y (e j)) x (e j) * φ x :=
    fun j => integrable_dirD_mul (contDiff_dirD hη (e j)) (hc.fderiv_apply ℝ (e j)) hφ (e j)
  have hlap : (fun x => φ x * lap e η x) = fun x =>
      fderiv ℝ (fun y => fderiv ℝ η y (e 0)) x (e 0) * φ x
        + fderiv ℝ (fun y => fderiv ℝ η y (e 1)) x (e 1) * φ x := by
    funext x
    simp only [lap, Fin.sum_univ_two]
    ring
  rw [hlap, integral_add (hi 0) (hi 1), h 0, h 1,
    integral_add (integrable_dirD_mul hη hc (hgl 0) (e 0))
      (integrable_dirD_mul hη hc (hgl 1) (e 1))]
  ring

/-- A weak gradient has no curl. -/
private lemma integral_curl_weakGrad {φ : Plane → ℝ} {g : Fin 2 → Plane → ℝ}
    (hg : ∀ j, HasWeakDeriv univ (e j) φ (g j)) {η : Plane → ℝ} (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) :
    ∫ x, (fderiv ℝ η x (e 0) * g 1 x - fderiv ℝ η x (e 1) * g 0 x) = 0 := by
  have hgl : ∀ j, LocallyIntegrable (g j) := fun j => locallyIntegrableOn_univ.1 (hg j).2.1
  have h : ∀ i j, ∫ x, fderiv ℝ (fun y => fderiv ℝ η y (e i)) x (e j) * φ x
      = -∫ x, fderiv ℝ η x (e i) * g j x := fun i j => by
    simpa only [smul_eq_mul] using (hg j).2.2 _ (contDiff_dirD hη (e i))
      (hc.fderiv_apply ℝ (e i)) (subset_univ _)
  have hsym : (fun x => fderiv ℝ (fun y => fderiv ℝ η y (e 0)) x (e 1) * φ x)
      = fun x => fderiv ℝ (fun y => fderiv ℝ η y (e 1)) x (e 0) * φ x := by
    funext x
    rw [dirD_comm hη]
  have h01 := h 0 1
  rw [hsym, h 1 0] at h01
  rw [integral_sub (integrable_dirD_mul hη hc (hgl 1) (e 0))
    (integrable_dirD_mul hη hc (hgl 0) (e 1))]
  linarith

/-- Additivity of the two weak forms `∫ (∂₁η V₁ + ∂₂η V₂)` and `∫ (∂₁η V₂ - ∂₂η V₁)`. -/
private lemma integral_div_curl_add {A V W : Fin 2 → Plane → ℝ}
    (hV : ∀ j, LocallyIntegrable (V j)) (hW : ∀ j, LocallyIntegrable (W j))
    (hA : ∀ j, A j =ᵐ[volume] fun x => V j x + W j x) {η : Plane → ℝ} (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) :
    (∫ x, (fderiv ℝ η x (e 0) * A 0 x + fderiv ℝ η x (e 1) * A 1 x)
        = (∫ x, (fderiv ℝ η x (e 0) * V 0 x + fderiv ℝ η x (e 1) * V 1 x))
          + ∫ x, (fderiv ℝ η x (e 0) * W 0 x + fderiv ℝ η x (e 1) * W 1 x)) ∧
      ∫ x, (fderiv ℝ η x (e 0) * A 1 x - fderiv ℝ η x (e 1) * A 0 x)
        = (∫ x, (fderiv ℝ η x (e 0) * V 1 x - fderiv ℝ η x (e 1) * V 0 x))
          + ∫ x, (fderiv ℝ η x (e 0) * W 1 x - fderiv ℝ η x (e 1) * W 0 x) := by
  have iV := fun j v => integrable_dirD_mul hη hc (hV j) v
  have iW := fun j v => integrable_dirD_mul hη hc (hW j) v
  constructor
  · rw [← integral_add (f := fun x => fderiv ℝ η x (e 0) * V 0 x + fderiv ℝ η x (e 1) * V 1 x)
      (g := fun x => fderiv ℝ η x (e 0) * W 0 x + fderiv ℝ η x (e 1) * W 1 x)
      ((iV 0 (e 0)).add (iV 1 (e 1))) ((iW 0 (e 0)).add (iW 1 (e 1)))]
    refine integral_congr_ae ?_
    filter_upwards [hA 0, hA 1] with x h0 h1
    rw [h0, h1]
    ring
  · rw [← integral_add (f := fun x => fderiv ℝ η x (e 0) * V 1 x - fderiv ℝ η x (e 1) * V 0 x)
      (g := fun x => fderiv ℝ η x (e 0) * W 1 x - fderiv ℝ η x (e 1) * W 0 x)
      ((iV 1 (e 0)).sub (iV 0 (e 1))) ((iW 1 (e 0)).sub (iW 0 (e 1)))]
    refine integral_congr_ae ?_
    filter_upwards [hA 0, hA 1] with x h0 h1
    rw [h0, h1]
    ring

/-- The potentials `φ = Δ⁻¹ ∂^ℓ A_ℓ` and `ψ = Δ⁻¹ F₁₂` of a Helmholtz decomposition `A = B + C`
exist as locally integrable functions, and `C = ∇φ`, `B = (-∂₂ψ, ∂₁ψ)` weakly. -/
theorem IsHelmholtz.exists_potentials {p : ℝ≥0∞} (hp1 : 1 ≤ p) {A B C : Fin 2 → Plane → ℝ}
    (h : IsHelmholtz p A B C) : ∃ φ ψ : Plane → ℝ, IsInvLapDiv A φ ∧ IsInvLapCurl A ψ ∧
      (∀ j, HasWeakDeriv univ (e j) φ (C j)) ∧
      HasWeakDeriv univ (e 1) ψ (fun x => -B 0 x) ∧ HasWeakDeriv univ (e 0) ψ (B 1) := by
  have hB : ∀ j, LocallyIntegrable (B j) := fun j => (h.memLp_df j).locallyIntegrable hp1
  have hC : ∀ j, LocallyIntegrable (C j) := fun j => (h.memLp_cf j).locallyIntegrable hp1
  obtain ⟨φ, hφ⟩ := exists_hasWeakDeriv_of_curl_free hC h.curl_free
  set D : Fin 2 → Plane → ℝ := ![B 1, fun x => -B 0 x] with hDdef
  have hD : ∀ j, LocallyIntegrable (D j) := fun j => by
    fin_cases j
    · exact hB 1
    · exact (hB 0).neg
  have hDcurl : ∀ η : Plane → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ x, (fderiv ℝ η x (e 0) * D 1 x - fderiv ℝ η x (e 1) * D 0 x) = 0 := by
    intro η hη hc
    have heq : (fun x => fderiv ℝ η x (e 0) * D 1 x - fderiv ℝ η x (e 1) * D 0 x)
        = fun x => -(fderiv ℝ η x (e 0) * B 0 x + fderiv ℝ η x (e 1) * B 1 x) := by
      funext x
      simp only [hDdef, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [heq, integral_neg, h.div_free η hη hc, neg_zero]
  obtain ⟨ψ, hψ⟩ := exists_hasWeakDeriv_of_curl_free hD hDcurl
  refine ⟨φ, ψ, ⟨locallyIntegrableOn_univ.1 (hφ 0).1, fun η hη hc => ?_⟩,
    ⟨locallyIntegrableOn_univ.1 (hψ 0).1, fun η hη hc => ?_⟩, hφ, hψ 1, hψ 0⟩
  · rw [integral_mul_lap_of_weakGrad hφ hη hc, (integral_div_curl_add hB hC h.add hη hc).1,
      h.div_free η hη hc, zero_add]
  · rw [integral_mul_lap_of_weakGrad hψ hη hc, (integral_div_curl_add hB hC h.add hη hc).2,
      h.curl_free η hη hc, add_zero]
    congr 2
    funext x
    simp only [hDdef, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- The curl free part of `A` is `∇Δ⁻¹ ∂^ℓ A_ℓ`: for every potential `φ` with gradient in
`L^p`, `1 ≤ p < ∞`. -/
theorem IsHelmholtz.cf_eq {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {A B C : Fin 2 → Plane → ℝ}
    (h : IsHelmholtz p A B C) {φ : Plane → ℝ} {g : Fin 2 → Plane → ℝ} (hφ : IsInvLapDiv A φ)
    (hg : ∀ j, HasWeakDeriv univ (e j) φ (g j)) (hgp : ∀ j, MemLp (g j) p volume) (j : Fin 2) :
    C j =ᵐ[volume] g j := by
  have hA : ∀ k, MemLp (A k) p volume := fun k =>
    ((h.memLp_df k).add (h.memLp_cf k)).ae_eq (h.add k).symm
  have hV : ∀ k, MemLp (fun x => A k x - g k x) p volume := fun k => (hA k).sub (hgp k)
  have hadd : ∀ k, A k =ᵐ[volume] fun x => (A k x - g k x) + g k x := fun k =>
    Eventually.of_forall fun x => (sub_add_cancel _ _).symm
  have h' : IsHelmholtz p A (fun k x => A k x - g k x) g := by
    refine ⟨hV, hgp, hadd, fun η hη hc => ?_, fun η hη hc => integral_curl_weakGrad hg hη hc⟩
    have h1 := (integral_div_curl_add (fun k => (hV k).locallyIntegrable hp1)
      (fun k => (hgp k).locallyIntegrable hp1) hadd hη hc).1
    have h2 := hφ.2 η hη hc
    rw [integral_mul_lap_of_weakGrad hg hη hc] at h2
    linarith
  exact (h.unique hp1 hp h' j).2

/-- The divergence free part of `A` is `∇^⊥ Δ⁻¹ F₁₂`: for every potential `ψ` with gradient in
`L^p`, `1 ≤ p < ∞`. -/
theorem IsHelmholtz.df_eq {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {A B C : Fin 2 → Plane → ℝ}
    (h : IsHelmholtz p A B C) {ψ : Plane → ℝ} {g : Fin 2 → Plane → ℝ} (hψ : IsInvLapCurl A ψ)
    (hg : ∀ j, HasWeakDeriv univ (e j) ψ (g j)) (hgp : ∀ j, MemLp (g j) p volume) :
    B 0 =ᵐ[volume] (fun x => -g 1 x) ∧ B 1 =ᵐ[volume] g 0 := by
  have hA : ∀ k, MemLp (A k) p volume := fun k =>
    ((h.memLp_df k).add (h.memLp_cf k)).ae_eq (h.add k).symm
  set V : Fin 2 → Plane → ℝ := ![fun x => -g 1 x, g 0] with hVdef
  have hV : ∀ k, MemLp (V k) p volume := fun k => by
    fin_cases k
    · exact (hgp 1).neg
    · exact hgp 0
  have hW : ∀ k, MemLp (fun x => A k x - V k x) p volume := fun k => (hA k).sub (hV k)
  have hadd : ∀ k, A k =ᵐ[volume] fun x => V k x + (A k x - V k x) := fun k =>
    Eventually.of_forall fun x => (add_sub_cancel _ _).symm
  have hgl : ∀ k, LocallyIntegrable (g k) := fun k => (hgp k).locallyIntegrable hp1
  have h' : IsHelmholtz p A V (fun k x => A k x - V k x) := by
    refine ⟨hV, hW, hadd, fun η hη hc => ?_, fun η hη hc => ?_⟩
    · have heq : (fun x => fderiv ℝ η x (e 0) * V 0 x + fderiv ℝ η x (e 1) * V 1 x)
          = fun x => -(fderiv ℝ η x (e 0) * g 1 x - fderiv ℝ η x (e 1) * g 0 x) := by
        funext x
        simp only [hVdef, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [heq, integral_neg, integral_curl_weakGrad hg hη hc, neg_zero]
    · have h1 := (integral_div_curl_add (fun k => (hV k).locallyIntegrable hp1)
        (fun k => (hW k).locallyIntegrable hp1) hadd hη hc).2
      have h2 := hψ.2 η hη hc
      rw [integral_mul_lap_of_weakGrad hg hη hc] at h2
      have heq : (fun x => fderiv ℝ η x (e 0) * V 1 x - fderiv ℝ η x (e 1) * V 0 x)
          = fun x => fderiv ℝ η x (e 0) * g 0 x + fderiv ℝ η x (e 1) * g 1 x := by
        funext x
        simp only [hVdef, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [heq] at h1
      linarith
  exact ⟨(h.unique hp1 hp h' 0).1, (h.unique hp1 hp h' 1).1⟩

end Magnetic
