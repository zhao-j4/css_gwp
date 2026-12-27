module

public import css_gwp.Magnetic.BiotSavart.Convolution
public import css_gwp.Magnetic.BiotSavart.Liouville

/-!
# The Biot–Savart law

For a Helmholtz decomposition `A = B + C` in `L^p`, `1 ≤ p < ∞`:

* if `∂₁A₂ - ∂₂A₁ = F ∈ L^r`, `1 ≤ r < 2`, then the divergence free part is
  `B = (-∂₂Δ⁻¹F, ∂₁Δ⁻¹F)`;
* if `∂^ℓA_ℓ = D ∈ L^r`, `1 ≤ r < 2`, then the curl free part is `C = ∇Δ⁻¹D`;

where `∂_kΔ⁻¹` is the convolution with the Biot–Savart kernel.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

public section

namespace Magnetic

/-- For `f ∈ L^r`, `1 ≤ r < 2`, the Biot–Savart integral converges absolutely a.e. -/
theorem integrable_newtonGrad_mul {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr : r < 2) {f : Plane → ℝ}
    (hf : MemLp f r volume) (k : Fin 2) :
    ∀ᵐ x, Integrable fun y => newtonGrad k (x - y) * f y :=
  (exists_gradInvLap_decomp hr1 hr hf k).1

/-- A field in `L^p` with the same weak divergence and curl as a field whose components are sums of
functions in `L^r` and `L^m` coincides with it. -/
private lemma ae_eq_of_weak_div_curl {p r : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hr1 : 1 ≤ r)
    (hr : r ≠ ⊤) {X Y : Fin 2 → Plane → ℝ} (hX : ∀ j, MemLp (X j) p volume)
    (hY : ∀ j, ∃ g₁ g₂ : Plane → ℝ, ∃ m : ℝ≥0∞, 1 ≤ m ∧ m ≠ ⊤ ∧ MemLp g₁ r volume ∧
      MemLp g₂ m volume ∧ Y j =ᵐ[volume] fun x => g₁ x + g₂ x)
    (hdiv : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, (fderiv ℝ ψ x (e 0) * X 0 x + fderiv ℝ ψ x (e 1) * X 1 x)
        = ∫ x, (fderiv ℝ ψ x (e 0) * Y 0 x + fderiv ℝ ψ x (e 1) * Y 1 x))
    (hcurl : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, (fderiv ℝ ψ x (e 0) * X 1 x - fderiv ℝ ψ x (e 1) * X 0 x)
        = ∫ x, (fderiv ℝ ψ x (e 0) * Y 1 x - fderiv ℝ ψ x (e 1) * Y 0 x))
    (j : Fin 2) : X j =ᵐ[volume] Y j := by
  have lX : ∀ k, LocallyIntegrable (X k) volume := fun k => (hX k).locallyIntegrable hp1
  have lY : ∀ k, LocallyIntegrable (Y k) volume := by
    intro k
    obtain ⟨g₁, g₂, m, hm1, _, h1, h2, h⟩ := hY k
    exact ((h1.locallyIntegrable hr1).add (h2.locallyIntegrable hm1)).congr h.symm
  set D : Fin 2 → Plane → ℝ := fun k x => X k x - Y k x with hD
  have lD : ∀ k, LocallyIntegrable (D k) volume := fun k => (lX k).sub (lY k)
  have key : D j =ᵐ[volume] 0 := by
    have hΔ : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫ x, D j x * lap e ψ x = 0 := by
      intro ψ hψ hψc
      refine integral_mul_lap_eq_zero_of_div_curl_free lD (fun η hη hc => ?_)
        (fun η hη hc => ?_) j hψ hψc
      · have i : ∀ (Z : Fin 2 → Plane → ℝ), (∀ k, LocallyIntegrable (Z k) volume) →
            Integrable (fun x => fderiv ℝ η x (e 0) * Z 0 x + fderiv ℝ η x (e 1) * Z 1 x) :=
          fun Z hZ => (integrable_dirD_mul hη hc (hZ 0) _).add (integrable_dirD_mul hη hc (hZ 1) _)
        have e1 : (fun x => fderiv ℝ η x (e 0) * D 0 x + fderiv ℝ η x (e 1) * D 1 x)
            = fun x => (fderiv ℝ η x (e 0) * X 0 x + fderiv ℝ η x (e 1) * X 1 x)
              - (fderiv ℝ η x (e 0) * Y 0 x + fderiv ℝ η x (e 1) * Y 1 x) := by
          funext x; simp only [hD]; ring
        rw [e1, integral_sub (i X lX) (i Y lY), hdiv η hη hc, sub_self]
      · have i : ∀ (Z : Fin 2 → Plane → ℝ), (∀ k, LocallyIntegrable (Z k) volume) →
            Integrable (fun x => fderiv ℝ η x (e 0) * Z 1 x - fderiv ℝ η x (e 1) * Z 0 x) :=
          fun Z hZ => (integrable_dirD_mul hη hc (hZ 1) _).sub (integrable_dirD_mul hη hc (hZ 0) _)
        have e1 : (fun x => fderiv ℝ η x (e 0) * D 1 x - fderiv ℝ η x (e 1) * D 0 x)
            = fun x => (fderiv ℝ η x (e 0) * X 1 x - fderiv ℝ η x (e 1) * X 0 x)
              - (fderiv ℝ η x (e 0) * Y 1 x - fderiv ℝ η x (e 1) * Y 0 x) := by
          funext x; simp only [hD]; ring
        rw [e1, integral_sub (i X lX) (i Y lY), hcurl η hη hc, sub_self]
    obtain ⟨g₁, g₂, m, hm1, hmt, h1, h2, h⟩ := hY j
    refine ae_eq_zero_of_weakly_harmonic_add hp1 hp hr1 hr hm1 hmt (hX j) h1.neg h2.neg ?_ hΔ
    filter_upwards [h] with x hx
    simp only [hD, hx, Pi.neg_apply]
    ring
  filter_upwards [key] with x hx
  exact sub_eq_zero.1 hx

/-- **Biot–Savart law** (paper, Section 2.1, divergence free part): if `A = B + C` is
the Helmholtz decomposition in `L^p`, `1 ≤ p < ∞`, and `∂₁A₂ - ∂₂A₁ = F ∈ L^r`, `1 ≤ r < 2`,
then `B = (-∂₂Δ⁻¹F, ∂₁Δ⁻¹F)`. -/
theorem biot_savart {p r : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hr1 : 1 ≤ r) (hr : r < 2)
    {A B C : Fin 2 → Plane → ℝ} (h : IsHelmholtz p A B C) {F : Plane → ℝ} (hF : MemLp F r volume)
    (hcurl : HasWeakCurl A F) :
    B 0 =ᵐ[volume] (fun x => -gradInvLap 1 F x) ∧ B 1 =ᵐ[volume] gradInvLap 0 F := by
  have hrt : r ≠ ⊤ := (hr.trans ENNReal.ofNat_lt_top).ne
  set Y : Fin 2 → Plane → ℝ := ![fun x => -gradInvLap 1 F x, gradInvLap 0 F] with hYdef
  have hY : ∀ j, ∃ g₁ g₂ : Plane → ℝ, ∃ m : ℝ≥0∞, 1 ≤ m ∧ m ≠ ⊤ ∧ MemLp g₁ r volume ∧
      MemLp g₂ m volume ∧ Y j =ᵐ[volume] fun x => g₁ x + g₂ x := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · obtain ⟨_, g₁, g₂, m, hm1, hmt, h1, h2, he⟩ := exists_gradInvLap_decomp hr1 hr hF 1
      refine ⟨-g₁, -g₂, m, hm1, hmt, h1.neg, h2.neg, ?_⟩
      filter_upwards [he] with x hx
      simp only [hYdef, Matrix.cons_val_zero, hx, Pi.neg_apply]
      ring
    · obtain ⟨_, g₁, g₂, m, hm1, hmt, h1, h2, he⟩ := exists_gradInvLap_decomp hr1 hr hF 0
      exact ⟨g₁, g₂, m, hm1, hmt, h1, h2, he⟩
  have key : ∀ j, B j =ᵐ[volume] Y j := by
    refine fun j => ae_eq_of_weak_div_curl hp1 hp hr1 hrt h.memLp_df hY (fun ψ hψ hc => ?_)
      (fun ψ hψ hc => ?_) j
    · rw [h.div_free ψ hψ hc]
      have e1 : (fun x => fderiv ℝ ψ x (e 0) * Y 0 x + fderiv ℝ ψ x (e 1) * Y 1 x)
          = fun x => -(fderiv ℝ ψ x (e 0) * gradInvLap 1 F x
            - fderiv ℝ ψ x (e 1) * gradInvLap 0 F x) := by
        funext x
        simp only [hYdef, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [e1, integral_neg, integral_fderiv_mul_gradInvLap_curl hr1 hr hF hψ hc, neg_zero]
    · have e1 : (fun x => fderiv ℝ ψ x (e 0) * Y 1 x - fderiv ℝ ψ x (e 1) * Y 0 x)
          = fun x => fderiv ℝ ψ x (e 0) * gradInvLap 0 F x
            + fderiv ℝ ψ x (e 1) * gradInvLap 1 F x := by
        funext x
        simp only [hYdef, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [e1, integral_fderiv_mul_gradInvLap hr1 hr hF hψ hc, ← hcurl.2 ψ hψ hc]
      have i : ∀ (Z : Fin 2 → Plane → ℝ), (∀ k, MemLp (Z k) p volume) →
          Integrable (fun x => fderiv ℝ ψ x (e 0) * Z 1 x - fderiv ℝ ψ x (e 1) * Z 0 x) :=
        fun Z hZ => (integrable_dirD_mul hψ hc ((hZ 1).locallyIntegrable hp1) _).sub
          (integrable_dirD_mul hψ hc ((hZ 0).locallyIntegrable hp1) _)
      have e2 : (fun x => fderiv ℝ ψ x (e 0) * A 1 x - fderiv ℝ ψ x (e 1) * A 0 x)
          =ᵐ[volume] fun x => (fderiv ℝ ψ x (e 0) * B 1 x - fderiv ℝ ψ x (e 1) * B 0 x)
            + (fderiv ℝ ψ x (e 0) * C 1 x - fderiv ℝ ψ x (e 1) * C 0 x) := by
        filter_upwards [h.add 0, h.add 1] with x h0 h1
        rw [h0, h1]; ring
      rw [integral_congr_ae e2, integral_add (i B h.memLp_df) (i C h.memLp_cf),
        h.curl_free ψ hψ hc, add_zero]
  exact ⟨key 0, key 1⟩

/-- **Biot–Savart law** (paper, Section 2.1, curl free part): if `A = B + C` is the Helmholtz
decomposition in `L^p`, `1 ≤ p < ∞`, and `∂^ℓA_ℓ = D ∈ L^r`, `1 ≤ r < 2`, then `C = ∇Δ⁻¹D`,
where `∂_kΔ⁻¹D` is the convolution with the Biot–Savart kernel. -/
theorem helmholtz_cf_eq_gradInvLap {p r : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hr1 : 1 ≤ r)
    (hr : r < 2) {A B C : Fin 2 → Plane → ℝ} (h : IsHelmholtz p A B C) {D : Plane → ℝ}
    (hD : MemLp D r volume) (hdiv : HasWeakDiv A D) (k : Fin 2) :
    C k =ᵐ[volume] gradInvLap k D := by
  have hrt : r ≠ ⊤ := (hr.trans ENNReal.ofNat_lt_top).ne
  refine ae_eq_of_weak_div_curl (Y := fun j => gradInvLap j D) hp1 hp hr1 hrt h.memLp_cf
    (fun j => (exists_gradInvLap_decomp hr1 hr hD j).2) (fun ψ hψ hc => ?_)
    (fun ψ hψ hc => ?_) k
  · rw [integral_fderiv_mul_gradInvLap hr1 hr hD hψ hc, ← hdiv.2 ψ hψ hc]
    have i : ∀ (Z : Fin 2 → Plane → ℝ), (∀ k, MemLp (Z k) p volume) →
        Integrable (fun x => fderiv ℝ ψ x (e 0) * Z 0 x + fderiv ℝ ψ x (e 1) * Z 1 x) :=
      fun Z hZ => (integrable_dirD_mul hψ hc ((hZ 0).locallyIntegrable hp1) _).add
        (integrable_dirD_mul hψ hc ((hZ 1).locallyIntegrable hp1) _)
    have e2 : (fun x => fderiv ℝ ψ x (e 0) * A 0 x + fderiv ℝ ψ x (e 1) * A 1 x)
        =ᵐ[volume] fun x => (fderiv ℝ ψ x (e 0) * B 0 x + fderiv ℝ ψ x (e 1) * B 1 x)
          + (fderiv ℝ ψ x (e 0) * C 0 x + fderiv ℝ ψ x (e 1) * C 1 x) := by
      filter_upwards [h.add 0, h.add 1] with x h0 h1
      rw [h0, h1]; ring
    rw [integral_congr_ae e2, integral_add (i B h.memLp_df) (i C h.memLp_cf),
      h.div_free ψ hψ hc, zero_add]
  · rw [integral_fderiv_mul_gradInvLap_curl hr1 hr hD hψ hc, h.curl_free ψ hψ hc]

end Magnetic
