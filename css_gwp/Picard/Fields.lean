module

public import css_gwp.Picard.Fields.Step

/-!
# Lemmas C.4 and C.5: the fields of an iterate

The curvature of the iterate `Â = Â^df + Â^cf` is determined by the previous iterate and the data:
`F̂₁₂ = ½(1 - |φ|²) - G` and `F̂_{tj} = K_j + ∂_j G`. The divergence free part is transported by the
divergence free part of the flux `K`, and the curl free part solves a heat equation.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- The iteration step restricts to shorter time intervals. -/
theorem IterationStep.mono {lam T T' : ℝ} (h' : T' ≤ T) {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ}
    {φI : Plane → ℂ} {a adf acf : Pot} {φ ψ : HPlane → ℂ}
    (h : IterationStep lam T X₀ aI φI a φ adf acf ψ) :
    IterationStep lam T' X₀ aI φI a φ adf acf ψ := by
  have hs : ∀ z ∈ slab T', z ∈ slab T := fun z hz =>
    ⟨⟨hz.1.1, hz.1.2.trans_le h'⟩, hz.2⟩
  have hp : ∀ {b : Pot} {χ : HPlane → ℂ}, IsAffinePath T X₀ b χ → IsAffinePath T' X₀ b χ :=
    fun hb => ⟨fun k => (hb.a k).mono h', hb.φ.mono h'⟩
  refine ⟨h.back, h.datum, hp h.path, ?_, ?_, hp h.path_hat, fun k => (h.path_cf k).mono h'⟩
  · rcases h.prev with ⟨⟨V, hV⟩, h0⟩ | h0
    · exact Or.inl ⟨⟨V, fun z hz => hV z (hs z hz)⟩, h0⟩
    · exact Or.inr h0
  · have I := h.iterate
    exact ⟨fun z hz => I.schrodinger z (hs z hz),
      fun t ht => I.heat t ⟨ht.1, ht.2.trans_le h'⟩,
      fun z hz => I.elliptic z (hs z hz), fun z hz => I.div_free z (hs z hz),
      fun t ht => I.normal t ⟨ht.1, ht.2.trans h'⟩, I.init_a, I.init_ψ⟩

/-- At `t = 0` the iterate is the initial data. -/
theorem IterationStep.init {lam T : ℝ} (hT : 0 < T) {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ}
    {φI : Plane → ℂ} {a adf acf : Pot} {φ ψ : HPlane → ℂ}
    (h : IterationStep lam T X₀ aI φI a φ adf acf ψ) :
    (∀ k x, hat adf acf k (0, x) = aI k x) ∧ ∀ x, ψ (0, x) = φI x := by
  refine ⟨fun k x => ?_, h.iterate.init_ψ⟩
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hc : Continuous fun y : Plane => hat adf acf k (0, y) := by
    have h1 := (contDiff_slice_closed (h.path_hat.a k).1 h0).continuous.add
      (h.back.smooth_a k).continuous
    exact h1.congr fun y => sub_add_cancel _ _
  have haI : Continuous (aI k) := (h.datum.contDiff_a h.back k).continuous
  have hae : (fun y : Plane => hat adf acf k (0, y)) =ᵐ[volume] aI k := by
    filter_upwards [h.iterate.init_a.add k] with y hy
    exact hy.symm
  exact congrFun ((hc.ae_eq_iff_eq volume haI).1 hae) x

/-- The magnetic field of the iterate, `F̂₁₂ = ½(1 - |φ|²) - G`. -/
theorem iterate_curv {lam T : ℝ} {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ}
    {a adf acf : Pot} {φ ψ : HPlane → ℂ} (h : IterationStep lam T X₀ aI φI a φ adf acf ψ) :
    ∀ z ∈ slab T, magField (spConn (hat adf acf)) z = chargeField φ z - gaussI aI φI z.2 := by
  intro z hz
  have d : ∀ k, DifferentiableAt ℝ (adf k) z ∧ DifferentiableAt ℝ (acf k) z := fun k =>
    ⟨differentiableAt_of_isOpen (isOpen_slab_picard T) (h.contDiffOn_adf k) hz,
      differentiableAt_of_isOpen (isOpen_slab_picard T) (h.contDiffOn_acf k) hz⟩
  have e1 : ∀ (k : Fin 2) (v : HPlane), fderiv ℝ (hat adf acf k) z v =
      fderiv ℝ (adf k) z v + fderiv ℝ (acf k) z v := fun k v => by
    change fderiv ℝ (fun w => adf k w + acf k w) z v = _
    rw [fderiv_fun_add (d k).1 (d k).2]
    rfl
  have h1 := h.curl_adf z hz
  have h2 := h.curl_acf z hz
  have h3 : magField (spConn (hat adf acf)) z = fderiv ℝ (hat adf acf 1) z (ex 0) -
      fderiv ℝ (hat adf acf 0) z (ex 1) := congrFun (curv_spConn_ex (hat adf acf) 0 1) z
  rw [h3, e1, e1]
  linear_combination h1 + h2

/-- The electric field of the iterate, `F̂_{tj} = -ε_{jk} Im(φ̄ 𝐃^k φ) + Re(φ̄ 𝐃_j φ) + ∂_j G`. No
projection is needed. -/
theorem iterate_electric {lam T : ℝ} {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ}
    {a adf acf : Pot} {φ ψ : HPlane → ℂ} (h : IterationStep lam T X₀ aI φI a φ adf acf ψ)
    (hV : SolvesPrev T a φ) : ∀ z ∈ slab T, ∀ j,
      curv (dtConn (hat adf acf)) es (ex j) z =
        fluxK a φ j z + fderiv ℝ (gaussI aI φI) z.2 (e j) := by
  rintro ⟨t, x⟩ hz j
  have ht : t ∈ Ioo 0 T := hz.1
  obtain ⟨Kdf, Kcf, hK, hheat⟩ := h.heat_ae t ht
  obtain ⟨Kcf', hK'⟩ := h.transport hV t ht
  have hu := fun k => (hK.unique one_le_two ENNReal.ofNat_ne_top hK' k).1
  have hae : (fun y : Plane => curv (dtConn (hat adf acf)) es (ex j) (t, y)) =ᵐ[volume]
      fun y => fluxK a φ j (t, y) + fderiv ℝ (gaussI aI φI) y (e j) := by
    filter_upwards [hheat j, hu j, hK.add j] with y h1 h2 h3
    rw [h.electric_eq (t, y) ⟨ht, mem_univ y⟩ j, h1, h3, h2]
    ring
  have c1 : Continuous fun y : Plane => curv (dtConn (hat adf acf)) es (ex j) (t, y) :=
    (h.contDiff_electric ht j).continuous
  have c2 : Continuous fun y : Plane => fluxK a φ j (t, y) + fderiv ℝ (gaussI aI φI) y (e j) :=
    (h.contDiff_fluxK ht j).continuous.add
      (contDiff_dirD h.contDiff_gaussI (e j)).continuous
  exact congrFun ((c1.ae_eq_iff_eq volume c2).1 hae) x

/-- Lemma C.4, (C.12): `∂_t Â^df = ℙ^df (φ · 𝐃φ)`. -/
theorem iterate_transport {lam T : ℝ} {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ}
    {a adf acf : Pot} {φ ψ : HPlane → ℂ} (h : IterationStep lam T X₀ aI φI a φ adf acf ψ)
    (hV : SolvesPrev T a φ) : ∀ t ∈ Ioo 0 T, ∃ Kcf : Fin 2 → Plane → ℝ,
      IsHelmholtz 2 (fun j x => fluxK a φ j (t, x)) (fun j x => fderiv ℝ (adf j) (t, x) es) Kcf :=
  h.transport hV

/-- The remark after Lemma C.4: for the first iterate the divergence free part does not depend on
`t`. For the curl free part this fails in general. -/
theorem iterate_transport_first {lam T : ℝ} {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ}
    {φI : Plane → ℂ} {a adf acf : Pot} {φ ψ : HPlane → ℂ}
    (h : IterationStep lam T X₀ aI φI a φ adf acf ψ) (hφ : ∀ z, φ z = φI z.2) :
    ∀ z ∈ slab T, ∀ j, fderiv ℝ (adf j) z es = 0 := by
  rintro ⟨t, x⟩ hz j
  have ht : t ∈ Ioo 0 T := hz.1
  have hB := eq_zero_of_div_curl_eq_zero
    (B := fun k (y : Plane) => fderiv ℝ (adf k) (t, y) es)
    (fun k => (h.hinf_dt_adf ht k).1) (fun k => (h.hinf_dt_adf ht k).2 [])
    (h.div_dt_adf ht) (fun y => by
      rw [h.curl_dt_adf ht y]
      have : chargeField φ = fun w : HPlane => (fun x => (1 - ‖φI x‖ ^ 2) / 2) w.2 := by
        funext w
        simp only [chargeField, hφ]
      rw [this]
      exact fderiv_comp_snd_es (z := (t, y))
        ((h.datum.contDiff_charge h.back).differentiable (by simp) _)) j
  exact congrFun hB x

/-- The electric field of the first iterate, `F̂_{tj} = ℙ^cf (φ · 𝐃φ)_j + ∂_j G`. -/
theorem iterate_electric_first {lam T : ℝ} {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ}
    {φI : Plane → ℂ} {a adf acf : Pot} {φ ψ : HPlane → ℂ}
    (h : IterationStep lam T X₀ aI φI a φ adf acf ψ) (hφ : ∀ z, φ z = φI z.2) :
    ∀ t ∈ Ioo 0 T, ∃ Kdf Kcf : Fin 2 → Plane → ℝ,
      IsHelmholtz 2 (fun j x => fluxK a φ j (t, x)) Kdf Kcf ∧
        ∀ j, (fun x : Plane => curv (dtConn (hat adf acf)) es (ex j) (t, x)) =ᵐ[volume]
          fun x => Kcf j x + fderiv ℝ (gaussI aI φI) x (e j) := by
  intro t ht
  obtain ⟨Kdf, Kcf, hK, hheat⟩ := h.heat_ae t ht
  refine ⟨Kdf, Kcf, hK, fun j => ?_⟩
  filter_upwards [hheat j] with y h1
  rw [h.electric_eq (t, y) ⟨ht, mem_univ y⟩ j,
    iterate_transport_first h hφ (t, y) ⟨ht, mem_univ y⟩ j, h1, zero_add]

/-- Lemma C.5, (C.14): the heat equation for `∂_J Â^cf`. -/
theorem iterate_heat {lam T : ℝ} {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ}
    {a adf acf : Pot} {φ ψ : HPlane → ℂ} (h : IterationStep lam T X₀ aI φI a φ adf acf ψ)
    (J : List (Fin 2)) : ∀ t ∈ Ioo 0 T, ∃ Kdf Kcf : Fin 2 → Plane → ℝ,
      IsHelmholtz 2 (fun j x => iterD ex J (fluxK a φ j) (t, x)) Kdf Kcf ∧
        ∀ j, (fun x : Plane => fderiv ℝ (iterD ex J (acf j)) (t, x) es -
            lap ex (iterD ex J (acf j)) (t, x)) =ᵐ[volume]
          fun x => Kcf j x + iterD e J (fun y => fderiv ℝ (gaussI aI φI) y (e j)) x := by
  intro t ht
  have hΩ := isOpen_slab_picard T
  obtain ⟨Kdf, Kcf, hK, hheat⟩ := h.heat_ae t ht
  set C : Fin 2 → Plane → ℝ := fun j y => h.rem j (t, y) with hC
  set B : Fin 2 → Plane → ℝ := fun j y => fluxK a φ j (t, y) - C j y with hB
  have hCs : ∀ j, ContDiff ℝ ∞ (C j) := fun j => contDiff_slice_slab (h.contDiffOn_rem j) ht
  have hBs : ∀ j, ContDiff ℝ ∞ (B j) := fun j => (h.contDiff_fluxK ht j).sub (hCs j)
  have hCae : ∀ j, C j =ᵐ[volume] Kcf j := fun j => by
    filter_upwards [hheat j] with y hy
    simp only [hC, IterationStep.rem, hy]
    ring
  have hBae : ∀ j, B j =ᵐ[volume] Kdf j := fun j => by
    filter_upwards [hCae j, hK.add j] with y h1 h2
    simp only [hB, h1, h2]
    ring
  have hH : IsHelmholtz 2 (fun j y => fluxK a φ j (t, y)) B C :=
    hK.congr_parts hBae hCae
  have hHJ := hH.iterD (h.hinf_fluxK ht) hBs hCs J
  refine ⟨fun j => iterD e J (B j), fun j => iterD e J (C j), ?_, fun j => ?_⟩
  · have e1 : (fun j (x : Plane) => iterD ex J (fluxK a φ j) (t, x)) =
        fun j => iterD e J fun y => fluxK a φ j (t, y) := by
      funext j x
      exact iterD_slice (h.contDiffOn_fluxK j) ht J x
    rw [e1]
    exact hHJ
  · refine Eventually.of_forall fun x => ?_
    have hz : ((t, x) : HPlane) ∈ slab T := ⟨ht, mem_univ x⟩
    have hg : ContDiffOn ℝ ∞ (fun w : HPlane => fderiv ℝ (gaussI aI φI) w.2 (e j)) (slab T) :=
      ((contDiff_dirD h.contDiff_gaussI (e j)).comp contDiff_snd).contDiffOn
    have h1 : iterD ex J (h.rem j) (t, x) = slabHeat (iterD ex J (acf j)) (t, x) -
        iterD ex J (fun w : HPlane => fderiv ℝ (gaussI aI φI) w.2 (e j)) (t, x) := by
      rw [← iterD_slabHeat_eqOn hΩ (h.contDiffOn_acf j) J hz]
      exact iterD_sub_eqOn hΩ (contDiffOn_slabHeat hΩ (h.contDiffOn_acf j)) hg J hz
    rw [iterD_slice (h.contDiffOn_rem j) ht J x, iterD_slice hg ht J x] at h1
    change slabHeat (iterD ex J (acf j)) (t, x) = _
    change iterD e J (C j) x = slabHeat (iterD ex J (acf j)) (t, x) -
      iterD e J (fun y => fderiv ℝ (gaussI aI φI) y (e j)) x at h1
    linear_combination -h1

/-- Lemma C.5, (C.15): divergence and curl of `∂_J Â^df`. -/
theorem iterate_elliptic {lam T : ℝ} {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ}
    {a adf acf : Pot} {φ ψ : HPlane → ℂ} (h : IterationStep lam T X₀ aI φI a φ adf acf ψ)
    (J : List (Fin 2)) : ∀ z ∈ slab T,
      ∑ j, fderiv ℝ (iterD ex J (adf j)) z (ex j) = 0 ∧
        fderiv ℝ (iterD ex J (adf 1)) z (ex 0) - fderiv ℝ (iterD ex J (adf 0)) z (ex 1) =
          iterD ex J (fun w => chargeField φ w - gaussI aI φI w.2) z := by
  intro z hz
  have hΩ := isOpen_slab_picard T
  have d : ∀ k l : Fin 2, ContDiffOn ℝ ∞ (fun y => fderiv ℝ (adf k) y (ex l)) (slab T) :=
    fun k l => contDiffOn_fderiv_apply hΩ (h.contDiffOn_adf k) (ex l)
  have c : ∀ k l : Fin 2, fderiv ℝ (iterD ex J (adf k)) z (ex l) =
      iterD ex J (fun y => fderiv ℝ (adf k) y (ex l)) z := fun k l =>
    fderiv_iterD_eqOn hΩ (h.contDiffOn_adf k) (ex l) J hz
  constructor
  · have h0 : EqOn (fun y => fderiv ℝ (adf 0) y (ex 0))
        (fun y => (0 : ℝ) - fderiv ℝ (adf 1) y (ex 1)) (slab T) := fun y hy => by
      have := h.div_adf y hy
      simp only
      linear_combination this
    have h1 := iterD_congr (d := ex) hΩ h0 J hz
    rw [iterD_sub_eqOn hΩ contDiffOn_const (d 1 1) J hz] at h1
    have h2 : iterD ex J (fun _ : HPlane => (0 : ℝ)) z = 0 := by
      have := iterD_sub_eqOn hΩ (f := fun _ : HPlane => (0 : ℝ)) (g := fun _ => (0 : ℝ))
        contDiffOn_const contDiffOn_const J hz
      simpa only [sub_self] using this
    rw [Fin.sum_univ_two, c, c, h1]
    simp only [h2]
    ring
  · have h0 : EqOn (fun y => fderiv ℝ (adf 1) y (ex 0) - fderiv ℝ (adf 0) y (ex 1))
        (fun w => chargeField φ w - gaussI aI φI w.2) (slab T) := fun y hy => h.curl_adf y hy
    rw [c, c, ← iterD_congr (d := ex) hΩ h0 J hz]
    exact (iterD_sub_eqOn hΩ (d 1 0) (d 0 1) J hz).symm

section Differences

variable {lam T : ℝ} {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ}
  {a adf acf b bdf bcf : Pot} {φ ψ χ θ : HPlane → ℂ}

/-- Lemma C.10, (C.28): the heat equation for the difference of the curl free parts. -/
theorem diff_heat (h : IterationStep lam T X₀ aI φI a φ adf acf ψ)
    (h' : IterationStep lam T X₀ aI φI b χ bdf bcf θ) :
    ∀ t ∈ Ioo 0 T, ∃ Kdf Kcf : Fin 2 → Plane → ℝ,
      IsHelmholtz 2 (fun j x => fluxK a φ j (t, x) - fluxK b χ j (t, x)) Kdf Kcf ∧
        ∀ j, (fun x : Plane => fderiv ℝ (fun z => acf j z - bcf j z) (t, x) es -
          lap ex (fun z => acf j z - bcf j z) (t, x)) =ᵐ[volume] Kcf j := by
  intro t ht
  obtain ⟨Kdf, Kcf, hK, hheat⟩ := h.heat_ae t ht
  obtain ⟨Kdf', Kcf', hK', hheat'⟩ := h'.heat_ae t ht
  have hs := hK.sub_smul hK' 1
  simp only [one_mul] at hs
  refine ⟨_, _, hs, fun j => ?_⟩
  filter_upwards [hheat j, hheat' j] with x h1 h2
  change slabHeat (fun z => acf j z - bcf j z) (t, x) = _
  rw [slabHeat_sub (isOpen_slab_picard T) (h.contDiffOn_acf j) (h'.contDiffOn_acf j)
    (z := (t, x)) ⟨ht, mem_univ x⟩, h1, h2]
  ring

/-- Lemma C.10, (C.29): the transport equation for the difference of the divergence free parts. -/
theorem diff_transport (h : IterationStep lam T X₀ aI φI a φ adf acf ψ)
    (h' : IterationStep lam T X₀ aI φI b χ bdf bcf θ) (hV : SolvesPrev T a φ)
    (hV' : SolvesPrev T b χ) : ∀ t ∈ Ioo 0 T, ∃ Kcf : Fin 2 → Plane → ℝ,
      IsHelmholtz 2 (fun j x => fluxK a φ j (t, x) - fluxK b χ j (t, x))
        (fun j x => fderiv ℝ (fun z => adf j z - bdf j z) (t, x) es) Kcf := by
  intro t ht
  obtain ⟨Kcf, hK⟩ := h.transport hV t ht
  obtain ⟨Kcf', hK'⟩ := h'.transport hV' t ht
  have hs := hK.sub_smul hK' 1
  simp only [one_mul] at hs
  have e1 : (fun j (x : Plane) => fderiv ℝ (fun z => adf j z - bdf j z) (t, x) es) =
      fun j x => fderiv ℝ (adf j) (t, x) es - fderiv ℝ (bdf j) (t, x) es := by
    funext j x
    have hz : ((t, x) : HPlane) ∈ slab T := ⟨ht, mem_univ x⟩
    rw [fderiv_fun_sub
      (differentiableAt_of_isOpen (isOpen_slab_picard T) (h.contDiffOn_adf j) hz)
      (differentiableAt_of_isOpen (isOpen_slab_picard T) (h'.contDiffOn_adf j) hz)]
    rfl
  exact ⟨_, e1 ▸ hs⟩

end Differences

end Magnetic
