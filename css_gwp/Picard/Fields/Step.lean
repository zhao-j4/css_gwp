module

public import css_gwp.Picard.Algebra
public import css_gwp.Picard.Commutator
public import css_gwp.Picard.Path
public import css_gwp.Picard.Energy
public import css_gwp.Picard.PathHelmholtz.Slice
public import css_gwp.Picard.Fields.Calc
public import css_gwp.Picard.Background

/-!
# Auxiliary facts on one step of the iteration

Smoothness of the two parts of an iterate, the vanishing of `curl Â^cf`, the identity
`curl Â^df = ½(1 - |φ|²) - G`, and the time derivative of `Â^df`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-! ### Slices and functions of `x` only -/

/-- The time slices of a function smooth on the open slab are smooth. -/
theorem contDiff_slice_slab {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T t : ℝ}
    {f : HPlane → F} (hf : ContDiffOn ℝ ∞ f (slab T)) (ht : t ∈ Ioo 0 T) :
    ContDiff ℝ ∞ fun x : Plane => f (t, x) :=
  contDiffOn_univ.1 (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun x _ => ⟨ht, mem_univ x⟩)

/-- On the open slab the derivative of a time slice is the derivative in a spatial direction. -/
theorem fderiv_slice_slab {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T t : ℝ}
    {f : HPlane → F} (hf : ContDiffOn ℝ ∞ f (slab T)) (ht : t ∈ Ioo 0 T) (x : Plane)
    (j : Fin 2) : fderiv ℝ (fun y => f (t, y)) x (e j) = fderiv ℝ f (t, x) (ex j) :=
  fderiv_slice (differentiableAt_of_isOpen (isOpen_slab_picard T) hf
    (z := (t, x)) ⟨ht, mem_univ x⟩) (e j)

/-- A function of `x` alone does not depend on `t`. -/
theorem fderiv_comp_snd_es {g : Plane → ℝ} {z : HPlane} (hg : DifferentiableAt ℝ g z.2) :
    fderiv ℝ (fun w : HPlane => g w.2) z es = 0 := by
  have h := hg.hasFDerivAt.comp z (hasFDerivAt_snd (p := z) (𝕜 := ℝ))
  rw [show (fun w : HPlane => g w.2) = g ∘ Prod.snd from rfl, h.fderiv]
  simp [es]

/-- The spatial derivatives of a function of `x` alone. -/
theorem fderiv_comp_snd_ex {g : Plane → ℝ} {z : HPlane} (hg : DifferentiableAt ℝ g z.2)
    (j : Fin 2) : fderiv ℝ (fun w : HPlane => g w.2) z (ex j) = fderiv ℝ g z.2 (e j) := by
  have h := hg.hasFDerivAt.comp z (hasFDerivAt_snd (p := z) (𝕜 := ℝ))
  rw [show (fun w : HPlane => g w.2) = g ∘ Prod.snd from rfl, h.fderiv]
  rfl

/-- A Helmholtz decomposition may be changed on null sets. -/
theorem IsHelmholtz.congr_parts {p : ℝ≥0∞} {A B C B' C' : Fin 2 → Plane → ℝ}
    (h : IsHelmholtz p A B C) (hB : ∀ j, B' j =ᵐ[volume] B j) (hC : ∀ j, C' j =ᵐ[volume] C j) :
    IsHelmholtz p A B' C' := by
  refine ⟨fun j => (h.memLp_df j).ae_eq (hB j).symm, fun j => (h.memLp_cf j).ae_eq (hC j).symm,
    fun j => ?_, fun ψ hψ hc => ?_, fun ψ hψ hc => ?_⟩
  · filter_upwards [h.add j, hB j, hC j] with x h1 h2 h3
    rw [h1, h2, h3]
  · rw [← h.div_free ψ hψ hc]
    refine integral_congr_ae ?_
    filter_upwards [hB 0, hB 1] with x h0 h1
    rw [h0, h1]
  · rw [← h.curl_free ψ hψ hc]
    refine integral_congr_ae ?_
    filter_upwards [hC 0, hC 1] with x h0 h1
    rw [h0, h1]

/-! ### The data -/

variable {lam T : ℝ} {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ}
  {a adf acf : Pot} {φ ψ : HPlane → ℂ}

/-- The initial potential is smooth. -/
theorem IsAffineDatum.contDiff_a (h : IsAffineDatum X₀ aI φI) (hX₀ : IsBackground X₀)
    (k : Fin 2) : ContDiff ℝ ∞ (aI k) :=
  by simpa only [sub_add_cancel] using (h.a k).1.add (hX₀.smooth_a k)

/-- The initial scalar field is smooth. -/
theorem IsAffineDatum.contDiff_φ (h : IsAffineDatum X₀ aI φI) (hX₀ : IsBackground X₀) :
    ContDiff ℝ ∞ φI := by
  simpa only [sub_add_cancel] using h.φ.1.add hX₀.smooth_φ

/-- The initial charge density is smooth. -/
theorem IsAffineDatum.contDiff_charge (h : IsAffineDatum X₀ aI φI) (hX₀ : IsBackground X₀) :
    ContDiff ℝ ∞ fun x => (1 - ‖φI x‖ ^ 2) / 2 :=
  (contDiff_const.sub ((h.contDiff_φ hX₀).norm_sq ℝ)).div_const _

/-- The data, constant in time, are an affine path. -/
theorem IsAffineDatum.path (h : IsAffineDatum X₀ aI φI) (T : ℝ) :
    IsAffinePath T X₀ (fun k z => aI k z.2) (fun z => φI z.2) :=
  ⟨fun k => hinfPath_space (h.a k), hinfPath_space h.φ⟩

/-- The Gauss tension field of the data belongs to `H^∞`. -/
theorem IsAffineDatum.hinf_gaussI (h : IsAffineDatum X₀ aI φI) (hX₀ : IsBackground X₀) :
    Hinf (gaussI aI φI) := by
  have hf := IsAffinePath.fields one_pos hX₀ (h.path 1)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hw := (hf.2.2.1.sub hf.2.2.2.1).slice one_pos 0 h0
  have e1 : (fun x : Plane => chargeField (fun z => φI z.2) (0, x) -
      (sderiv 0 (fun z : HPlane => aI 1 z.2) (0, x) -
        sderiv 1 (fun z : HPlane => aI 0 z.2) (0, x))) = gaussI aI φI := by
    funext x
    have hc : ∀ (y : Plane) (j : Fin 2), conn aI y (e j) = aI j y := fun y j => by
      fin_cases j <;> simp [conn, e, Fin.sum_univ_two]
    simp only [gaussI, gaussTension, curv, hc, chargeField, sderiv]
  rwa [e1] at hw

/-! ### One step of the iteration -/

namespace IterationStep

variable (h : IterationStep lam T X₀ aI φI a φ adf acf ψ)

include h

/-- The Gauss tension field of the data is smooth. -/
theorem contDiff_gaussI : ContDiff ℝ ∞ (gaussI aI φI) := (h.datum.hinf_gaussI h.back).1

/-- `Â^cf` is smooth on the open slab. -/
theorem contDiffOn_acf (k : Fin 2) : ContDiffOn ℝ ∞ (acf k) (slab T) :=
  (h.path_cf k).1.mono (slab_subset_closed T)

/-- `Â^df` is smooth on the open slab. -/
theorem contDiffOn_adf (k : Fin 2) : ContDiffOn ℝ ∞ (adf k) (slab T) :=
  ((h.contDiffOn_hat k).sub (h.contDiffOn_acf k)).congr fun z _ => by
    simp [Magnetic.hat]

/-- `Â^df` is divergence free. -/
theorem div_adf : ∀ z ∈ slab T,
    fderiv ℝ (adf 0) z (ex 0) + fderiv ℝ (adf 1) z (ex 1) = 0 := by
  intro z hz
  have := h.iterate.div_free z hz
  rwa [sdiv_eq_sum_fderiv (fun k => differentiableAt_of_isOpen (isOpen_slab_picard T)
    (h.contDiffOn_adf k) hz), Fin.sum_univ_two] at this

/-- The heat equation for `Â^cf`. -/
theorem heat_ae : ∀ t ∈ Ioo 0 T, ∃ Kdf Kcf : Fin 2 → Plane → ℝ,
    IsHelmholtz 2 (fun j x => fluxK a φ j (t, x)) Kdf Kcf ∧
      ∀ j, (fun x : Plane => slabHeat (acf j) (t, x)) =ᵐ[volume]
        fun x => Kcf j x + fderiv ℝ (gaussI aI φI) x (e j) :=
  h.iterate.heat

omit h in
/-- `(∂_t - Δ) Â^cf_j - ∂_j G`, the smooth representative of `ℙ^cf K`. -/
@[expose] noncomputable def rem (_h : IterationStep lam T X₀ aI φI a φ adf acf ψ) (j : Fin 2)
    (z : HPlane) : ℝ :=
  slabHeat (acf j) z - fderiv ℝ (gaussI aI φI) z.2 (e j)

/-- `rem` is smooth. -/
theorem contDiffOn_rem (j : Fin 2) : ContDiffOn ℝ ∞ (h.rem j) (slab T) :=
  (contDiffOn_slabHeat (isOpen_slab_picard T) (h.contDiffOn_acf j)).sub
    ((contDiff_dirD h.contDiff_gaussI (e j)).comp contDiff_snd).contDiffOn

private theorem curl_rem {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Plane) :
    fderiv ℝ (fun y => h.rem 1 (t, y)) x (e 0) -
      fderiv ℝ (fun y => h.rem 0 (t, y)) x (e 1) = 0 := by
  obtain ⟨Kdf, Kcf, hK, hheat⟩ := h.heat_ae t ht
  have hae : ∀ j, (fun y => h.rem j (t, y)) =ᵐ[volume] Kcf j := fun j => by
    filter_upwards [hheat j] with y hy
    simp only [rem, hy]
    ring
  have := classical_of_weak (s := -1) (v := e 0) (w := e 1)
    (contDiff_slice_slab (h.contDiffOn_rem 1) ht) (contDiff_slice_slab (h.contDiffOn_rem 0) ht)
    (fun χ hχ hc => by
      refine (integral_congr_ae ?_).trans (hK.curl_free χ hχ hc)
      filter_upwards [hae 0, hae 1] with y h0 h1
      rw [h0, h1]
      ring) x
  linear_combination this

/-- The classical curl of `Â^cf` solves the heat equation. -/
private theorem slabHeat_curl_acf {z : HPlane} (hz : z ∈ slab T) :
    slabHeat (fun w => fderiv ℝ (acf 1) w (ex 0) - fderiv ℝ (acf 0) w (ex 1)) z = 0 := by
  have hΩ := isOpen_slab_picard T
  obtain ⟨t, x⟩ := z
  have ht : t ∈ Ioo 0 T := hz.1
  have hg : ∀ j : Fin 2, ContDiff ℝ ∞ fun y => fderiv ℝ (gaussI aI φI) y (e j) := fun j =>
    contDiff_dirD h.contDiff_gaussI (e j)
  have key : ∀ j l : Fin 2, fderiv ℝ (slabHeat (acf j)) (t, x) (ex l) =
      fderiv ℝ (fun y => h.rem j (t, y)) x (e l) +
        fderiv ℝ (fun y => fderiv ℝ (gaussI aI φI) y (e j)) x (e l) := by
    intro j l
    have e1 : slabHeat (acf j) = fun w => h.rem j w +
        (fun y => fderiv ℝ (gaussI aI φI) y (e j)) w.2 := by
      funext w
      simp only [rem, sub_add_cancel]
    rw [e1, fderiv_fun_add (f := h.rem j)
      (g := fun w : HPlane => fderiv ℝ (gaussI aI φI) w.2 (e j))
      (differentiableAt_of_isOpen hΩ (h.contDiffOn_rem j) hz)
      (((hg j).comp contDiff_snd).differentiable (by simp) _), add_apply,
      fderiv_slice_slab (h.contDiffOn_rem j) ht,
      fderiv_comp_snd_ex ((hg j).differentiable (by simp) _)]
  rw [slabHeat_sub hΩ (contDiffOn_fderiv_apply hΩ (h.contDiffOn_acf 1) (ex 0))
    (contDiffOn_fderiv_apply hΩ (h.contDiffOn_acf 0) (ex 1)) hz,
    ← fderiv_slabHeat hΩ (h.contDiffOn_acf 1) (ex 0) hz,
    ← fderiv_slabHeat hΩ (h.contDiffOn_acf 0) (ex 1) hz, key, key]
  have hc := fderiv_apply_comm (f := gaussI aI φI) (x := x)
    (h.contDiff_gaussI.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) (e 0) (e 1)
  linear_combination h.curl_rem ht x + hc

/-- `Â^cf` is curl free. -/
theorem curl_acf : ∀ z ∈ slab T,
    fderiv ℝ (acf 1) z (ex 0) - fderiv ℝ (acf 0) z (ex 1) = 0 := by
  rintro ⟨t, x⟩ hz
  have ht : t ∈ Ioo 0 T := hz.1
  have hT : 0 < T := ht.1.trans ht.2
  have hΩ := isOpen_slab_picard T
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  set w : HPlane → ℝ := fun z => sderiv 0 (acf 1) z - sderiv 1 (acf 0) z with hw
  have hwP : HinfPath T w :=
    ((h.path_cf 1).sderiv hT 0).sub ((h.path_cf 0).sderiv hT 1)
  have heq : EqOn w (fun w => fderiv ℝ (acf 1) w (ex 0) - fderiv ℝ (acf 0) w (ex 1))
      (slab T) := fun y hy => by
    simp only [hw]
    rw [sderiv_eq (h.path_cf 1).1 0 y hy, sderiv_eq (h.path_cf 0).1 1 y hy]
  have hheat : ∀ z ∈ slab T, fderiv ℝ w z es - lap ex w z = w z - w z := by
    intro y hy
    rw [sub_self]
    refine Eq.trans ?_ (h.slabHeat_curl_acf hy)
    exact slabHeat_congr hΩ heq hy
  have hE := (heat_energy hT hwP (hwP.sub hwP) hheat t (Ioo_subset_Icc_self ht)).1
  have hw0 : ∀ y : Plane, w (0, y) = 0 := by
    intro y
    have hs : ∀ k, ContDiff ℝ ∞ fun x : Plane => acf k (0, x) := fun k =>
      contDiff_slice_closed (h.path_cf k).1 h0
    have := classical_of_weak (s := -1) (v := e 0) (w := e 1) (hs 1) (hs 0)
      (fun χ hχ hc => by
        refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans
          (h.iterate.init_a.curl_free χ hχ hc)
        simp only [Pot.at]
        ring) y
    change fderiv ℝ (fun x => acf 1 (0, x)) y (e 0) -
      fderiv ℝ (fun x => acf 0 (0, x)) y (e 1) = 0
    linear_combination this
  have hz0 : eLpNorm (fun y : Plane => w (t, y)) 2 volume = 0 := by
    refine le_antisymm (hE.trans ?_) zero_le
    simp [hw0]
  have hc : Continuous fun y : Plane => w (t, y) :=
    hwP.continuous_slice (Ioo_subset_Icc_self ht)
  have hae := (eLpNorm_eq_zero_iff two_ne_zero).1 hz0
  have := congrFun ((hc.ae_eq_iff_eq volume continuous_const).1 hae) x
  exact (heq (show ((t, x) : HPlane) ∈ slab T from hz)).symm.trans this

/-- `curl Â^df = ½(1 - |φ|²) - G`. -/
theorem curl_adf : ∀ z ∈ slab T,
    fderiv ℝ (adf 1) z (ex 0) - fderiv ℝ (adf 0) z (ex 1) =
      chargeField φ z - gaussI aI φI z.2 := by
  rintro ⟨t, x⟩ hz
  have ht : t ∈ Ioo 0 T := hz.1
  have hT : 0 < T := ht.1.trans ht.2
  have hΩ := isOpen_slab_picard T
  have htI := Ioo_subset_Icc_self ht
  set c : HPlane → ℝ := fun w => fderiv ℝ (adf 1) w (ex 0) - fderiv ℝ (adf 0) w (ex 1) with hc
  set q : HPlane → ℝ := fun w => chargeField φ w - gaussI aI φI w.2 with hq
  have hcs : ContDiffOn ℝ ∞ c (slab T) :=
    (contDiffOn_fderiv_apply hΩ (h.contDiffOn_adf 1) (ex 0)).sub
      (contDiffOn_fderiv_apply hΩ (h.contDiffOn_adf 0) (ex 1))
  have hqs : ContDiffOn ℝ ∞ q (slab T) := by
    have h1 : ContDiffOn ℝ ∞ (chargeField φ) (slab T) :=
      (contDiffOn_const.sub ((contDiff_norm_sq ℝ).comp_contDiffOn
        (h.path.contDiffOn_φ h.back))).div_const _
    exact h1.sub (h.contDiff_gaussI.comp contDiff_snd).contDiffOn
  have hgrad : ∀ y : HPlane, y ∈ slab T → ∀ l : Fin 2,
      fderiv ℝ c y (ex l) = fderiv ℝ q y (ex l) := by
    intro y hy
    have hlap := fun j => lap_eq_grad_div_add_rot_curl hΩ h.contDiffOn_adf hy j
    have hdiv : ∀ v, fderiv ℝ (fun y => fderiv ℝ (adf 0) y (ex 0) +
        fderiv ℝ (adf 1) y (ex 1)) y v = 0 := fun v => by
      have : (fun y => fderiv ℝ (adf 0) y (ex 0) + fderiv ℝ (adf 1) y (ex 1)) =ᶠ[𝓝 y]
          fun _ => (0 : ℝ) := Filter.eventually_of_mem (hΩ.mem_nhds hy) h.div_adf
      rw [this.fderiv_eq]
      simp
    have hell : ∀ j, lap ex (adf j) y = ∑ l, eps l j * fderiv ℝ q y (ex l) := fun j =>
      h.iterate.elliptic y hy j
    have h0 := (hlap 0).symm.trans (hell 0)
    have h1 := (hlap 1).symm.trans (hell 1)
    rw [hdiv, Fin.sum_univ_two, Fin.sum_univ_two] at h0 h1
    simp [eps] at h0 h1
    intro l
    fin_cases l
    · exact h1
    · exact h0
  set u : Plane → ℝ := fun y => c (t, y) - q (t, y) with hu
  have hus : ContDiff ℝ ∞ u := (contDiff_slice_slab hcs ht).sub (contDiff_slice_slab hqs ht)
  have hu2 : MemLp u 2 volume := by
    have F := IsAffinePath.fields hT h.back h.path
    have F' := IsAffinePath.fields hT h.back h.path_hat
    have h1 := ((F'.2.2.2.1.slice hT t htI).2 [])
    have h2 := ((F.2.2.1.slice hT t htI).2 [])
    have h3 := (h.datum.hinf_gaussI h.back).2 []
    refine (h1.sub (h2.sub h3)).ae_eq (Eventually.of_forall fun y => ?_)
    have hy : ((t, y) : HPlane) ∈ slab T := ⟨ht, mem_univ y⟩
    have d : ∀ k, DifferentiableAt ℝ (adf k) (t, y) ∧ DifferentiableAt ℝ (acf k) (t, y) :=
      fun k => ⟨differentiableAt_of_isOpen hΩ (h.contDiffOn_adf k) hy,
        differentiableAt_of_isOpen hΩ (h.contDiffOn_acf k) hy⟩
    have e1 : ∀ k l : Fin 2, sderiv l (Magnetic.hat adf acf k) (t, y) =
        fderiv ℝ (adf k) (t, y) (ex l) + fderiv ℝ (acf k) (t, y) (ex l) := fun k l => by
      change fderiv ℝ (fun x => Magnetic.hat adf acf k (t, x)) y (e l) = _
      rw [fderiv_slice_slab (h.contDiffOn_hat k) ht]
      change fderiv ℝ (fun w => adf k w + acf k w) (t, y) (ex l) = _
      rw [fderiv_fun_add (d k).1 (d k).2]
      rfl
    have h4 := h.curl_acf (t, y) hy
    change (sderiv 0 (Magnetic.hat adf acf 1) (t, y) -
      sderiv 1 (Magnetic.hat adf acf 0) (t, y)) -
        (chargeField φ (t, y) - gaussI aI φI y) = c (t, y) - q (t, y)
    rw [e1, e1]
    simp only [hc, hq]
    linear_combination h4
  have hzero : u = 0 := by
    refine eq_zero_of_fderiv_e_eq_zero (hus.differentiable (by simp)) hu2 fun y j => ?_
    have hy : ((t, y) : HPlane) ∈ slab T := ⟨ht, mem_univ y⟩
    rw [hu, fderiv_fun_sub ((contDiff_slice_slab hcs ht).differentiable (by simp) _)
      ((contDiff_slice_slab hqs ht).differentiable (by simp) _), sub_apply,
      fderiv_slice_slab hcs ht, fderiv_slice_slab hqs ht, hgrad _ hy, sub_self]
  exact sub_eq_zero.1 (congrFun hzero x)

/-- The electric field in terms of the two parts: `F̂_{tj} = ∂_t Â^df_j + (∂_t - Δ) Â^cf_j`. -/
theorem electric_eq : ∀ z ∈ slab T, ∀ j : Fin 2,
    curv (dtConn (Magnetic.hat adf acf)) es (ex j) z =
      fderiv ℝ (adf j) z es + slabHeat (acf j) z := by
  intro z hz j
  have hΩ := isOpen_slab_picard T
  have d : ∀ k, DifferentiableAt ℝ (adf k) z ∧ DifferentiableAt ℝ (acf k) z := fun k =>
    ⟨differentiableAt_of_isOpen hΩ (h.contDiffOn_adf k) hz,
      differentiableAt_of_isOpen hΩ (h.contDiffOn_acf k) hz⟩
  have hs : (fun y => sdiv (Magnetic.hat adf acf) y) =ᶠ[𝓝 z]
      fun y => fderiv ℝ (acf 0) y (ex 0) + fderiv ℝ (acf 1) y (ex 1) := by
    refine Filter.eventually_of_mem (hΩ.mem_nhds hz) fun y hy => ?_
    have dy : ∀ k, DifferentiableAt ℝ (adf k) y ∧ DifferentiableAt ℝ (acf k) y := fun k =>
      ⟨differentiableAt_of_isOpen hΩ (h.contDiffOn_adf k) hy,
        differentiableAt_of_isOpen hΩ (h.contDiffOn_acf k) hy⟩
    have e1 : ∀ k : Fin 2, fderiv ℝ (Magnetic.hat adf acf k) y (ex k) =
        fderiv ℝ (adf k) y (ex k) + fderiv ℝ (acf k) y (ex k) := fun k => by
      change fderiv ℝ (fun w => adf k w + acf k w) y (ex k) = _
      rw [fderiv_fun_add (dy k).1 (dy k).2]
      rfl
    have := h.div_adf y hy
    change sdiv (Magnetic.hat adf acf) y =
      fderiv ℝ (acf 0) y (ex 0) + fderiv ℝ (acf 1) y (ex 1)
    rw [sdiv_eq_sum_fderiv (a := Magnetic.hat adf acf)
      (fun k => (dy k).1.add (dy k).2), Fin.sum_univ_two, e1, e1]
    linear_combination this
  have hcurl : ∀ v, fderiv ℝ (fun y => fderiv ℝ (acf 1) y (ex 0) -
      fderiv ℝ (acf 0) y (ex 1)) z v = 0 := fun v => by
    have : (fun y => fderiv ℝ (acf 1) y (ex 0) - fderiv ℝ (acf 0) y (ex 1)) =ᶠ[𝓝 z]
        fun _ => (0 : ℝ) := Filter.eventually_of_mem (hΩ.mem_nhds hz) h.curl_acf
    rw [this.fderiv_eq]
    simp
  have hlap := lap_eq_grad_div_add_rot_curl hΩ h.contDiffOn_acf hz j
  simp only [hcurl, mul_zero, Finset.sum_const_zero, add_zero] at hlap
  have e2 : (fun y => dtConn (Magnetic.hat adf acf) y (ex j)) = fun y => adf j y + acf j y := by
    funext y
    exact dtConn_ex _ _ _
  have e3 : (fun y => dtConn (Magnetic.hat adf acf) y es) =
      fun y => sdiv (Magnetic.hat adf acf) y := by
    funext y
    exact dtConn_es _ _
  unfold curv slabHeat
  rw [e2, e3, hs.fderiv_eq, fderiv_fun_add (d j).1 (d j).2, add_apply, hlap]
  ring

/-- The electric field is smooth on the time slices. -/
theorem contDiff_electric {t : ℝ} (ht : t ∈ Ioo 0 T) (j : Fin 2) :
    ContDiff ℝ ∞ fun x : Plane => curv (dtConn (Magnetic.hat adf acf)) es (ex j) (t, x) := by
  have hΩ := isOpen_slab_picard T
  have h1 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (adf j) z es + slabHeat (acf j) z) (slab T) :=
    (contDiffOn_fderiv_apply hΩ (h.contDiffOn_adf j) es).add
      (contDiffOn_slabHeat hΩ (h.contDiffOn_acf j))
  exact contDiff_slice_slab (h1.congr fun z hz => h.electric_eq z hz j) ht

/-- The flux `K` is smooth on the open slab. -/
theorem contDiffOn_fluxK (j : Fin 2) : ContDiffOn ℝ ∞ (fluxK a φ j) (slab T) := by
  have hT : ∀ z ∈ slab T, 0 < T := fun z hz => hz.1.1.trans hz.1.2
  by_cases h0 : 0 < T
  · obtain ⟨K, hK, he⟩ := (IsAffinePath.fields h0 h.back h.path).2.2.2.2.2.2.1 j
    exact (hK.1.mono (slab_subset_closed T)).congr he
  · intro z hz
    exact absurd (hT z hz) h0

/-- The flux `K` is smooth on the time slices. -/
theorem contDiff_fluxK {t : ℝ} (ht : t ∈ Ioo 0 T) (j : Fin 2) :
    ContDiff ℝ ∞ fun x : Plane => fluxK a φ j (t, x) :=
  contDiff_slice_slab (h.contDiffOn_fluxK j) ht

/-- The slices of the flux `K` belong to `H^∞`. -/
theorem hinf_fluxK {t : ℝ} (ht : t ∈ Ioo 0 T) (j : Fin 2) :
    Hinf fun x : Plane => fluxK a φ j (t, x) := by
  have hT : 0 < T := ht.1.trans ht.2
  obtain ⟨K, hK, he⟩ := (IsAffinePath.fields hT h.back h.path).2.2.2.2.2.2.1 j
  have := hK.slice hT t (Ioo_subset_Icc_self ht)
  have e1 : (fun x : Plane => fluxK a φ j (t, x)) = fun x => K (t, x) :=
    funext fun x => he (t, x) ⟨ht, mem_univ x⟩
  rwa [e1]

/-- The slices of `∂_t Â^df` belong to `H^∞`. -/
theorem hinf_dt_adf {t : ℝ} (ht : t ∈ Ioo 0 T) (j : Fin 2) :
    Hinf fun x : Plane => fderiv ℝ (adf j) (t, x) es := by
  have hT : 0 < T := ht.1.trans ht.2
  have hΩ := isOpen_slab_picard T
  set v : HPlane → ℝ := fun z => (Magnetic.hat adf acf j z - X₀.a j z.2) - acf j z with hv
  have hvP : HinfPath T v := (h.path_hat.a j).sub (h.path_cf j)
  have := (hvP.tderiv hT).slice hT t (Ioo_subset_Icc_self ht)
  have e1 : (fun x : Plane => tderiv T v (t, x)) =
      fun x => fderiv ℝ (adf j) (t, x) es := by
    funext x
    have hz : ((t, x) : HPlane) ∈ slab T := ⟨ht, mem_univ x⟩
    have e2 : v = fun z => adf j z - X₀.a j z.2 := by
      funext z
      simp only [hv, Magnetic.hat]
      ring
    have hX : DifferentiableAt ℝ (X₀.a j) x := (h.back.smooth_a j).differentiable (by simp) _
    rw [tderiv_eq hvP.1 (t, x) hz, e2,
      fderiv_fun_sub (g := fun w : HPlane => X₀.a j w.2)
        (differentiableAt_of_isOpen hΩ (h.contDiffOn_adf j) hz)
        (hX.comp ((t, x) : HPlane) differentiableAt_snd), sub_apply,
      fderiv_comp_snd_es (z := (t, x)) hX, sub_zero]
  rwa [e1] at this

private theorem contDiffOn_es_adf (k : Fin 2) :
    ContDiffOn ℝ ∞ (fun w => fderiv ℝ (adf k) w es) (slab T) :=
  contDiffOn_fderiv_apply (isOpen_slab_picard T) (h.contDiffOn_adf k) es

private theorem fderiv_slice_dt_adf {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Plane) (k l : Fin 2) :
    fderiv ℝ (fun y => fderiv ℝ (adf k) (t, y) es) x (e l) =
      fderiv ℝ (fun w => fderiv ℝ (adf k) w (ex l)) (t, x) es := by
  rw [fderiv_slice_slab (f := fun w => fderiv ℝ (adf k) w es) (h.contDiffOn_es_adf k) ht,
    fderiv_comm_of_isOpen (isOpen_slab_picard T) (h.contDiffOn_adf k)
      (z := (t, x)) ⟨ht, mem_univ x⟩]

/-- `∂_t Â^df` is divergence free. -/
theorem div_dt_adf {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Plane) :
    fderiv ℝ (fun y => fderiv ℝ (adf 0) (t, y) es) x (e 0) +
      fderiv ℝ (fun y => fderiv ℝ (adf 1) (t, y) es) x (e 1) = 0 := by
  have hΩ := isOpen_slab_picard T
  have hz : ((t, x) : HPlane) ∈ slab T := ⟨ht, mem_univ x⟩
  have d : ∀ k : Fin 2, DifferentiableAt ℝ (fun w => fderiv ℝ (adf k) w (ex k)) (t, x) :=
    fun k => differentiableAt_of_isOpen hΩ
      (contDiffOn_fderiv_apply hΩ (h.contDiffOn_adf k) (ex k)) hz
  have h0 : (fun w => fderiv ℝ (adf 0) w (ex 0) + fderiv ℝ (adf 1) w (ex 1)) =ᶠ[𝓝 (t, x)]
      fun _ => (0 : ℝ) := Filter.eventually_of_mem (hΩ.mem_nhds hz) h.div_adf
  have h1 := congrArg (fun L : HPlane →L[ℝ] ℝ => L es) h0.fderiv_eq
  simp only [fderiv_fun_add (d 0) (d 1), add_apply] at h1
  rw [h.fderiv_slice_dt_adf ht, h.fderiv_slice_dt_adf ht, h1]
  simp

/-- `curl ∂_t Â^df = ∂_t ½(1 - |φ|²)`. -/
theorem curl_dt_adf {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Plane) :
    fderiv ℝ (fun y => fderiv ℝ (adf 1) (t, y) es) x (e 0) -
      fderiv ℝ (fun y => fderiv ℝ (adf 0) (t, y) es) x (e 1) =
        fderiv ℝ (chargeField φ) (t, x) es := by
  have hΩ := isOpen_slab_picard T
  have hz : ((t, x) : HPlane) ∈ slab T := ⟨ht, mem_univ x⟩
  have d : ∀ k l : Fin 2, DifferentiableAt ℝ (fun w => fderiv ℝ (adf k) w (ex l)) (t, x) :=
    fun k l => differentiableAt_of_isOpen hΩ
      (contDiffOn_fderiv_apply hΩ (h.contDiffOn_adf k) (ex l)) hz
  have h0 : (fun w => fderiv ℝ (adf 1) w (ex 0) - fderiv ℝ (adf 0) w (ex 1)) =ᶠ[𝓝 (t, x)]
      fun w => chargeField φ w - gaussI aI φI w.2 :=
    Filter.eventually_of_mem (hΩ.mem_nhds hz) h.curl_adf
  have h1 := congrArg (fun L : HPlane →L[ℝ] ℝ => L es) h0.fderiv_eq
  have hc : DifferentiableAt ℝ (chargeField φ) (t, x) :=
    differentiableAt_half_one_sub_normSq
      (differentiableAt_of_isOpen hΩ (h.path.contDiffOn_φ h.back) hz)
  have hG : DifferentiableAt ℝ (gaussI aI φI) x := h.contDiff_gaussI.differentiable (by simp) _
  have hG' : DifferentiableAt ℝ (fun w : HPlane => gaussI aI φI w.2) (t, x) :=
    hG.comp ((t, x) : HPlane) differentiableAt_snd
  simp only [fderiv_fun_sub (d 1 0) (d 0 1), fderiv_fun_sub hc hG', sub_apply,
    fderiv_comp_snd_es (z := (t, x)) hG, sub_zero] at h1
  rw [h.fderiv_slice_dt_adf ht, h.fderiv_slice_dt_adf ht, h1]

/-- `∂_t Â^df = ℙ^df K`. -/
theorem transport (hV : SolvesPrev T a φ) : ∀ t ∈ Ioo 0 T, ∃ Kcf : Fin 2 → Plane → ℝ,
    IsHelmholtz 2 (fun j x => fluxK a φ j (t, x))
      (fun j x => fderiv ℝ (adf j) (t, x) es) Kcf := by
  intro t ht
  have hΩ := isOpen_slab_picard T
  have ha := h.path.contDiffOn_a h.back
  have hφ := h.path.contDiffOn_φ h.back
  set B : Fin 2 → Plane → ℝ := fun j x => fderiv ℝ (adf j) (t, x) es with hB
  set K : Fin 2 → Plane → ℝ := fun j x => fluxK a φ j (t, x) with hK
  have hBH : ∀ j, Hinf (B j) := fun j => h.hinf_dt_adf ht j
  have hKH : ∀ j, Hinf (K j) := fun j => h.hinf_fluxK ht j
  have hCs : ∀ j, ContDiff ℝ ∞ fun x => K j x - B j x := fun j => (hKH j).1.sub (hBH j).1
  -- the current and the charge
  have hA2 : ContDiffOn ℝ ∞ (spConn a) (slab T) := contDiffOn_spConn ha
  have hρ : ContDiffOn ℝ ∞ (chargeField φ) (slab T) :=
    (contDiffOn_const.sub ((contDiff_norm_sq ℝ).comp_contDiffOn hφ)).div_const _
  set cur : Fin 2 → HPlane → ℝ := fun k => current (spConn a) φ (ex k) with hcur
  have hcs : ∀ k, ContDiffOn ℝ ∞ (cur k) (slab T) := by
    intro k
    have h1 : ContDiffOn ℝ ∞ (covD (spConn a) (ex k) φ) (slab T) := by
      have e1 : covD (spConn a) (ex k) φ =
          fun z => fderiv ℝ φ z (ex k) - Complex.I * (a k z : ℂ) * φ z := by
        funext z
        rw [covD_apply, spConn_ex]
      rw [e1]
      exact (contDiffOn_fderiv_apply hΩ hφ (ex k)).sub
        ((contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (ha k))).mul hφ)
    exact Complex.imCLM.contDiff.comp_contDiffOn
      ((Complex.conjCLE.contDiff.comp_contDiffOn hφ).mul h1)
  have hflux : ∀ j : Fin 2, ∀ z ∈ slab T, fluxK a φ j z =
      -(∑ k, eps j k * cur k z) - fderiv ℝ (chargeField φ) z (ex j) := by
    intro j z hz
    have hm : moment a φ j z = -fderiv ℝ (chargeField φ) z (ex j) := by
      rw [show chargeField φ = fun y => (1 - ‖φ y‖ ^ 2) / 2 from rfl,
        fderiv_half_one_sub_normSq (spConn a) (differentiableAt_of_isOpen hΩ hφ hz), neg_neg]
      rfl
    rw [fluxK, hm, ← sub_eq_add_neg]
  have hz : ∀ x : Plane, ((t, x) : HPlane) ∈ slab T := fun x => ⟨ht, mem_univ x⟩
  have hdivJ : ∀ x : Plane, fderiv ℝ (chargeField φ) (t, x) es =
      fderiv ℝ (cur 0) (t, x) (ex 0) + fderiv ℝ (cur 1) (t, x) (ex 1) := by
    intro x
    obtain ⟨V, hVeq⟩ := hV
    have h1 : schrOp a (fun w => V w - sdiv a w) φ (t, x) = 0 := by
      rw [schrOp, ← hVeq (t, x) (hz x), add_sub_cancel]
    rw [transport_charge_schrOp hΩ ha hφ (hz x) h1, Fin.sum_univ_two]
  have hcurlK : ∀ x : Plane, fderiv ℝ (K 1) x (e 0) - fderiv ℝ (K 0) x (e 1) =
      fderiv ℝ (cur 0) (t, x) (ex 0) + fderiv ℝ (cur 1) (t, x) (ex 1) := by
    intro x
    have dρ : ∀ j : Fin 2, DifferentiableAt ℝ
        (fun z => fderiv ℝ (chargeField φ) z (ex j)) (t, x) := fun j =>
      differentiableAt_of_isOpen hΩ (contDiffOn_fderiv_apply hΩ hρ (ex j)) (hz x)
    have dc : ∀ k, DifferentiableAt ℝ (cur k) (t, x) := fun k =>
      differentiableAt_of_isOpen hΩ (hcs k) (hz x)
    have e0 : fluxK a φ 0 =ᶠ[𝓝 (t, x)]
        fun z => -cur 1 z - fderiv ℝ (chargeField φ) z (ex 0) := by
      refine Filter.eventually_of_mem (hΩ.mem_nhds (hz x)) fun z hzz => ?_
      rw [hflux 0 z hzz, Fin.sum_univ_two]
      simp [eps]
    have e1 : fluxK a φ 1 =ᶠ[𝓝 (t, x)]
        fun z => cur 0 z - fderiv ℝ (chargeField φ) z (ex 1) := by
      refine Filter.eventually_of_mem (hΩ.mem_nhds (hz x)) fun z hzz => ?_
      rw [hflux 1 z hzz, Fin.sum_univ_two]
      simp [eps]
    simp only [hK]
    rw [fderiv_slice_slab (h.contDiffOn_fluxK 1) ht, fderiv_slice_slab (h.contDiffOn_fluxK 0) ht,
      e0.fderiv_eq, e1.fderiv_eq, fderiv_fun_sub (dc 0) (dρ 1),
      fderiv_fun_sub (f := fun z => -cur 1 z) (dc 1).fun_neg (dρ 0), fderiv_fun_neg,
      sub_apply, sub_apply, neg_apply,
      fderiv_comm_of_isOpen hΩ hρ (hz x) (ex 0) (ex 1)]
    ring
  refine ⟨fun j x => K j x - B j x, fun j => (hBH j).2 [], fun j => ?_, fun j => ?_,
    fun χ hχ hc => ?_, fun χ hχ hc => ?_⟩
  · exact ((hKH j).2 []).sub ((hBH j).2 [])
  · exact Eventually.of_forall fun x => (add_sub_cancel _ _).symm
  · simpa only [one_mul] using weak_of_classical (s := 1) (hBH 0).1 (hBH 1).1 (v := e 0) (w := e 1)
      (fun x => by simpa only [one_mul] using h.div_dt_adf ht x) hχ hc
  · have := weak_of_classical (s := -1) (hCs 1) (hCs 0) (v := e 0) (w := e 1) (fun x => by
      have d : ∀ k, DifferentiableAt ℝ (K k) x ∧ DifferentiableAt ℝ (B k) x := fun k =>
        ⟨(hKH k).1.differentiable (by simp) _, (hBH k).1.differentiable (by simp) _⟩
      rw [fderiv_fun_sub (d 1).1 (d 1).2, fderiv_fun_sub (d 0).1 (d 0).2, sub_apply,
        sub_apply]
      have h1 := hcurlK x
      have h2 := h.curl_dt_adf ht x
      have h3 := hdivJ x
      simp only [hB] at h2 ⊢
      linear_combination h1 - h2 - h3) hχ hc
    simpa only [neg_one_mul, ← sub_eq_add_neg] using this

end IterationStep

end Magnetic
