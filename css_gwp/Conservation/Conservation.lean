module

public import css_gwp.Conservation.Conservation.Bounds
public import css_gwp.Conservation.EnergyFlux
public import css_gwp.Conservation.FluxIntegral
public import css_gwp.Conservation.Continuity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Conservation of the Gauss tension field and of the energy (Appendix A)

For a smooth solution of the Chern–Simons–Schrödinger equation on `[0, T] × ℝ²` the Gauss tension
field and the abelian Higgs energy do not depend on time.

## Main statements

* `IsSmoothSolution.gauss_eq` (A.3, integrated), `energy_conservation` (A.5).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {lam T : ℝ} {A : HConn} {φ : HPlane → ℂ} {X : ℝ → FEConfig}

/-! ### The Gauss tension field -/

/-- (A.3), integrated: the Gauss tension field of a smooth solution does not depend on `t`. -/
theorem IsSmoothSolution.gauss_eq {lam T : ℝ} {A : HConn} {φ : HPlane → ℂ} {X : ℝ → FEConfig}
    (h : IsSmoothSolution lam T A φ X) : ∀ t ∈ Icc 0 T, (X t).G =ᵐ[volume] (X 0).G := by
  intro t ht
  rcases (ht.1.trans ht.2).eq_or_lt with hT | hT
  · have : t = 0 := le_antisymm (ht.2.trans hT.ge) ht.1
    rw [this]
  have hK : slab T ⊆ Icc 0 T ×ˢ univ := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hA := h.smooth_A.mono hK
  have hφ := h.smooth_φ.mono hK
  have hopen : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have h1A : ContDiffOn ℝ 1 A (Icc 0 T ×ˢ univ) := h.smooth_A.of_le (WithTop.coe_le_coe.2 le_top)
  -- at interior times the Gauss tension field of the slice is the classical one
  have hslice : ∀ s ∈ Ioo 0 T, (X s).G =ᵐ[volume] fun x => gaussField A φ (s, x) := by
    intro s hs
    have hsc := Ioo_subset_Icc_self hs
    filter_upwards [FEConfig.ae_eq_F_slice h1A hsc (h.slice_a s hsc)] with x hx
    have hz : slab T ∈ 𝓝 ((s, x) : HPlane) := hopen.mem_nhds ⟨hs, mem_univ x⟩
    rw [FEConfig.G, gaussField, gaussTension, gaussTension, hx, h.slice_φ s hsc,
      curv_sliceA_eq_magField ((hA.contDiffAt hz).differentiableAt (by simp))]
  have hsm : ContDiffOn ℝ 1 (gaussField A φ) (slab T) := by
    have hF : ContDiffOn ℝ 1 (magField A) (slab T) := fun z hz' =>
      (contDiffAt_curv (m := 2) ((hA.contDiffAt (hopen.mem_nhds hz')).of_le
        (WithTop.coe_le_coe.2 le_top)) (by norm_num) _ _).contDiffWithinAt
    exact ((contDiffOn_const.sub
      ((hφ.of_le (WithTop.coe_le_coe.2 le_top)).norm_sq ℝ)).div_const 2).sub hF
  have hconst : ∀ (x : Plane), ∀ r ∈ Ioo 0 T, ∀ s ∈ Ioo 0 T,
      gaussField A φ (r, x) = gaussField A φ (s, x) := by
    intro x r hr s hs
    have hd : ∀ τ ∈ Ioo 0 T, HasDerivAt (fun τ => gaussField A φ (τ, x)) 0 τ := by
      intro τ hτ
      have hz : slab T ∈ 𝓝 ((τ, x) : HPlane) := hopen.mem_nhds ⟨hτ, mem_univ x⟩
      have h2 : HasDerivAt (fun τ : ℝ => ((τ, x) : HPlane)) es τ :=
        (hasDerivAt_id τ).prodMk (hasDerivAt_const τ x)
      have h3 := ((hsm.contDiffAt hz).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt τ h2
      rwa [transport_gauss hopen (hA.of_le (WithTop.coe_le_coe.2 le_top))
        (hφ.of_le (WithTop.coe_le_coe.2 le_top)) h.eq (τ, x) ⟨hτ, mem_univ x⟩] at h3
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun τ hτ => (hd τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ => (hd τ hτ).deriv) hr hs
  have hmid : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  have key : ∀ t ∈ Icc 0 T, (X t).G =ᵐ[volume] (X (T / 2)).G := by
    intro t ht
    have hcl : t ∈ closure (Ioo 0 T) := by rwa [closure_Ioo hT.ne]
    have : (𝓝[Ioo 0 T] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hlim : Tendsto (fun s => eLpNorm ((X s).G - (X t).G) 2 volume) (𝓝[Ioo 0 T] t) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((h.continuous t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self))
        (fun _ => zero_le) fun s =>
          le_self_add.trans ((le_add_self.trans le_self_add).trans le_self_add)
    have hev : (fun s => eLpNorm ((X s).G - (X t).G) 2 volume) =ᶠ[𝓝[Ioo 0 T] t]
        fun _ => eLpNorm ((X (T / 2)).G - (X t).G) 2 volume := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      refine eLpNorm_congr_ae (EventuallyEq.sub ?_ EventuallyEq.rfl)
      filter_upwards [hslice s hs, hslice _ hmid] with x hx hy
      rw [hx, hy, hconst x s hs _ hmid]
    have h0 : eLpNorm ((X (T / 2)).G - (X t).G) 2 volume = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hlim
    rw [eLpNorm_eq_zero_iff two_ne_zero] at h0
    filter_upwards [h0] with x hx
    exact (sub_eq_zero.1 hx).symm
  exact (key t ht).trans (key 0 ⟨le_rfl, hT.le⟩).symm

/-! ### The energy -/

theorem eLpNorm_two_sq_eq_ofReal {F : Type*} [NormedAddCommGroup F] {u : Plane → F}
    (hu : MemLp u 2 volume) : eLpNorm u 2 volume ^ 2 = ENNReal.ofReal (∫ x, ‖u x‖ ^ 2) := by
  have h0 : 0 ≤ ∫ x, ‖u x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  rw [hu.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← ENNReal.ofReal_pow (Real.rpow_nonneg h0 _), ← Real.rpow_two, ← Real.rpow_mul h0,
    inv_mul_cancel₀ two_ne_zero, Real.rpow_one]

/-- (A.5). -/
theorem energy_conservation {lam T : ℝ} (hlam : 0 ≤ lam) {A : HConn} {φ : HPlane → ℂ}
    {X : ℝ → FEConfig} (h : IsSmoothSolution lam T A φ X) :
    ∀ t ∈ Icc 0 T, (X t).higgsEnergy lam = (X 0).higgsEnergy lam := by
  intro t ht
  rcases (ht.1.trans ht.2).eq_or_lt with hT | hT
  · have : t = 0 := le_antisymm (ht.2.trans hT.ge) ht.1
    rw [this]
  have hK : slab T ⊆ Icc 0 T ×ˢ univ := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hA := h.smooth_A.mono hK
  have hφ := h.smooth_φ.mono hK
  have hopen : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have h1A : ContDiffOn ℝ 1 A (Icc 0 T ×ˢ univ) := h.smooth_A.of_le (WithTop.coe_le_coe.2 le_top)
  have h1φ : ContDiffOn ℝ 1 φ (Icc 0 T ×ˢ univ) := h.smooth_φ.of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨M, hM, hb⟩ := h.exists_bounds
  have hAz : ∀ z ∈ slab T, ContDiffAt ℝ 3 A z := fun z hz =>
    (hA.contDiffAt (hopen.mem_nhds hz)).of_le (WithTop.coe_le_coe.2 le_top)
  have hφz : ∀ z ∈ slab T, ContDiffAt ℝ 3 φ z := fun z hz =>
    (hφ.contDiffAt (hopen.mem_nhds hz)).of_le (WithTop.coe_le_coe.2 le_top)
  have hD : ∀ v, ContDiffOn ℝ 1 (covD A v φ) (slab T) := fun v z hz =>
    (contDiffAt_covD (m := 2) ((hAz z hz).of_le (by norm_num))
      ((hφz z hz).of_le (by norm_num)) (by norm_num) v).contDiffWithinAt
  have hE : ∀ v w, ContDiffOn ℝ 1 (curv A v w) (slab T) := fun v w z hz =>
    (contDiffAt_curv (m := 2) ((hAz z hz).of_le (by norm_num)) (by norm_num) v w).contDiffWithinAt
  have hF : ContDiffOn ℝ 1 (magField A) (slab T) := hE _ _
  have hφ1 : ContDiffOn ℝ 1 φ (slab T) := hφ.of_le (WithTop.coe_le_coe.2 le_top)
  set f : HPlane → ℝ := energyDensity lam A ex φ with hf
  set g : Fin 2 → HPlane → ℝ := fun k z => (conj (covD A es φ z) * covD A (ex k) φ z).re -
    ∑ j, eps j k * (curv A es (ex j) z * magField A z) with hg
  have hfe : f = fun z => (‖covD A (ex 0) φ z‖ ^ 2 + ‖covD A (ex 1) φ z‖ ^ 2 +
      magField A z ^ 2 + lam / 4 * (1 - ‖φ z‖ ^ 2) ^ 2) / 2 := by
    funext z
    rw [hf, energyDensity, Fin.sum_univ_two]
    rfl
  have hf1 : ContDiffOn ℝ 1 f (slab T) := by
    rw [hfe]
    exact (((((hD _).norm_sq ℝ).add ((hD _).norm_sq ℝ)).add (hF.pow 2)).add
      (contDiffOn_const.mul ((contDiffOn_const.sub (hφ1.norm_sq ℝ)).pow 2))).div_const 2
  have hre : ∀ k : Fin 2, ContDiffOn ℝ 1
      (fun z => (conj (covD A es φ z) * covD A (ex k) φ z).re) (slab T) := fun k =>
    Complex.reCLM.contDiff.comp_contDiffOn
      ((Complex.conjCLE.contDiff.comp_contDiffOn (hD es)).mul (hD (ex k)))
  have hEF : ∀ j k : Fin 2, ContDiffOn ℝ 1
      (fun z => eps j k * (curv A es (ex j) z * magField A z)) (slab T) := fun j k =>
    contDiffOn_const.mul ((hE _ _).mul hF)
  have hg1 : ∀ k, ContDiffOn ℝ 1 (g k) (slab T) := fun k =>
    (hre k).sub (ContDiffOn.sum fun j _ => hEF j k)
  have heq : ∀ z ∈ slab T, fderiv ℝ f z es = ∑ k, fderiv ℝ (g k) z (ex k) := by
    intro z hz
    rw [hf, energy_flux hopen (fun z hz => ((hAz z hz).of_le (by norm_num)).contDiffWithinAt)
      (fun z hz => ((hφz z hz).of_le (by norm_num)).contDiffWithinAt) h.eq z hz]
    have hdre : ∀ k : Fin 2, DifferentiableAt ℝ
        (fun z => (conj (covD A es φ z) * covD A (ex k) φ z).re) z := fun k =>
      ((hre k).contDiffAt (hopen.mem_nhds hz)).differentiableAt one_ne_zero
    have hdEF : ∀ j : Fin 2, DifferentiableAt ℝ
        (fun z => curv A es (ex j) z * magField A z) z := fun j =>
      (((hE _ _).mul hF).contDiffAt (hopen.mem_nhds hz)).differentiableAt one_ne_zero
    have hgd : ∀ k : Fin 2, fderiv ℝ (g k) z (ex k) =
        fderiv ℝ (fun z => (conj (covD A es φ z) * covD A (ex k) φ z).re) z (ex k) -
          ∑ j, eps j k *
            fderiv ℝ (fun y => curv A es (ex j) y * magField A y) z (ex k) := by
      intro k
      have h2 := (hdre k).hasFDerivAt.sub (HasFDerivAt.fun_sum (u := Finset.univ)
        fun (j : Fin 2) _ => (hdEF j).hasFDerivAt.const_mul (eps j k))
      have h3 : g k = (fun z => (conj (covD A es φ z) * covD A (ex k) φ z).re) -
          fun a => ∑ c, eps c k * (curv A es (ex c) a * magField A a) := rfl
      rw [h3, h2.fderiv]
      simp [Fin.sum_univ_two]
    simp only [hgd, Fin.sum_univ_two]
    ring
  -- integrability of the slices
  have hcont : ∀ t ∈ Ioo 0 T, ∀ {F : Type} [NormedAddCommGroup F] {u : HPlane → F},
      ContinuousOn u (slab T) → Continuous fun x : Plane => u (t, x) := fun t ht _ _ u hu =>
    hu.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨ht, mem_univ x⟩
  have hmem : ∀ t ∈ Ioo 0 T, ∀ {F : Type} [NormedAddCommGroup F] {u : HPlane → F},
      ContinuousOn u (slab T) → eLpNorm (fun x : Plane => u (t, x)) 2 volume ≤ M →
      MemLp (fun x : Plane => u (t, x)) 2 volume := fun _ _ _ _ _ _ hle =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hle.trans_lt hM.lt_top)
  have hmD : ∀ t ∈ Ioo 0 T, ∀ j, MemLp (fun x : Plane => covD A (ex j) φ (t, x)) 2 volume :=
    fun t ht j => hmem t ht (hD _).continuousOn ((hb t ht).2.1 j)
  have hmF : ∀ t ∈ Ioo 0 T, MemLp (fun x : Plane => magField A (t, x)) 2 volume :=
    fun t ht => hmem t ht hF.continuousOn (hb t ht).2.2.1
  have hmC : ∀ t ∈ Ioo 0 T, MemLp (fun x : Plane => 1 - ‖φ (t, x)‖ ^ 2) 2 volume :=
    fun t ht => hmem t ht (u := fun z => 1 - ‖φ z‖ ^ 2)
      (continuousOn_const.sub (hφ1.continuousOn.norm.pow 2)) (hb t ht).2.2.2.2
  have hint : ∀ t ∈ Ioo 0 T, Integrable (fun x : Plane => f (t, x)) ∧
      ∫ x : Plane, f (t, x) = ((∫ x : Plane, ‖covD A (ex 0) φ (t, x)‖ ^ 2) +
        (∫ x : Plane, ‖covD A (ex 1) φ (t, x)‖ ^ 2) +
        (∫ x : Plane, magField A (t, x) ^ 2) +
        lam / 4 * ∫ x : Plane, (1 - ‖φ (t, x)‖ ^ 2) ^ 2) / 2 := by
    intro t ht
    have i0 := MemLp.integrable_sq (hmD t ht 0).norm
    have i1 := MemLp.integrable_sq (hmD t ht 1).norm
    have i2 := MemLp.integrable_sq (hmF t ht)
    have i3 := (MemLp.integrable_sq (hmC t ht)).const_mul (lam / 4)
    have i01 := i0.add i1
    have i012 := i01.add i2
    have i := i012.add i3
    refine ⟨by rw [hfe]; exact i.div_const 2, ?_⟩
    rw [hfe, integral_div, integral_add (by exact i012) i3,
      integral_add (by exact i01) i2, integral_add i0 i1, integral_const_mul]
  have hhiggs : ∀ t ∈ Ioo 0 T,
      (X t).higgsEnergy lam = ENNReal.ofReal (∫ x : Plane, f (t, x)) := by
    intro t ht
    have htc := Ioo_subset_Icc_self ht
    have hz : ∀ x : Plane, slab T ∈ 𝓝 ((t, x) : HPlane) := fun x =>
      hopen.mem_nhds ⟨ht, mem_univ x⟩
    have hd : ∀ j, (X t).Dφ j =ᵐ[volume] fun x => covD A (ex j) φ (t, x) := by
      intro j
      filter_upwards [FEConfig.ae_eq_Dφ_slice h1φ htc (h.slice_a t htc) (h.slice_φ t htc) j]
        with x hx
      rw [hx]
      exact (covD_slice ((hφ1.contDiffAt (hz x)).differentiableAt one_ne_zero) (e j)).symm
    have hF' : (X t).F =ᵐ[volume] fun x => magField A (t, x) := by
      filter_upwards [FEConfig.ae_eq_F_slice h1A htc (h.slice_a t htc)] with x hx
      rw [hx, curv_sliceA_eq_magField ((hA.contDiffAt (hz x)).differentiableAt (by simp))]
    have hC : (fun x => 1 - ‖(X t).φ x‖ ^ 2) = fun x => 1 - ‖φ (t, x)‖ ^ 2 := by
      rw [h.slice_φ t htc]
    have n0 : 0 ≤ ∫ x : Plane, ‖covD A (ex 0) φ (t, x)‖ ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have n1 : 0 ≤ ∫ x : Plane, ‖covD A (ex 1) φ (t, x)‖ ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have n2 : 0 ≤ ∫ x : Plane, magField A (t, x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have n3 : 0 ≤ ∫ x : Plane, (1 - ‖φ (t, x)‖ ^ 2) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have n4 : 0 ≤ lam / 4 := by positivity
    have hsqF : ∫ x : Plane, ‖magField A (t, x)‖ ^ 2 = ∫ x : Plane, magField A (t, x) ^ 2 := by
      simp only [Real.norm_eq_abs, sq_abs]
    have hsqC : ∫ x : Plane, ‖1 - ‖φ (t, x)‖ ^ 2‖ ^ 2 =
        ∫ x : Plane, (1 - ‖φ (t, x)‖ ^ 2) ^ 2 := by
      simp only [Real.norm_eq_abs, sq_abs]
    rw [FEConfig.higgsEnergy, Fin.sum_univ_two, eLpNorm_congr_ae (hd 0), eLpNorm_congr_ae (hd 1),
      eLpNorm_congr_ae hF', hC, eLpNorm_two_sq_eq_ofReal (hmD t ht 0),
      eLpNorm_two_sq_eq_ofReal (hmD t ht 1),
      eLpNorm_two_sq_eq_ofReal (hmF t ht), eLpNorm_two_sq_eq_ofReal (hmC t ht), hsqF,
      hsqC, (hint t ht).2,
      ENNReal.ofReal_div_of_pos two_pos, ← ENNReal.ofReal_mul n4,
      ← ENNReal.ofReal_add n0 n1, ← ENNReal.ofReal_add (add_nonneg n0 n1) n2,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg n0 n1) n2) (mul_nonneg n4 n3),
      ENNReal.ofReal_ofNat]
  -- the flux is bounded in `L¹_x`, uniformly in `t`
  have hflux : ∀ t ∈ Ioo 0 T, ∀ k, eLpNorm (fun x : Plane => g k (t, x)) 1 volume ≤
      M * M + (M * M + M * M) := by
    intro t ht k
    set u : Plane → ℝ := fun x => (conj (covD A es φ (t, x)) * covD A (ex k) φ (t, x)).re with hu
    set v : Fin 2 → Plane → ℝ := fun j x =>
      eps j k * (curv A es (ex j) (t, x) * magField A (t, x)) with hv
    have hsplit : (fun x : Plane => g k (t, x)) = u - (v 0 + v 1) := by
      funext x
      simp [hg, hu, hv, Fin.sum_univ_two]
    have huv : eLpNorm u 1 volume ≤ M * M := by
      refine (eLpNorm_one_le_of_norm_le_mul (f := fun x : Plane => covD A es φ (t, x))
        (g := fun x : Plane => covD A (ex k) φ (t, x))
        (hcont t ht (hre k).continuousOn).aestronglyMeasurable
        (hcont t ht (hD es).continuousOn).aestronglyMeasurable
        (hcont t ht (hD (ex k)).continuousOn).aestronglyMeasurable fun x => ?_).trans
        (mul_le_mul' (hb t ht).1 ((hb t ht).2.1 k))
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj]
    have hvv : ∀ j, eLpNorm (v j) 1 volume ≤ M * M := by
      intro j
      refine (eLpNorm_one_le_of_norm_le_mul (f := fun x : Plane => curv A es (ex j) (t, x))
        (g := fun x : Plane => magField A (t, x))
        (hcont t ht (hEF j k).continuousOn).aestronglyMeasurable
        (hcont t ht (hE _ _).continuousOn).aestronglyMeasurable
        (hcont t ht hF.continuousOn).aestronglyMeasurable fun x => ?_).trans
        (mul_le_mul' ((hb t ht).2.2.2.1 j) (hb t ht).2.2.1)
      rw [norm_mul, norm_mul]
      refine mul_le_of_le_one_left (by positivity) ?_
      unfold eps
      split_ifs <;> simp
    rw [hsplit]
    exact (eLpNorm_sub_le le_rfl).trans (add_le_add huv
      ((eLpNorm_add_le le_rfl).trans (add_le_add (hvv 0) (hvv 1))))
  have hL : ∫⁻ t in Ioo 0 T, ∑ k, eLpNorm (fun x : Plane => g k (t, x)) 1 volume < ⊤ := by
    set B := M * M + (M * M + M * M) with hB
    have hBt : B ≠ ⊤ := by
      have := ENNReal.mul_ne_top hM hM
      exact ENNReal.add_ne_top.2 ⟨this, ENNReal.add_ne_top.2 ⟨this, this⟩⟩
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo (g := fun _ => B + B)
      fun t ht => ?_) ?_
    · rw [Fin.sum_univ_two]
      exact add_le_add (hflux t ht 0) (hflux t ht 1)
    · rw [setLIntegral_const, Real.volume_Ioo]
      exact ENNReal.mul_lt_top (ENNReal.add_ne_top.2 ⟨hBt, hBt⟩).lt_top ENNReal.ofReal_lt_top
  have hcons := integral_slice_eq_of_flux hf1 hg1 heq (fun t ht => (hint t ht).1) hL
  have hmid : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  have key : ∀ t ∈ Icc 0 T, (X t).higgsEnergy lam = (X (T / 2)).higgsEnergy lam := by
    intro t ht
    have hcl : t ∈ closure (Ioo 0 T) := by rwa [closure_Ioo hT.ne]
    have : (𝓝[Ioo 0 T] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hlim := tendsto_higgsEnergy lam
      ((h.continuous t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self))
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hhiggs s hs, hhiggs _ hmid, hcons s hs _ hmid]
  rw [key t ht, key 0 ⟨le_rfl, hT.le⟩]

end Magnetic
