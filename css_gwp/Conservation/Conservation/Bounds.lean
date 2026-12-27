module

public import css_gwp.Conservation.Transport
public import css_gwp.Conservation.Defs
import css_gwp.Conservation.Conservation.SupBound
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Magnetic.Analysis.WeakDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Time slices of a smooth solution, and uniform bounds

## Main statements

* `FEConfig.ae_eq_da`, `FEConfig.ae_eq_Dφ`, `FEConfig.ae_eq_Dφ_slice`, `FEConfig.ae_eq_F_slice`:
  the weak derivatives of a configuration with `C¹` components are the classical ones.
* `IsSmoothSolution.exists_bounds`: bounds in `L²_x`, uniform in `t`, for `𝐃_t φ`, `𝐃_x φ`, `F₁₂`,
  `F_{tj}` and `1 - |φ|²`.
* `eLpNorm_one_le_of_norm_le_mul`: Cauchy–Schwarz.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {lam T : ℝ} {A : HConn} {φ : HPlane → ℂ} {X : ℝ → FEConfig}

/-! ### Time slices -/

/-- A time slice of a function of class `Cⁿ` on `[0, T] × ℝ²` is of class `Cⁿ`. -/
theorem contDiff_timeSlice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞}
    {f : HPlane → F} (hf : ContDiffOn ℝ n f (Icc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiff ℝ n (fun x : Plane => f (t, x)) :=
  contDiffOn_univ.1 (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun x _ => ⟨ht, mem_univ x⟩)

/-- The connection with components `A_k(t, ·)` is the slice `A_x(t)`. -/
theorem conn_timeSlice (A : HConn) (t : ℝ) (a : Fin 2 → Plane → ℝ)
    (ha : ∀ k, a k = fun x => A (t, x) (ex k)) : conn a = sliceA A t := by
  funext x
  ext v
  have hv : ((0 : ℝ), v) = v 0 • ex 0 + v 1 • ex 1 := by
    refine Prod.ext (by simp [ex]) ?_
    ext i
    fin_cases i <;> simp [ex, e]
  rw [sliceA_apply, hv, map_add, map_smul, map_smul]
  simp [conn, ha, Fin.sum_univ_two, mul_comm]

/-- If `a_k` is `C¹`, the weak derivative `∂_j a_k` of a configuration is the classical one. -/
theorem FEConfig.ae_eq_da (Z : FEConfig) {j k : Fin 2} (ha : ContDiff ℝ 1 (Z.a k)) :
    Z.da j k =ᵐ[volume] fun x => fderiv ℝ (Z.a k) x (e j) := by
  have h := (Z.weak_da j k).ae_unique isOpen_univ
    (hasWeakDeriv_of_contDiffOn isOpen_univ ha.contDiffOn (e j))
  rwa [Measure.restrict_univ] at h

/-- If `φ` is `C¹`, the weak covariant derivative `𝐃_j φ` of a configuration is the classical
one. -/
theorem FEConfig.ae_eq_Dφ (Z : FEConfig) (j : Fin 2) (hφ : ContDiff ℝ 1 Z.φ) :
    Z.Dφ j =ᵐ[volume] covD (conn Z.a) (e j) Z.φ := by
  have h := (Z.weak_Dφ j).2.ae_unique isOpen_univ
    (hasWeakDeriv_of_contDiffOn isOpen_univ hφ.contDiffOn (e j))
  rw [Measure.restrict_univ] at h
  filter_upwards [h] with x hx
  rw [covD_apply, ← hx]
  ring

section Slices

variable {Z : FEConfig} {t : ℝ}

/-- The weak derivatives `𝐃_j φ` of a time slice are the classical ones. -/
theorem FEConfig.ae_eq_Dφ_slice (hφ : ContDiffOn ℝ 1 φ (Icc 0 T ×ˢ univ)) (ht : t ∈ Icc 0 T)
    (ha : ∀ k, Z.a k = fun x => A (t, x) (ex k)) (hs : Z.φ = fun x => φ (t, x)) (j : Fin 2) :
    Z.Dφ j =ᵐ[volume] covD (sliceA A t) (e j) (fun x => φ (t, x)) := by
  rw [← conn_timeSlice A t Z.a ha, ← hs]
  exact Z.ae_eq_Dφ j (hs ▸ contDiff_timeSlice hφ ht)

/-- The magnetic field of a time slice is the classical curl. -/
theorem FEConfig.ae_eq_F_slice (hA : ContDiffOn ℝ 1 A (Icc 0 T ×ˢ univ)) (ht : t ∈ Icc 0 T)
    (ha : ∀ k, Z.a k = fun x => A (t, x) (ex k)) :
    Z.F =ᵐ[volume] curv (sliceA A t) (e 0) (e 1) := by
  have hc : ∀ k, ContDiff ℝ 1 (Z.a k) := fun k => by
    rw [ha k]
    exact contDiff_timeSlice (hA.clm_apply contDiffOn_const) ht
  have hs : ∀ k, (fun y => sliceA A t y (e k)) = Z.a k := fun k => by
    funext y
    rw [ha k, sliceA_apply]
    rfl
  filter_upwards [Z.ae_eq_da (j := 0) (hc 1), Z.ae_eq_da (j := 1) (hc 0)] with x h0 h1
  rw [curv_apply, hs, hs, FEConfig.F, h0, h1]

end Slices

/-- At an interior time the spatial curl of the slice is the magnetic field. -/
theorem curv_sliceA_eq_magField {t : ℝ} {x : Plane} (hA : DifferentiableAt ℝ A (t, x)) :
    curv (sliceA A t) (e 0) (e 1) x = magField A (t, x) := by
  have h : ∀ k : Fin 2, (fun y => sliceA A t y (e k)) = fun y => A (t, y) (ex k) := fun k => by
    funext y
    rw [sliceA_apply]
    rfl
  rw [magField, curv_apply, curv_apply, h, h,
    fderiv_slice (f := fun z => A z (ex 1)) (differentiableAt_apply_conn hA _),
    fderiv_slice (f := fun z => A z (ex 0)) (differentiableAt_apply_conn hA _)]
  rfl

/-! ### Hölder inequalities -/

/-- Cauchy–Schwarz: a function bounded by `|f| |g|` is in `L¹`. -/
theorem eLpNorm_one_le_of_norm_le_mul {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    {u : Plane → ℝ} {f : Plane → F} {g : Plane → G} (hu : AEStronglyMeasurable u volume)
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (h : ∀ x, ‖u x‖ ≤ ‖f x‖ * ‖g x‖) :
    eLpNorm u 1 volume ≤ eLpNorm f 2 volume * eLpNorm g 2 volume := by
  have h1 : eLpNorm u 1 volume ≤ eLpNorm ((fun x => ‖f x‖) • fun x => ‖g x‖) 1 volume := by
    refine eLpNorm_mono_ae hu (Eventually.of_forall fun x => ?_)
    rw [Pi.smul_apply', smul_eq_mul, norm_mul, norm_norm, norm_norm]
    exact h x
  have h2 := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) (μ := volume)
    (f := fun x => ‖g x‖) (φ := fun x => ‖f x‖) hf.norm hg.norm
  rw [eLpNorm_norm f hf, eLpNorm_norm g hg] at h2
  exact h1.trans h2

private theorem eLpNorm_two_le_of_le_mul {F G : Type*} [NormedAddCommGroup F]
    [NormedAddCommGroup G] {u : Plane → F} {g : Plane → G} (hu : AEStronglyMeasurable u volume)
    {P : ℝ≥0∞} (hP : P ≠ ⊤) (h : ∀ᵐ x, ‖u x‖ ≤ P.toReal * ‖g x‖) :
    eLpNorm u 2 volume ≤ P * eLpNorm g 2 volume := by
  have := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hu h 2
  rwa [ENNReal.ofReal_toReal hP] at this

/-! ### Uniform bounds -/

private theorem le_of_sq_le {a M : ℝ≥0∞} (h : a ^ 2 ≤ M) : a ≤ M + 1 := by
  rcases le_total a 1 with h1 | h1
  · exact h1.trans le_add_self
  · exact (le_self_pow h1 two_ne_zero).trans (h.trans le_self_add)

/-- The norms controlled by the covariant energy of order `2`. -/
private theorem IsSmoothSolution.exists_energy_bounds (h : IsSmoothSolution lam T A φ X) :
    ∃ N : ℝ≥0∞, N ≠ ⊤ ∧ ∀ t ∈ Ioo 0 T,
      eLpNorm (fun x : Plane => 1 - ‖φ (t, x)‖ ^ 2) 2 volume ≤ N ∧
      eLpNorm (fun x : Plane => gaussField A φ (t, x)) 2 volume ≤ N ∧
      (∀ j, eLpNorm (fun x : Plane => fderiv ℝ (gaussField A φ) (t, x) (ex j)) 2 volume ≤ N) ∧
      jetNorm (fun J => iterCovD (sliceA A t) e J (fun x => φ (t, x))) 1 2 ≤ N ∧
      jetNorm (fun J => iterCovD (sliceA A t) e J (fun x => φ (t, x))) 2 2 ≤ N := by
  obtain ⟨M, hM, hE⟩ := h.energy 2
  have hK : slab T ⊆ Icc 0 T ×ˢ univ := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hA := h.smooth_A.mono hK
  have hφ := h.smooth_φ.mono hK
  refine ⟨M + 1, ENNReal.add_ne_top.2 ⟨hM, ENNReal.one_ne_top⟩, fun t ht => ?_⟩
  have hz : ∀ x : Plane, slab T ∈ 𝓝 ((t, x) : HPlane) := fun x =>
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩
  have hG : gaussTension (fun x => φ (t, x)) (curv (sliceA A t) (e 0) (e 1)) =
      fun x => gaussField A φ (t, x) := by
    funext x
    rw [gaussField, gaussTension, gaussTension,
      curv_sliceA_eq_magField ((hA.contDiffAt (hz x)).differentiableAt (by simp))]
  have hE' := hE t (Ioo_subset_Icc_self ht)
  rw [covEnergy, hG] at hE'
  have hg : ∀ n ∈ Finset.range 3, gradNorm n 2 (fun x => gaussField A φ (t, x)) ≤ M + 1 :=
    fun n hn => le_of_sq_le <| (Finset.single_le_sum
      (f := fun n => gradNorm n 2 (fun x => gaussField A φ (t, x)) ^ 2) (fun _ _ => zero_le)
      hn).trans (le_add_self.trans (le_self_add.trans hE'))
  have hj : ∀ n ∈ Finset.Icc 1 2,
      jetNorm (fun J => iterCovD (sliceA A t) e J (fun x => φ (t, x))) n 2 ≤ M + 1 :=
    fun n hn => le_of_sq_le <| (Finset.single_le_sum
      (f := fun n => jetNorm (fun J => iterCovD (sliceA A t) e J (fun x => φ (t, x))) n 2 ^ 2)
      (fun _ _ => zero_le) hn).trans (le_add_self.trans hE')
  refine ⟨le_of_sq_le (le_self_add.trans (le_self_add.trans hE')), ?_, fun j => ?_,
    hj 1 (by simp), hj 2 (by simp)⟩
  · refine le_trans (le_of_eq ?_) (hg 0 (by simp))
    simp [gradNorm]
  · refine le_trans ?_ (hg 1 (by simp))
    have hsm : ContDiffOn ℝ ∞ (gaussField A φ) (slab T) := by
      have hF : ContDiffOn ℝ ∞ (magField A) (slab T) := fun z hz' =>
        (contDiffAt_curv (m := ∞) (hA.contDiffAt
          ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz')) le_rfl _ _).contDiffWithinAt
      exact ((contDiffOn_const.sub (hφ.norm_sq ℝ)).div_const 2).sub hF
    have heq : (fun x : Plane => fderiv ℝ (gaussField A φ) (t, x) (ex j)) =
        iterD e (List.ofFn fun _ : Fin 1 => j) (fun x => gaussField A φ (t, x)) := by
      funext x
      simp only [List.ofFn_succ, List.ofFn_zero, iterD]
      rw [fderiv_slice ((hsm.contDiffAt (hz x)).differentiableAt (by simp))]
      rfl
    rw [heq]
    exact Finset.single_le_sum
      (f := fun J : Fin 1 → Fin 2 => eLpNorm (iterD e (List.ofFn J)
        (fun x => gaussField A φ (t, x))) 2 volume) (fun _ _ => zero_le) (Finset.mem_univ _)

/-- Bounds in `L²_x`, uniform for `t ∈ (0, T)`, for the derivatives of a smooth solution. -/
theorem IsSmoothSolution.exists_bounds (h : IsSmoothSolution lam T A φ X) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ t ∈ Ioo 0 T,
      eLpNorm (fun x : Plane => covD A es φ (t, x)) 2 volume ≤ M ∧
      (∀ j, eLpNorm (fun x : Plane => covD A (ex j) φ (t, x)) 2 volume ≤ M) ∧
      eLpNorm (fun x : Plane => magField A (t, x)) 2 volume ≤ M ∧
      (∀ j, eLpNorm (fun x : Plane => curv A es (ex j) (t, x)) 2 volume ≤ M) ∧
      eLpNorm (fun x : Plane => 1 - ‖φ (t, x)‖ ^ 2) 2 volume ≤ M := by
  obtain ⟨N, hN, hb⟩ := h.exists_energy_bounds
  obtain ⟨P, hP, hPb⟩ := exists_eLpNorm_top_le N hN
  have hK : slab T ⊆ Icc 0 T ×ˢ univ := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hA := h.smooth_A.mono hK
  have hφ := h.smooth_φ.mono hK
  have hopen : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  set c : ℝ≥0∞ := ENNReal.ofReal |lam / 2| with hc
  set M : ℝ≥0∞ := N + N + N + N + (P * N + P * N) + c * (P * N) with hM
  have hPN : P * N ≠ ⊤ := ENNReal.mul_ne_top hP hN
  have hMtop : M ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨?_, ENNReal.add_ne_top.2 ⟨hPN, hPN⟩⟩,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hPN⟩
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hN, hN⟩, hN⟩, hN⟩
  have hNM : N + N ≤ M := by
    rw [hM]
    exact le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))
  refine ⟨M, hMtop, fun t ht => ?_⟩
  obtain ⟨hch, hG, hdG, h1, h2⟩ := hb t ht
  have htc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hz : ∀ x : Plane, slab T ∈ 𝓝 ((t, x) : HPlane) := fun x => hopen.mem_nhds ⟨ht, mem_univ x⟩
  have hAz : ∀ x : Plane, ContDiffAt ℝ ∞ A (t, x) := fun x => hA.contDiffAt (hz x)
  have hφz : ∀ x : Plane, ContDiffAt ℝ ∞ φ (t, x) := fun x => hφ.contDiffAt (hz x)
  have hsm : ContDiff ℝ ∞ (fun x : Plane => φ (t, x)) := contDiff_timeSlice h.smooth_φ htc
  have hsA : ContDiff ℝ ∞ (sliceA A t) :=
    (contDiff_timeSlice h.smooth_A htc).clm_comp contDiff_const
  have hjet : ∀ J : List (Fin 2), Continuous (iterCovD (sliceA A t) e J (fun x => φ (t, x))) :=
    fun J => (contDiffOn_iterCovD isOpen_univ hsA.contDiffOn hsm.contDiffOn e J
      |> contDiffOn_univ.1).continuous
  have hcont : ∀ {F : Type} [NormedAddCommGroup F] {f : HPlane → F}, ContinuousOn f (slab T) →
      Continuous fun x : Plane => f (t, x) := fun hf =>
    hf.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨ht, mem_univ x⟩
  -- the sup norm of `φ`
  -- first derivatives
  have hD : ∀ j, eLpNorm (fun x : Plane => covD A (ex j) φ (t, x)) 2 volume ≤ N := by
    intro j
    have heq : (fun x : Plane => covD A (ex j) φ (t, x)) =
        iterCovD (sliceA A t) e (List.ofFn fun _ : Fin 1 => j) (fun x => φ (t, x)) := by
      funext x
      simp only [List.ofFn_succ, List.ofFn_zero]
      exact iterCovD_slice hA hφ ht [j] x
    rw [heq]
    refine le_trans ?_ h1
    exact Finset.single_le_sum (f := fun J : Fin 1 → Fin 2 => eLpNorm
      (iterCovD (sliceA A t) e (List.ofFn J) (fun x => φ (t, x))) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ _)
  have hDD : ∀ j, eLpNorm (iterCovD (sliceA A t) e [j, j] (fun x => φ (t, x))) 2 volume ≤ N := by
    intro j
    refine le_trans (le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun J : Fin 2 → Fin 2 => eLpNorm
        (iterCovD (sliceA A t) e (List.ofFn J) (fun x => φ (t, x))) 2 volume)
      (a := fun _ : Fin 2 => j) (fun _ _ => zero_le) (Finset.mem_univ fun _ : Fin 2 => j))) h2
    simp only [List.ofFn_succ, List.ofFn_zero]
  have hcD : ∀ j, Continuous fun x : Plane => covD A (ex j) φ (t, x) := fun j =>
    hcont (contDiffOn_iterCovD hopen hA hφ ex [j]).continuousOn
  have hcφD : ∀ j, Continuous fun x : Plane => conj (φ (t, x)) * covD A (ex j) φ (t, x) :=
    fun j => (Complex.continuous_conj.comp hsm.continuous).mul (hcD j)
  have hsup : eLpNorm (fun x : Plane => φ (t, x)) ⊤ volume ≤ P := by
    refine hPb (sliceA A t) _ hsA hsm hch (fun j => ?_) fun j k => ?_
    · have := hD j
      rwa [show (fun x : Plane => covD A (ex j) φ (t, x)) =
          covD (sliceA A t) (e j) (fun x => φ (t, x)) from
        funext fun x => iterCovD_slice hA hφ ht [j] x] at this
    · refine le_trans (le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun J : Fin 2 → Fin 2 => eLpNorm
          (iterCovD (sliceA A t) e (List.ofFn J) (fun x => φ (t, x))) 2 volume)
        (a := ![k, j]) (fun _ _ => zero_le) (Finset.mem_univ ![k, j]))) h2
      rfl
  have hsupae : ∀ᵐ x : Plane, ‖φ (t, x)‖ ≤ P.toReal := by
    rw [eLpNorm_exponent_top hsm.continuous.aestronglyMeasurable] at hsup
    filter_upwards [eNorm_ae_le_eLpNormEssSup (fun x : Plane => φ (t, x)) volume] with x hx
    have := ENNReal.toReal_mono hP (hx.trans hsup)
    rwa [toReal_eNorm] at this
  have hφD : ∀ (j : Fin 2) (u : Plane → ℝ), Continuous u →
      (∀ x, |u x| ≤ ‖conj (φ (t, x)) * covD A (ex j) φ (t, x)‖) →
      eLpNorm u 2 volume ≤ P * N := by
    intro j u hu hle
    refine (eLpNorm_two_le_of_le_mul (g := fun x : Plane => covD A (ex j) φ (t, x))
      hu.aestronglyMeasurable hP ?_).trans (by gcongr; exact hD j)
    filter_upwards [hsupae] with x hx
    refine (hle x).trans ?_
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  -- the magnetic field
  have hF : eLpNorm (fun x : Plane => magField A (t, x)) 2 volume ≤ N + N := by
    have heq : (fun x : Plane => magField A (t, x)) =
        (fun x : Plane => (1 - ‖φ (t, x)‖ ^ 2) / 2) -
          fun x : Plane => gaussField A φ (t, x) := by
      funext x
      simp only [Pi.sub_apply, gaussField, gaussTension]
      ring
    rw [heq]
    refine (eLpNorm_sub_le one_le_two).trans (add_le_add (le_trans ?_ hch) hG)
    refine eLpNorm_mono ((continuous_const.sub (hsm.continuous.norm.pow 2)).div_const
      2).aestronglyMeasurable fun x => ?_
    rw [norm_div, Real.norm_ofNat]
    exact half_le_self (norm_nonneg _)
  have hcF : ContinuousOn (fun z => fderiv ℝ (magField A) z) (slab T) := by
    have : ContDiffOn ℝ 1 (magField A) (slab T) := fun z hz' =>
      (contDiffAt_curv (m := 2) ((hA.contDiffAt (hopen.mem_nhds hz')).of_le
        (WithTop.coe_le_coe.2 le_top)) (by norm_num) _ _).contDiffWithinAt
    exact this.continuousOn_fderiv_of_isOpen hopen le_rfl
  -- the spatial derivatives of the magnetic field
  have hdF : ∀ j, eLpNorm (fun x : Plane => fderiv ℝ (magField A) (t, x) (ex j)) 2 volume ≤
      P * N + N := by
    intro j
    set u : Plane → ℝ := fun x => -(conj (φ (t, x)) * covD A (ex j) φ (t, x)).re with hu
    set v : Plane → ℝ := fun x => fderiv ℝ (gaussField A φ) (t, x) (ex j) with hv
    have heq : (fun x : Plane => fderiv ℝ (magField A) (t, x) (ex j)) = u - v := by
      funext x
      have hFd : DifferentiableAt ℝ (magField A) (t, x) :=
        (contDiffAt_curv (n := 1) (m := 2) ((hAz x).of_le (WithTop.coe_le_coe.2 le_top))
          (by norm_num) _ _).differentiableAt one_ne_zero
      have hφd : DifferentiableAt ℝ φ (t, x) := (hφz x).differentiableAt (by simp)
      have hgd := differentiableAt_half_one_sub_normSq hφd
      have h3 : gaussField A φ = (fun z => (1 - ‖φ z‖ ^ 2) / 2) - magField A := rfl
      have h4 := fderiv_half_one_sub_normSq A hφd (ex j)
      simp only [Pi.sub_apply, hu, hv, h3]
      rw [fderiv_sub hgd hFd, ← h4, sub_apply]
      ring
    have hcu : Continuous u := (Complex.continuous_re.comp (hcφD j)).neg
    rw [heq]
    refine (eLpNorm_sub_le one_le_two).trans (add_le_add ?_ (hdG j))
    refine hφD j u hcu fun x => ?_
    rw [hu, abs_neg]
    exact Complex.abs_re_le_norm _
  -- the electric field
  have hE : ∀ j, eLpNorm (fun x : Plane => curv A es (ex j) (t, x)) 2 volume ≤
      P * N + (P * N + N) := by
    have key : ∀ j k : Fin 2, ∀ σ : ℝ, |σ| = 1 → (∀ x : Plane, curv A es (ex j) (t, x) =
        σ * current A φ (ex k) (t, x) - fderiv ℝ (magField A) (t, x) (ex j)) →
        eLpNorm (fun x : Plane => curv A es (ex j) (t, x)) 2 volume ≤
          P * N + (P * N + N) := by
      intro j k σ hσ heq
      set u : Plane → ℝ := fun x => σ * current A φ (ex k) (t, x) with hu
      set v : Plane → ℝ := fun x => fderiv ℝ (magField A) (t, x) (ex j) with hv
      have h3 : (fun x : Plane => curv A es (ex j) (t, x)) = u - v := funext heq
      have hcu : Continuous u :=
        continuous_const.mul (Complex.continuous_im.comp (hcφD k))
      rw [h3]
      refine (eLpNorm_sub_le one_le_two).trans (add_le_add ?_ (hdF j))
      refine hφD k u hcu fun x => ?_
      rw [hu, abs_mul, hσ, one_mul]
      exact Complex.abs_im_le_norm _
    intro j
    fin_cases j
    · refine key 0 1 (-1) (by simp) fun x => ?_
      rw [(h.eq (t, x) ⟨ht, mem_univ x⟩).curv_es_zero, neg_one_mul]
    · refine key 1 0 1 (by simp) fun x => ?_
      rw [(h.eq (t, x) ⟨ht, mem_univ x⟩).curv_es_one, one_mul]
  -- the time derivative of `φ`
  have hDt : eLpNorm (fun x : Plane => covD A es φ (t, x)) 2 volume ≤ N + N + c * (P * N) := by
    set D : Fin 2 → Plane → ℂ := fun j => iterCovD (sliceA A t) e [j, j] (fun x => φ (t, x))
      with hDdef
    set w : Plane → ℂ := fun x =>
      ((lam / 2 * (1 - ‖φ (t, x)‖ ^ 2) : ℝ) : ℂ) * φ (t, x) with hwdef
    have hw : Continuous w := (Complex.continuous_ofReal.comp (continuous_const.mul
      (continuous_const.sub (hsm.continuous.norm.pow 2)))).mul hsm.continuous
    have hcDt : Continuous fun x : Plane => covD A es φ (t, x) := by
      refine hcont (f := covD A es φ) fun z hz' => ?_
      exact (contDiffAt_covD (n := 0) (m := 1) ((hA.contDiffAt (hopen.mem_nhds hz')).of_le
        (WithTop.coe_le_coe.2 le_top)) ((hφ.contDiffAt (hopen.mem_nhds hz')).of_le
        (WithTop.coe_le_coe.2 le_top)) (by norm_num) es).continuousAt.continuousWithinAt
    have hle : ∀ x : Plane, ‖covD A es φ (t, x)‖ ≤ ‖(D 0 + D 1 + w) x‖ := by
      intro x
      have heq := (h.eq (t, x) ⟨ht, mem_univ x⟩).schrodinger
      have hlap : covLap A ex φ (t, x) = D 0 x + D 1 x := by
        rw [covLap, Fin.sum_univ_two, hDdef]
        exact congrArg₂ (· + ·) (iterCovD_slice hA hφ ht [0, 0] x)
          (iterCovD_slice hA hφ ht [1, 1] x)
      rw [hlap, add_assoc] at heq
      have h3 : Complex.I * covD A es φ (t, x) = -((D 0 + D 1 + w) x) := by
        simp only [Pi.add_apply, hwdef]
        exact eq_neg_of_add_eq_zero_left heq
      have h4 := congrArg norm h3
      rw [norm_mul, Complex.norm_I, one_mul, norm_neg] at h4
      exact h4.le
    refine (eLpNorm_mono hcDt.aestronglyMeasurable hle).trans ?_
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
    · exact (eLpNorm_add_le one_le_two).trans (add_le_add (hDD 0) (hDD 1))
    · have h5 : eLpNorm w 2 volume ≤ (c * P) *
          eLpNorm (fun x : Plane => 1 - ‖φ (t, x)‖ ^ 2) 2 volume := by
        refine eLpNorm_two_le_of_le_mul hw.aestronglyMeasurable
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP) ?_
        filter_upwards [hsupae] with x hx
        rw [hwdef, ENNReal.toReal_mul, hc, ENNReal.toReal_ofReal (abs_nonneg _), norm_mul,
          Complex.norm_real, norm_mul, Real.norm_eq_abs (lam / 2), mul_right_comm]
        gcongr
      refine h5.trans ?_
      rw [mul_assoc]
      gcongr
  have h6 : P * N + (P * N + N) ≤ M := by
    have h7 : P * N + (P * N + N) = N + (P * N + P * N) := by ring
    rw [h7, hM]
    exact (add_le_add (le_add_self) le_rfl).trans le_self_add
  have hNle : N ≤ M := le_self_add.trans hNM
  refine ⟨hDt.trans ?_, fun j => (hD j).trans hNle, hF.trans hNM, fun j => (hE j).trans h6,
    hch.trans hNle⟩
  rw [hM]
  exact add_le_add (le_self_add.trans (le_self_add.trans le_self_add)) le_rfl

end Magnetic
