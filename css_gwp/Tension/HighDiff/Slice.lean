module

public import css_gwp.Magnetic.LinearDefs
public import css_gwp.Magnetic.HeatPropagator
public import css_gwp.Magnetic.Covariant.Iterated
public import css_gwp.Conservation.Defs
public import css_gwp.Tension.HeatTools.Fderiv

/-!
# The difference of the higher order source at a fixed heat-time

With `P_k = ∑_ℓ conj(𝐃_ℓφ) 𝐃_ℓ𝐃_kφ` one has `δP_k = ∑_ℓ ∂_ℓ Q_{ℓk} + R_k`, where
`Q_{ℓk} = conj(𝐃'_ℓφ') δ𝐃_kφ`. This file proves this identity and the `L¹` and `L²` bounds of
`Q`, `R` and `δP` on a time slice.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.HighDiffAux

variable {T r : ℝ} {A A' : HConn} {φ φ' : HPlane → ℂ}

/-- `𝐃_k φ`. -/
@[expose] noncomputable def d1 (A : HConn) (φ : HPlane → ℂ) (k : Fin 2) : HPlane → ℂ :=
  covD A (ex k) φ

/-- `𝐃_ℓ 𝐃_k φ`. -/
@[expose] noncomputable def d2 (A : HConn) (φ : HPlane → ℂ) (l k : Fin 2) : HPlane → ℂ :=
  covD A (ex l) (d1 A φ k)

/-- `P_k = ∑_ℓ conj(𝐃_ℓφ) 𝐃_ℓ𝐃_kφ`. -/
@[expose] noncomputable def srcP (A : HConn) (φ : HPlane → ℂ) (k : Fin 2) (z : HPlane) : ℂ :=
  ∑ l, conj (d1 A φ l z) * d2 A φ l k z

/-- `Q_{ℓk} = conj(𝐃'_ℓφ') δ𝐃_kφ`. -/
@[expose] noncomputable def fluxQ (A A' : HConn) (φ φ' : HPlane → ℂ) (l k : Fin 2) (z : HPlane) :
    ℂ :=
  conj (d1 A' φ' l z) * (d1 A φ k z - d1 A' φ' k z)

/-- The remainder `R_k`. -/
@[expose] noncomputable def remR (A A' : HConn) (φ φ' : HPlane → ℂ) (k : Fin 2) (z : HPlane) : ℂ :=
  ∑ l, (conj (d1 A φ l z - d1 A' φ' l z) * d2 A φ l k z
    - conj (d2 A' φ' l l z) * (d1 A φ k z - d1 A' φ' k z)
    - Complex.I * (conj (d1 A' φ' l z) * (((A z (ex l) - A' z (ex l) : ℝ) : ℂ) * d1 A φ k z)))

theorem contDiffOn_d1 (hA : ContDiffOn ℝ ∞ A (slab T)) (hφ : ContDiffOn ℝ ∞ φ (slab T))
    (k : Fin 2) : ContDiffOn ℝ ∞ (d1 A φ k) (slab T) :=
  contDiffOn_covD (isOpen_slab T) hA hφ (ex k)

theorem contDiffOn_d2 (hA : ContDiffOn ℝ ∞ A (slab T)) (hφ : ContDiffOn ℝ ∞ φ (slab T))
    (l k : Fin 2) : ContDiffOn ℝ ∞ (d2 A φ l k) (slab T) :=
  contDiffOn_covD (isOpen_slab T) hA (contDiffOn_d1 hA hφ k) (ex l)

theorem contDiffOn_fluxQ (hA : ContDiffOn ℝ ∞ A (slab T)) (hA' : ContDiffOn ℝ ∞ A' (slab T))
    (hφ : ContDiffOn ℝ ∞ φ (slab T)) (hφ' : ContDiffOn ℝ ∞ φ' (slab T)) (l k : Fin 2) :
    ContDiffOn ℝ ∞ (fluxQ A A' φ φ' l k) (slab T) :=
  (Complex.conjCLE.contDiff.comp_contDiffOn (contDiffOn_d1 hA' hφ' l)).mul
    ((contDiffOn_d1 hA hφ k).sub (contDiffOn_d1 hA' hφ' k))

/-- The derivative `∂_ℓ Q_{ℓk}` by the covariant product rule. -/
theorem fderiv_fluxQ (hA : ContDiffOn ℝ ∞ A (slab T)) (hA' : ContDiffOn ℝ ∞ A' (slab T))
    (hφ : ContDiffOn ℝ ∞ φ (slab T)) (hφ' : ContDiffOn ℝ ∞ φ' (slab T)) (l k : Fin 2)
    {z : HPlane} (hz : z ∈ slab T) :
    fderiv ℝ (fluxQ A A' φ φ' l k) z (ex l) =
      conj (d2 A' φ' l l z) * (d1 A φ k z - d1 A' φ' k z) +
        conj (d1 A' φ' l z) * (d2 A φ l k z - d2 A' φ' l k z +
          Complex.I * (((A z (ex l) - A' z (ex l) : ℝ) : ℂ) * d1 A φ k z)) := by
  have hn := (isOpen_slab T).mem_nhds hz
  have h1 : DifferentiableAt ℝ (d1 A φ k) z :=
    ((contDiffOn_d1 hA hφ k).contDiffAt hn).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (d1 A' φ' k) z :=
    ((contDiffOn_d1 hA' hφ' k).contDiffAt hn).differentiableAt (by simp)
  have h3 : DifferentiableAt ℝ (d1 A' φ' l) z :=
    ((contDiffOn_d1 hA' hφ' l).contDiffAt hn).differentiableAt (by simp)
  have hc : HasFDerivAt (fun w => conj (d1 A' φ' l w))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ (d1 A' φ' l) z)) z :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z h3.hasFDerivAt
  have h := hc.mul (h1.hasFDerivAt.sub h2.hasFDerivAt)
  change fderiv ℝ ((fun w => conj (d1 A' φ' l w)) * (d1 A φ k - d1 A' φ' k)) z (ex l) = _
  rw [h.fderiv]
  simp only [d2, covD, add_apply, smul_apply, sub_apply,
    ContinuousLinearMap.comp_apply, Pi.sub_apply, smul_eq_mul,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_sub, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Complex.ofReal_sub]
  ring

/-- `δP_k = ∑_ℓ ∂_ℓ Q_{ℓk} + R_k`. -/
theorem srcP_sub (hA : ContDiffOn ℝ ∞ A (slab T)) (hA' : ContDiffOn ℝ ∞ A' (slab T))
    (hφ : ContDiffOn ℝ ∞ φ (slab T)) (hφ' : ContDiffOn ℝ ∞ φ' (slab T)) (k : Fin 2)
    {z : HPlane} (hz : z ∈ slab T) :
    srcP A φ k z - srcP A' φ' k z =
      ∑ l, fderiv ℝ (fluxQ A A' φ φ' l k) z (ex l) + remR A A' φ φ' k z := by
  simp only [srcP, remR, fderiv_fluxQ hA hA' hφ hφ' _ k hz, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, map_sub]
  exact Finset.sum_congr rfl fun l _ => by ring

/-! ### Norms on a time slice -/

/-- `‖f(r)‖_{L^p_x}`. -/
@[expose] noncomputable def sn (r : ℝ) (p : ℝ≥0∞) (f : HPlane → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun x : Plane => f (r, x)) p volume

/-- `‖δA_ℓ(r)‖_{L⁴_x}`. -/
@[expose] noncomputable def snA (r : ℝ) (A A' : HConn) (l : Fin 2) : ℝ≥0∞ :=
  eLpNorm (fun x : Plane => A (r, x) (ex l) - A' (r, x) (ex l)) 4 volume

theorem continuous_slice (hr : r ∈ Ioo 0 T) {F : Type*} [NormedAddCommGroup F] {f : HPlane → F}
    (hf : ContinuousOn f (slab T)) : Continuous fun x : Plane => f (r, x) :=
  hf.comp_continuous (Continuous.prodMk_right r) fun _ => ⟨hr, mem_univ _⟩

theorem aesm_slice (hr : r ∈ Ioo 0 T) {f : HPlane → ℂ} (hf : ContinuousOn f (slab T)) :
    AEStronglyMeasurable (fun x : Plane => f (r, x)) volume :=
  (continuous_slice hr hf).aestronglyMeasurable

/-- Hölder's inequality for a product of complex functions. -/
theorem eLpNorm_mul_le' {f g : Plane → ℂ} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) (p q t : ℝ≥0∞) [ENNReal.HolderTriple p q t] :
    eLpNorm (fun x => f x * g x) t volume ≤ eLpNorm f p volume * eLpNorm g q volume :=
  eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := t) (μ := (volume : Measure Plane)) hf hg

theorem eLpNorm_conj {f : Plane → ℂ} (hf : AEStronglyMeasurable f volume) (p : ℝ≥0∞) :
    eLpNorm (fun x => conj (f x)) p volume = eLpNorm f p volume :=
  eLpNorm_congr_norm_ae (Complex.continuous_conj.comp_aestronglyMeasurable hf) hf
    (Eventually.of_forall fun _ => RCLike.norm_conj _)

theorem holder442 : ENNReal.HolderTriple 4 4 2 := ⟨by
  have h : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
  rw [h, ENNReal.mul_inv (by norm_num) (by norm_num), ← mul_add, ENNReal.inv_two_add_inv_two,
    mul_one]⟩

/-- `‖Q_{ℓk}‖₁ ≤ ‖𝐃'_ℓφ'‖₂ ‖δ𝐃_kφ‖₂`. -/
theorem sn_fluxQ_le (hA : ContDiffOn ℝ ∞ A (slab T)) (hA' : ContDiffOn ℝ ∞ A' (slab T))
    (hφ : ContDiffOn ℝ ∞ φ (slab T)) (hφ' : ContDiffOn ℝ ∞ φ' (slab T)) (hr : r ∈ Ioo 0 T)
    (l k : Fin 2) : sn r 1 (fluxQ A A' φ φ' l k) ≤
      sn r 2 (d1 A' φ' l) * sn r 2 (fun z => d1 A φ k z - d1 A' φ' k z) := by
  have h1 := aesm_slice hr (contDiffOn_d1 hA' hφ' l).continuousOn
  have h2 := aesm_slice hr
    ((contDiffOn_d1 hA hφ k).continuousOn.sub (contDiffOn_d1 hA' hφ' k).continuousOn)
  refine (eLpNorm_mul_le' (Complex.continuous_conj.comp_aestronglyMeasurable h1) h2 2 2 1).trans
    (le_of_eq ?_)
  rw [eLpNorm_conj h1]
  rfl

/-- The `L¹` bound of `∂_ℓ Q_{ℓk}`. -/
theorem sn_fderiv_fluxQ_le (hA : ContDiffOn ℝ ∞ A (slab T)) (hA' : ContDiffOn ℝ ∞ A' (slab T))
    (hφ : ContDiffOn ℝ ∞ φ (slab T)) (hφ' : ContDiffOn ℝ ∞ φ' (slab T)) (hr : r ∈ Ioo 0 T)
    (l k : Fin 2) : sn r 1 (fun z => fderiv ℝ (fluxQ A A' φ φ' l k) z (ex l)) ≤
      sn r 2 (d2 A' φ' l l) * sn r 2 (fun z => d1 A φ k z - d1 A' φ' k z) +
        sn r 2 (d1 A' φ' l) * (sn r 2 (d2 A φ l k) + sn r 2 (d2 A' φ' l k) +
          snA r A A' l * sn r 4 (d1 A φ k)) := by
  have := holder442
  have h1 := aesm_slice hr (contDiffOn_d1 hA' hφ' l).continuousOn
  have h2 := aesm_slice hr
    ((contDiffOn_d1 hA hφ k).continuousOn.sub (contDiffOn_d1 hA' hφ' k).continuousOn)
  have h3 := aesm_slice hr (contDiffOn_d2 hA' hφ' l l).continuousOn
  have h4 := aesm_slice hr (contDiffOn_d2 hA hφ l k).continuousOn
  have h5 := aesm_slice hr (contDiffOn_d2 hA' hφ' l k).continuousOn
  have h6 := aesm_slice hr (contDiffOn_d1 hA hφ k).continuousOn
  have h7 : AEStronglyMeasurable
      (fun x : Plane => ((A (r, x) (ex l) - A' (r, x) (ex l) : ℝ) : ℂ)) volume :=
    (Complex.continuous_ofReal.comp ((continuous_slice hr
      (hA.continuousOn.clm_apply continuousOn_const)).sub (continuous_slice hr
        (hA'.continuousOn.clm_apply continuousOn_const)))).aestronglyMeasurable
  have h8 := (h7.mul h6)
  have h9 := (h4.sub h5).add (h8.const_mul Complex.I)
  have c1 := Complex.continuous_conj.comp_aestronglyMeasurable h1
  have c3 := Complex.continuous_conj.comp_aestronglyMeasurable h3
  have he : (fun x : Plane => fderiv ℝ (fluxQ A A' φ φ' l k) (r, x) (ex l)) =
      (fun x => conj (d2 A' φ' l l (r, x)) * (d1 A φ k (r, x) - d1 A' φ' k (r, x))) +
        fun x => conj (d1 A' φ' l (r, x)) * (d2 A φ l k (r, x) - d2 A' φ' l k (r, x) +
          Complex.I * (((A (r, x) (ex l) - A' (r, x) (ex l) : ℝ) : ℂ) * d1 A φ k (r, x))) :=
    funext fun x => fderiv_fluxQ hA hA' hφ hφ' l k ⟨hr, mem_univ x⟩
  unfold sn
  rw [he]
  refine (eLpNorm_add_le le_rfl).trans (add_le_add ?_ ?_)
  · refine (eLpNorm_mul_le' c3 h2 2 2 1).trans_eq ?_
    rw [eLpNorm_conj h3]
    rfl
  · refine (eLpNorm_mul_le' c1 h9 2 2 1).trans ?_
    rw [eLpNorm_conj h1]
    refine mul_le_mul_right ?_ _
    refine (eLpNorm_add_le one_le_two).trans (add_le_add (eLpNorm_sub_le one_le_two) ?_)
    have hI : eLpNorm (fun x : Plane => Complex.I *
        (((A (r, x) (ex l) - A' (r, x) (ex l) : ℝ) : ℂ) * d1 A φ k (r, x))) 2 volume =
        eLpNorm (fun x : Plane => ((A (r, x) (ex l) - A' (r, x) (ex l) : ℝ) : ℂ) *
          d1 A φ k (r, x)) 2 volume :=
      eLpNorm_congr_norm_ae (h8.const_mul Complex.I) h8
        (Eventually.of_forall fun x => by simp)
    refine hI.le.trans ((eLpNorm_mul_le' h7 h6 4 4 2).trans (le_of_eq ?_))
    unfold snA
    congr 1
    exact eLpNorm_congr_norm_ae h7 ((continuous_slice hr
      (hA.continuousOn.clm_apply continuousOn_const)).sub (continuous_slice hr
        (hA'.continuousOn.clm_apply continuousOn_const))).aestronglyMeasurable
      (Eventually.of_forall fun x => by simp only [Complex.norm_real])

/-- The `L¹` bound of `R_k`. -/
theorem sn_remR_le (hA : ContDiffOn ℝ ∞ A (slab T)) (hA' : ContDiffOn ℝ ∞ A' (slab T))
    (hφ : ContDiffOn ℝ ∞ φ (slab T)) (hφ' : ContDiffOn ℝ ∞ φ' (slab T)) (hr : r ∈ Ioo 0 T)
    (k : Fin 2) : sn r 1 (remR A A' φ φ' k) ≤
      ∑ l, (sn r 2 (fun z => d1 A φ l z - d1 A' φ' l z) * sn r 2 (d2 A φ l k) +
        sn r 2 (d2 A' φ' l l) * sn r 2 (fun z => d1 A φ k z - d1 A' φ' k z) +
        sn r 4 (d1 A' φ' l) * snA r A A' l * sn r 2 (d1 A φ k)) := by
  have := holder442
  have hd : ∀ j, AEStronglyMeasurable (fun x : Plane => d1 A φ j (r, x) - d1 A' φ' j (r, x))
      volume := fun j => aesm_slice hr
    ((contDiffOn_d1 hA hφ j).continuousOn.sub (contDiffOn_d1 hA' hφ' j).continuousOn)
  have h1 : ∀ j, AEStronglyMeasurable (fun x : Plane => d1 A' φ' j (r, x)) volume :=
    fun j => aesm_slice hr (contDiffOn_d1 hA' hφ' j).continuousOn
  have h3 : ∀ i j, AEStronglyMeasurable (fun x : Plane => d2 A' φ' i j (r, x)) volume :=
    fun i j => aesm_slice hr (contDiffOn_d2 hA' hφ' i j).continuousOn
  have h4 : ∀ i j, AEStronglyMeasurable (fun x : Plane => d2 A φ i j (r, x)) volume :=
    fun i j => aesm_slice hr (contDiffOn_d2 hA hφ i j).continuousOn
  have h6 : ∀ j, AEStronglyMeasurable (fun x : Plane => d1 A φ j (r, x)) volume :=
    fun j => aesm_slice hr (contDiffOn_d1 hA hφ j).continuousOn
  have h7 : ∀ l, Continuous fun x : Plane => A (r, x) (ex l) - A' (r, x) (ex l) :=
    fun l => (continuous_slice hr (hA.continuousOn.clm_apply continuousOn_const)).sub
      (continuous_slice hr (hA'.continuousOn.clm_apply continuousOn_const))
  have h7' : ∀ l, AEStronglyMeasurable
      (fun x : Plane => ((A (r, x) (ex l) - A' (r, x) (ex l) : ℝ) : ℂ)) volume :=
    fun l => (Complex.continuous_ofReal.comp (h7 l)).aestronglyMeasurable
  set t1 : Fin 2 → Plane → ℂ := fun l x =>
    conj (d1 A φ l (r, x) - d1 A' φ' l (r, x)) * d2 A φ l k (r, x) with ht1
  set t2 : Fin 2 → Plane → ℂ := fun l x =>
    conj (d2 A' φ' l l (r, x)) * (d1 A φ k (r, x) - d1 A' φ' k (r, x)) with ht2
  set t3 : Fin 2 → Plane → ℂ := fun l x => Complex.I * (conj (d1 A' φ' l (r, x)) *
    (((A (r, x) (ex l) - A' (r, x) (ex l) : ℝ) : ℂ) * d1 A φ k (r, x))) with ht3
  have m1 : ∀ l, AEStronglyMeasurable (t1 l) volume := fun l =>
    (Complex.continuous_conj.comp_aestronglyMeasurable (hd l)).mul (h4 l k)
  have m2 : ∀ l, AEStronglyMeasurable (t2 l) volume := fun l =>
    (Complex.continuous_conj.comp_aestronglyMeasurable (h3 l l)).mul (hd k)
  have m3' : ∀ l, AEStronglyMeasurable (fun x : Plane => conj (d1 A' φ' l (r, x)) *
      (((A (r, x) (ex l) - A' (r, x) (ex l) : ℝ) : ℂ) * d1 A φ k (r, x))) volume := fun l =>
    (Complex.continuous_conj.comp_aestronglyMeasurable (h1 l)).mul ((h7' l).mul (h6 k))
  have m3 : ∀ l, AEStronglyMeasurable (t3 l) volume := fun l => (m3' l).const_mul Complex.I
  have he : (fun x : Plane => remR A A' φ φ' k (r, x)) = ∑ l, (t1 l - t2 l - t3 l) := by
    funext x
    rw [Finset.sum_apply]
    rfl
  unfold sn
  rw [he]
  refine (eLpNorm_sum_le le_rfl).trans (Finset.sum_le_sum fun l _ => ?_)
  refine (eLpNorm_sub_le le_rfl).trans (add_le_add ((eLpNorm_sub_le le_rfl).trans
    (add_le_add ?_ ?_)) ?_)
  · refine (eLpNorm_mul_le' (Complex.continuous_conj.comp_aestronglyMeasurable (hd l)) (h4 l k)
      2 2 1).trans_eq ?_
    rw [eLpNorm_conj (hd l)]
  · refine (eLpNorm_mul_le' (Complex.continuous_conj.comp_aestronglyMeasurable (h3 l l)) (hd k)
      2 2 1).trans_eq ?_
    rw [eLpNorm_conj (h3 l l)]
  · have hI : eLpNorm (t3 l) 1 volume = eLpNorm (fun x : Plane => conj (d1 A' φ' l (r, x)) *
        (((A (r, x) (ex l) - A' (r, x) (ex l) : ℝ) : ℂ) * d1 A φ k (r, x))) 1 volume :=
      eLpNorm_congr_norm_ae (m3 l) (m3' l) (Eventually.of_forall fun x => by simp [ht3])
    have hm : (fun x : Plane => conj (d1 A' φ' l (r, x)) *
        (((A (r, x) (ex l) - A' (r, x) (ex l) : ℝ) : ℂ) * d1 A φ k (r, x))) =
        fun x => (conj (d1 A' φ' l (r, x)) *
          ((A (r, x) (ex l) - A' (r, x) (ex l) : ℝ) : ℂ)) * d1 A φ k (r, x) :=
      funext fun x => (mul_assoc _ _ _).symm
    have c1 := Complex.continuous_conj.comp_aestronglyMeasurable (h1 l)
    rw [hI, hm]
    refine (eLpNorm_mul_le' (c1.mul (h7' l)) (h6 k) 2 2 1).trans
      (mul_le_mul_left ((eLpNorm_mul_le' c1 (h7' l) 4 4 2).trans (le_of_eq ?_)) _)
    rw [eLpNorm_conj (h1 l)]
    unfold snA
    congr 1
    exact eLpNorm_congr_norm_ae (h7' l) (h7 l).aestronglyMeasurable
      (Eventually.of_forall fun x => by simp only [Complex.norm_real])

/-- The `L²` bound of `δP_k`. -/
theorem sn_srcP_sub_le (hA : ContDiffOn ℝ ∞ A (slab T)) (hA' : ContDiffOn ℝ ∞ A' (slab T))
    (hφ : ContDiffOn ℝ ∞ φ (slab T)) (hφ' : ContDiffOn ℝ ∞ φ' (slab T)) (hr : r ∈ Ioo 0 T)
    (k : Fin 2) : sn r 2 (fun z => srcP A φ k z - srcP A' φ' k z) ≤
      ∑ l, (sn r 2 (fun z => d1 A φ l z - d1 A' φ' l z) * sn r ⊤ (d2 A φ l k) +
        sn r ⊤ (d1 A' φ' l) * sn r 2 (fun z => d2 A φ l k z - d2 A' φ' l k z)) := by
  have hd : ∀ j, AEStronglyMeasurable (fun x : Plane => d1 A φ j (r, x) - d1 A' φ' j (r, x))
      volume := fun j => aesm_slice hr
    ((contDiffOn_d1 hA hφ j).continuousOn.sub (contDiffOn_d1 hA' hφ' j).continuousOn)
  have hdd : ∀ i j, AEStronglyMeasurable
      (fun x : Plane => d2 A φ i j (r, x) - d2 A' φ' i j (r, x)) volume := fun i j => aesm_slice hr
    ((contDiffOn_d2 hA hφ i j).continuousOn.sub (contDiffOn_d2 hA' hφ' i j).continuousOn)
  have h1 : ∀ j, AEStronglyMeasurable (fun x : Plane => d1 A' φ' j (r, x)) volume :=
    fun j => aesm_slice hr (contDiffOn_d1 hA' hφ' j).continuousOn
  have h4 : ∀ i j, AEStronglyMeasurable (fun x : Plane => d2 A φ i j (r, x)) volume :=
    fun i j => aesm_slice hr (contDiffOn_d2 hA hφ i j).continuousOn
  set t1 : Fin 2 → Plane → ℂ := fun l x =>
    conj (d1 A φ l (r, x) - d1 A' φ' l (r, x)) * d2 A φ l k (r, x) with ht1
  set t2 : Fin 2 → Plane → ℂ := fun l x =>
    conj (d1 A' φ' l (r, x)) * (d2 A φ l k (r, x) - d2 A' φ' l k (r, x)) with ht2
  have m1 : ∀ l, AEStronglyMeasurable (t1 l) volume := fun l =>
    (Complex.continuous_conj.comp_aestronglyMeasurable (hd l)).mul (h4 l k)
  have m2 : ∀ l, AEStronglyMeasurable (t2 l) volume := fun l =>
    (Complex.continuous_conj.comp_aestronglyMeasurable (h1 l)).mul (hdd l k)
  have he : (fun x : Plane => srcP A φ k (r, x) - srcP A' φ' k (r, x)) = ∑ l, (t1 l + t2 l) := by
    funext x
    rw [Finset.sum_apply]
    simp only [srcP, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [ht1, ht2, Pi.add_apply, map_sub]
    ring
  unfold sn
  rw [he]
  refine (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun l _ => ?_)
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
  · refine (eLpNorm_mul_le' (Complex.continuous_conj.comp_aestronglyMeasurable (hd l)) (h4 l k)
      2 ⊤ 2).trans_eq ?_
    rw [eLpNorm_conj (hd l)]
  · refine (eLpNorm_mul_le' (Complex.continuous_conj.comp_aestronglyMeasurable (h1 l)) (hdd l k)
      ⊤ 2 2).trans_eq ?_
    rw [eLpNorm_conj (h1 l)]

end Magnetic.HighDiffAux
