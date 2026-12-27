module

public import css_gwp.Magnetic.LinearDefs
public import css_gwp.Picard.Defs
public import css_gwp.Caloric.ExtDefs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import css_gwp.Tension.MagneticField
import css_gwp.Caloric.Slices
import css_gwp.Picard.ConnBounds.Basic
import css_gwp.Caloric.ScalarBounds
import css_gwp.Caloric.DyadicSmoothing.Envelope
import css_gwp.Caloric.DyadicSmoothing.Tools
import css_gwp.Magnetic.Heat.HeatBounds
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.Parabolic.Norms

/-!
# Section 7: estimates for the flow of a caloric extension

The bounds used for Proposition 7.5, for the smooth representative `(B, ψ)` of an `𝔈`-caloric
extension and with constants which depend only on `λ` and `S`:

* `‖ψ(s)‖_∞ ≲ s^{-1/8}`,
* `‖∇^{(n+1)} F₁₂(s)‖₂ ≲ s^{-n/2-1/8}`,
* `F₁₂(s) ∈ H^∞` with `‖F₁₂(s)‖₂ ≤ ‖F̄‖₂`,
* `B_k(s) - B_k(S) = ∫_s^S c_k ∂_{σ k} F₁₂(r) dr` with `c = (1, -1)` and `σ = (2, 1)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public noncomputable section

namespace Magnetic.CaloricBound

variable {lam S T s : ℝ} {X : FEConfig} {A : HConn} {φ : HPlane → ℂ}

/-- The magnetic field at the heat time `s`, as a function on the plane. -/
@[expose] def mag (A : HConn) (s : ℝ) (x : Plane) : ℝ := magField A (s, x)

/-- `log^{1/2} t ≤ 2 t^{1/8}` for `t ≥ 1`. -/
private lemma log_rpow_le {t : ℝ} (ht : 1 ≤ t) :
    Real.log t ^ (1 / 2 : ℝ) ≤ 2 * t ^ (1 / 8 : ℝ) := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have h1 : Real.log t ≤ 4 * t ^ (1 / 4 : ℝ) := by
    refine (Real.log_le_rpow_div ht0 (by norm_num : (0 : ℝ) < 1 / 4)).trans_eq ?_
    ring
  refine (Real.rpow_le_rpow (Real.log_nonneg ht) h1 (by norm_num)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg ht0 _), ← Real.rpow_mul ht0,
    show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
  norm_num

/-- `‖ψ(s)‖_∞ ≲ s^{-1/8}` on `(0, S]`, uniformly in the data. -/
theorem exists_scalar_bound (hlam : 0 < lam) (S : ℝ) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (Y : FEConfig) (B : HConn) (ψ : HPlane → ℂ), IsSmoothExt lam S Y B ψ → ∀ s ∈ Ioc 0 S,
      eLpNorm (fun x : Plane => ψ (s, x)) ⊤ volume ≤
        ENNReal.ofReal (M * s ^ (-(1 / 8) : ℝ)) := by
  obtain ⟨C, hC⟩ := scalar_Linfty hlam
  refine ⟨C * |S ^ (-(1 / 2) : ℝ)| * 3 * |(2 * S) ^ (1 / 8 : ℝ)|, by positivity,
    fun Y B ψ h s hs => ?_⟩
  have hS := (h.basic hlam).1
  obtain ⟨S₁, h1, h'⟩ := h.exists_longer hlam
  set S' := min S₁ (2 * S) with hS'
  have hSS' : S < S' := lt_min h1 (by linarith)
  have hS'0 : 0 < S' := hS.trans hSS'
  have hmem : MemE (1 / 2) lam S' Y := by
    have := h'.mem
    unfold MemE at this ⊢
    exact this.trans_le (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_left (by norm_num) hS'0 (min_le_left _ _)))
  obtain ⟨T, hT, hf⟩ := h'.flow
  have hsS' : s ∈ Ioo 0 S' := ⟨hs.1, hs.2.trans_lt hSS'⟩
  refine (hC (1 / 2) S' Y B ψ s le_rfl hS'0 hmem (hf.mono ((min_le_left _ _).trans hT.le))
    hsS').trans ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have ht : 1 ≤ 2 * S / s := by
    rw [one_le_div hs.1]
    linarith [hs.2]
  have hlog : Real.log (S' / s) ^ (1 / 2 : ℝ) ≤ 2 * (2 * S / s) ^ (1 / 8 : ℝ) := by
    refine (Real.rpow_le_rpow (Real.log_nonneg ?_) (Real.log_le_log (div_pos hS'0 hs.1)
      (div_le_div_of_nonneg_right (min_le_right _ _) hs.1.le)) (by norm_num)).trans
      (log_rpow_le ht)
    rw [one_le_div hs.1]
    linarith [hs.2]
  have h3 : 1 + Real.log (S' / s) ^ (1 / 2 : ℝ) ≤ 3 * (2 * S / s) ^ (1 / 8 : ℝ) := by
    have : 1 ≤ (2 * S / s) ^ (1 / 8 : ℝ) := Real.one_le_rpow ht (by norm_num)
    linarith
  have h4 : S' ^ (-(1 / 2) : ℝ) ≤ S ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hS hSS'.le (by norm_num)
  have h5 : (2 * S / s) ^ (1 / 8 : ℝ) = (2 * S) ^ (1 / 8 : ℝ) * s ^ (-(1 / 8) : ℝ) := by
    rw [Real.div_rpow (by positivity) hs.1.le, Real.rpow_neg hs.1.le, div_eq_mul_inv]
  have h0 : 0 ≤ 1 + Real.log (S' / s) ^ (1 / 2 : ℝ) := by
    have : 0 ≤ Real.log (S' / s) := Real.log_nonneg (by
      rw [one_le_div hs.1]
      linarith [hs.2])
    have := Real.rpow_nonneg this (1 / 2)
    linarith
  rw [abs_of_nonneg (Real.rpow_nonneg hS.le _),
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  calc (C : ℝ) * (S' ^ (-(1 / 2) : ℝ) * (1 + Real.log (S' / s) ^ (1 / 2 : ℝ)))
      ≤ C * (S ^ (-(1 / 2) : ℝ) * (3 * (2 * S / s) ^ (1 / 8 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h4 h3 h0 (Real.rpow_nonneg hS.le _))
          C.coe_nonneg
    _ = _ := by rw [h5]; ring

/-! ### The magnetic field -/

/-- The slices of the magnetic field are smooth. -/
theorem contDiff_mag (hf : IsCaloricFlow T X A φ) (hs : s ∈ Ioo 0 T) :
    ContDiff ℝ ∞ (mag A s) :=
  contDiff_slice (contDiffOn_magField (isOpen_slab T) hf.ym.smooth) hs

private lemma contDiff_iterD_real {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (J : List (Fin 2)) :
    ContDiff ℝ ∞ (iterD e J f : Plane → ℝ) :=
  contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ hf.contDiffOn e J)

private lemma iterD_ofReal {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (J : List (Fin 2)) (p : ℝ≥0∞) :
    eLpNorm (iterD e J fun x => (f x : ℂ)) p volume =
      eLpNorm (iterD (F := ℝ) e J f) p volume := by
  have h : iterD e J (fun x => (f x : ℂ)) = fun x => ((iterD (F := ℝ) e J f x : ℝ) : ℂ) :=
    AffineBounds.iterD_clm hf Complex.ofRealCLM J
  have hc : Continuous (iterD e J f : Plane → ℝ) := (contDiff_iterD_real hf J).continuous
  rw [h]
  exact eLpNorm_congr_norm_ae
    (Complex.continuous_ofReal.comp hc).aestronglyMeasurable hc.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Complex.norm_real])

/-- `‖∇^{(n+1)} F₁₂(s)‖₂ ≲ s^{-n/2-1/8}` on `(0, S]`, uniformly in the data. -/
theorem exists_mag_bound (hlam : 0 < lam) (S : ℝ) (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (Y : FEConfig) (B : HConn) (ψ : HPlane → ℂ), IsSmoothExt lam S Y B ψ → ∀ s ∈ Ioc 0 S,
      gradNorm (n + 1) 2 (mag B s) ≤ ENNReal.ofReal (K * s ^ (-((n : ℝ) / 2) - 1 / 8)) := by
  obtain ⟨M, hM0, hM⟩ := exists_scalar_bound hlam S
  obtain ⟨C, hC⟩ := core_magField_Lp n
  set D : ℝ := |2 * S ^ (-(1 / 2) : ℝ)| with hD
  refine ⟨C * (M * D + |S⁻¹|), by positivity, fun Y B ψ h s hs => ?_⟩
  obtain ⟨hS, hS1, -, hDY, -⟩ := h.basic hlam
  obtain ⟨S', hSS', h'⟩ := h.exists_longer hlam
  have hf := h'.toFlow
  have hsS' : s ∈ Ioo 0 S' := ⟨hs.1, hs.2.trans_lt hSS'⟩
  have h1 := hC lam S Y B ψ s 2 hlam hS h hs le_rfl
  rw [parNorm_magField_eq_sum hf.ym.smooth hsS',
    show -((2 : ℝ≥0∞)⁻¹).toReal + ((n + 1 : ℕ) : ℝ) / 2 = (n : ℝ) / 2 by
      rw [show ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 by simp]; push_cast; ring] at h1
  have e1 : ∑ J : Fin (n + 1) → Fin 2,
      eLpNorm (iterD e (List.ofFn J) fun x : Plane => (magField B (s, x) : ℂ)) 2 volume =
        gradNorm (n + 1) 2 (mag B s) :=
    Finset.sum_congr rfl fun J _ => iterD_ofReal (contDiff_mag hf hsS') _ _
  rw [e1] at h1
  set w : ℝ := s ^ (-(1 / 8) : ℝ) with hw
  have hw0 : 0 ≤ w := Real.rpow_nonneg hs.1.le _
  have hw1 : 1 ≤ w :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs.1 (hs.2.trans hS1.le) (by norm_num)
  have h2 : eLpNorm (fun x : Plane => ψ (s, x)) ⊤ volume * ∑ j, eLpNorm (Y.Dφ j) 2 volume +
      ENNReal.ofReal S⁻¹ ≤ ENNReal.ofReal ((M * D + |S⁻¹|) * w) := by
    have hDY' : ∑ j, eLpNorm (Y.Dφ j) 2 volume ≤ ENNReal.ofReal D :=
      hDY.trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
    refine (add_le_add (mul_le_mul' (hM Y B ψ h s hs) hDY') le_rfl).trans ?_
    have hD0 : 0 ≤ D := abs_nonneg _
    rw [← ENNReal.ofReal_mul (mul_nonneg hM0 hw0), abs_of_nonneg (inv_nonneg.2 hS.le),
      ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hM0 hw0) hD0) (inv_nonneg.2 hS.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left hw1 (inv_nonneg.2 hS.le)
    nlinarith only [this]
  have h3 : ENNReal.ofReal (s ^ ((n : ℝ) / 2)) * gradNorm (n + 1) 2 (mag B s) ≤
      ENNReal.ofReal (C * ((M * D + |S⁻¹|) * w)) := by
    rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    exact h1.trans (mul_le_mul_right h2 _)
  have hp : 0 < s ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hs.1 _
  have h4 : ENNReal.ofReal (s ^ (-((n : ℝ) / 2))) * ENNReal.ofReal (s ^ ((n : ℝ) / 2)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _), Real.rpow_neg hs.1.le,
      inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one]
  have h5 := mul_le_mul_right h3 (ENNReal.ofReal (s ^ (-((n : ℝ) / 2))))
  rw [← mul_assoc, h4, one_mul, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _)] at h5
  refine h5.trans_eq (congrArg _ ?_)
  rw [sub_eq_add_neg, Real.rpow_add hs.1, ← hw]
  ring

/-- `‖F₁₂(s)‖₂ ≤ ‖F̄‖₂` for `s ∈ (0, S]`. -/
theorem eLpNorm_mag_le (h : IsSmoothExt lam S X A φ) (hs : s ∈ Ioc 0 S) :
    eLpNorm (mag A s) 2 volume ≤ eLpNorm X.F 2 volume := by
  rw [show mag A s = heat s X.F from h.magField_slice hs]
  exact Heat.eLpNorm_heat_le_self X.memLp_F.aestronglyMeasurable hs.1 one_le_two

/-- `F₁₂(s) ∈ H^∞` for `s ∈ (0, S]`. -/
theorem hinf_mag (hlam : 0 < lam) (h : IsSmoothExt lam S X A φ) (hs : s ∈ Ioc 0 S) :
    Hinf (mag A s) := by
  obtain ⟨S', hSS', h'⟩ := h.exists_longer hlam
  have hsm := contDiff_mag h'.toFlow ⟨hs.1, hs.2.trans_lt hSS'⟩
  refine ⟨hsm, fun J => ?_⟩
  have hmeas : AEStronglyMeasurable (iterD e J (mag A s)) volume :=
    (contDiff_iterD_real hsm J).continuous.aestronglyMeasurable
  have h0 : ∀ n, gradNorm n 2 (mag A s) ≠ ⊤ → ∀ L : Fin n → Fin 2,
      MemLp (iterD e (List.ofFn L) (mag A s)) 2 volume := by
    intro n hn L
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_top_iff_ne_top.2 ?_)
    exact ne_top_of_le_ne_top hn (Finset.single_le_sum
      (f := fun L : Fin n → Fin 2 => eLpNorm (iterD e (List.ofFn L) (mag A s)) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ L))
  have hfin : gradNorm J.length 2 (mag A s) ≠ ⊤ := by
    cases hJ : J.length with
    | zero =>
      have : gradNorm 0 2 (mag A s) = eLpNorm (mag A s) 2 volume := by
        simp [gradNorm]
      rw [this]
      exact ne_top_of_le_ne_top X.memLp_F.eLpNorm_ne_top (eLpNorm_mag_le h hs)
    | succ n =>
      obtain ⟨K, -, hK⟩ := exists_mag_bound hlam S n
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hK X A φ h s hs)
  have := h0 J.length hfin J.get
  rwa [List.ofFn_get] at this

/-! ### The magnetic potential as an integral of the magnetic field -/

/-- The sign `c = (1, -1)` in `B_k(s) - B_k(S) = ∫_s^S c_k ∂_{σ k} F₁₂`. -/
@[expose] def sg (k : Fin 2) : ℝ := ![1, -1] k

/-- The direction `σ = (2, 1)` in `B_k(s) - B_k(S) = ∫_s^S c_k ∂_{σ k} F₁₂`. -/
@[expose] def sw (k : Fin 2) : Fin 2 := ![1, 0] k

lemma abs_sg (k : Fin 2) : ‖sg k‖ = 1 := by
  fin_cases k <;> simp [sg]

lemma sg_one : sg 1 = -sg 0 := by simp [sg]

private lemma ftc_slab {f : HPlane → ℝ} (hf : ContDiffOn ℝ ∞ f (slab T)) (hs : 0 < s)
    (hsS : s ≤ S) (hST : S < T) (x : Plane) :
    f (s, x) - f (S, x) = ∫ r in s..S, -fderiv ℝ f (r, x) es := by
  have hsub : ∀ r ∈ uIcc s S, ((r, x) : HPlane) ∈ slab T := fun r hr => by
    rw [uIcc_of_le hsS] at hr
    exact ⟨⟨hs.trans_le hr.1, hr.2.trans_lt hST⟩, mem_univ _⟩
  have hd : ∀ r ∈ uIcc s S, HasDerivAt (fun r => f (r, x)) (fderiv ℝ f (r, x) es) r := by
    intro r hr
    have hdf : DifferentiableAt ℝ f (r, x) :=
      (hf.contDiffAt ((isOpen_slab T).mem_nhds (hsub r hr))).differentiableAt (by simp)
    exact hdf.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r x))
  have hc : ContinuousOn (fun r => fderiv ℝ f (r, x) es) (uIcc s S) :=
    ((hf.continuousOn_fderiv_of_isOpen (isOpen_slab T) (by simp)).clm_apply
      continuousOn_const).comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr => hsub r hr
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  ring

private lemma fderiv_comm_slab {f : HPlane → ℝ} (hf : ContDiffOn ℝ ∞ f (slab T))
    {z : HPlane} (hz : z ∈ slab T) (u v : HPlane) :
    fderiv ℝ (fun w => fderiv ℝ f w u) z v = fderiv ℝ (fun w => fderiv ℝ f w v) z u :=
  fderiv_apply_comm ((contDiffOn_infty.1 hf 2).contDiffAt ((isOpen_slab T).mem_nhds hz)) v u

/-- `∂_s B_k = c_k' ∂_{σ k} F₁₂`: the Yang–Mills heat flow in caloric gauge. -/
private lemma fderiv_es_conn (hf : IsCaloricFlow T X A φ) {z : HPlane} (hz : z ∈ slab T)
    (k : Fin 2) :
    fderiv ℝ (fun w => A w (ex k)) z es = -(sg k * fderiv ℝ (magField A) z (ex (sw k))) := by
  have h1 := hf.ym.eq z hz k
  have h2 : curv A es (ex k) z = fderiv ℝ (fun w => A w (ex k)) z es := by
    have h0 : (fun w => A w es) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_slab T).mem_nhds hz] with w hw
      exact hf.caloric w hw
    rw [curv, h0.fderiv_eq]
    simp
  have h01 : curv A (ex 0) (ex 1) = magField A := rfl
  have h10 : curv A (ex 1) (ex 0) = fun w => -magField A w := by
    funext w
    rw [curv_antisymm]
    rfl
  have h00 : ∀ l : Fin 2, curv A (ex l) (ex l) = fun _ => 0 := fun l => by
    funext w
    simp
  rw [← h2, h1, Fin.sum_univ_two]
  fin_cases k
  · simp [h10, sg, sw, fderiv_fun_neg]
  · simp [h01, sg, sw]

/-- `∂_{σ k} F₁₂` as a derivative on heat-time × space. -/
private lemma iterD_mag_one (hf : IsCaloricFlow T X A φ) {r : ℝ} (hr : r ∈ Ioo 0 T)
    (j : Fin 2) (x : Plane) :
    iterD e [j] (mag A r) x = fderiv ℝ (magField A) (r, x) (ex j) := by
  have hF : ContDiffOn ℝ ∞ (magField A) (slab T) :=
    contDiffOn_magField (isOpen_slab T) hf.ym.smooth
  exact fderiv_slice (f := magField A) (s := r) ((hF.contDiffAt ((isOpen_slab T).mem_nhds
    ⟨hr, mem_univ x⟩)).differentiableAt (by simp)) (e j)

/-- `c_k ∂_J ∂_{σ k} F₁₂(r)` is continuous in `(r, x)` on `[s, S] × ℝ²`. -/
theorem continuousOn_mag (hf : IsCaloricFlow T X A φ) (hs : 0 < s) (hST : S < T)
    (J : List (Fin 2)) :
    ContinuousOn (fun z : ℝ × Plane => iterD e J (mag A z.1) z.2) (Icc s S ×ˢ univ) := by
  have hF : ContDiffOn ℝ ∞ (magField A) (slab T) :=
    contDiffOn_magField (isOpen_slab T) hf.ym.smooth
  have key : ∀ J : List (Fin 2), ∃ G : HPlane → ℝ, ContDiffOn ℝ ∞ G (slab T) ∧
      ∀ r ∈ Ioo 0 T, iterD e J (mag A r) = fun x => G (r, x) := by
    intro J
    induction J with
    | nil => exact ⟨magField A, hF, fun r _ => rfl⟩
    | cons j J ih =>
      obtain ⟨G, hG, hGe⟩ := ih
      refine ⟨fun z => fderiv ℝ G z (ex j),
        (hG.fderiv_of_isOpen (isOpen_slab T) (by simp)).clm_apply contDiffOn_const,
        fun r hr => ?_⟩
      funext x
      rw [iterD_cons, hGe r hr]
      exact fderiv_slice ((hG.contDiffAt ((isOpen_slab T).mem_nhds
        ⟨hr, mem_univ x⟩)).differentiableAt (by simp)) (e j)
  obtain ⟨G, hG, hGe⟩ := key J
  have hsub : Icc s S ×ˢ (univ : Set Plane) ⊆ slab T := fun z hz =>
    ⟨⟨hs.trans_le hz.1.1, hz.1.2.trans_lt hST⟩, mem_univ _⟩
  refine (hG.continuousOn.mono hsub).congr fun z hz => ?_
  exact congrFun (hGe z.1 (hsub hz).1) z.2

/-- `B_k(s) - B_k(S) = ∫_s^S c_k ∂_{σ k} F₁₂(r) dr`. -/
theorem conn_sub_eq (hf : IsCaloricFlow T X A φ) (hs : 0 < s) (hsS : s ≤ S) (hST : S < T)
    (k : Fin 2) (x : Plane) :
    A (s, x) (ex k) - A (S, x) (ex k) = ∫ r in s..S, sg k * iterD e [sw k] (mag A r) x := by
  have ha : ContDiffOn ℝ ∞ (fun w => A w (ex k)) (slab T) := hf.ym.smooth.clm_apply
    contDiffOn_const
  rw [ftc_slab ha hs hsS hST x]
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le hsS] at hr
  have hrT : r ∈ Ioo 0 T := ⟨hs.trans_le hr.1, hr.2.trans_lt hST⟩
  have hz : ((r, x) : HPlane) ∈ slab T := ⟨hrT, mem_univ x⟩
  simp only [fderiv_es_conn hf hz, iterD_mag_one hf hrT, neg_neg]

/-- `∂_j (B_k(s) - B_k(S)) = ∫_s^S c_k ∂_j ∂_{σ k} F₁₂(r) dr`. -/
theorem fderiv_conn_sub_eq (hf : IsCaloricFlow T X A φ) (hs : 0 < s) (hsS : s ≤ S)
    (hST : S < T) (k j : Fin 2) (x : Plane) :
    fderiv ℝ (fun y : Plane => A (s, y) (ex k) - A (S, y) (ex k)) x (e j) =
      ∫ r in s..S, sg k * iterD e [j, sw k] (mag A r) x := by
  have ha : ContDiffOn ℝ ∞ (fun w => A w (ex k)) (slab T) := hf.ym.smooth.clm_apply
    contDiffOn_const
  set g : HPlane → ℝ := fun z => fderiv ℝ (fun w => A w (ex k)) z (ex j) with hg
  have hgs : ContDiffOn ℝ ∞ g (slab T) :=
    (ha.fderiv_of_isOpen (isOpen_slab T) (by simp)).clm_apply contDiffOn_const
  have hsI : s ∈ Ioo 0 T := ⟨hs, hsS.trans_lt hST⟩
  have hSI : S ∈ Ioo 0 T := ⟨hs.trans_le hsS, hST⟩
  have hsl : ∀ r ∈ Ioo 0 T, DifferentiableAt ℝ (fun y : Plane => A (r, y) (ex k)) x :=
    fun r hr => ((contDiff_slice ha hr).differentiable (by simp)) x
  have hgx : ∀ r ∈ Ioo 0 T, fderiv ℝ (fun y : Plane => A (r, y) (ex k)) x (e j) = g (r, x) :=
    fun r hr => fderiv_slice (f := fun w => A w (ex k)) (s := r)
      ((ha.contDiffAt ((isOpen_slab T).mem_nhds
      ⟨hr, mem_univ x⟩)).differentiableAt (by simp)) (e j)
  rw [fderiv_fun_sub (hsl s hsI) (hsl S hSI), sub_apply, hgx s hsI, hgx S hSI,
    ftc_slab hgs hs hsS hST x]
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le hsS] at hr
  have hrT : r ∈ Ioo 0 T := ⟨hs.trans_le hr.1, hr.2.trans_lt hST⟩
  have hz : ((r, x) : HPlane) ∈ slab T := ⟨hrT, mem_univ x⟩
  have hF : ContDiffOn ℝ ∞ (magField A) (slab T) :=
    contDiffOn_magField (isOpen_slab T) hf.ym.smooth
  have h1 : fderiv ℝ g (r, x) es =
      fderiv ℝ (fun w => fderiv ℝ (fun u => A u (ex k)) w es) (r, x) (ex j) :=
    fderiv_comm_slab ha hz (ex j) es
  have h2 : (fun w => fderiv ℝ (fun u => A u (ex k)) w es) =ᶠ[𝓝 (r, x)]
      fun w => -(sg k * fderiv ℝ (magField A) w (ex (sw k))) := by
    filter_upwards [(isOpen_slab T).mem_nhds hz] with w hw
    exact fderiv_es_conn hf hw k
  have hd : DifferentiableAt ℝ (fun w => fderiv ℝ (magField A) w (ex (sw k))) (r, x) :=
    (((hF.fderiv_of_isOpen (m := ∞) (isOpen_slab T) (by simp)).clm_apply
      contDiffOn_const).contDiffAt ((isOpen_slab T).mem_nhds hz)).differentiableAt (by simp)
  have h3 : iterD e [j, sw k] (mag A r) x =
      fderiv ℝ (fun w => fderiv ℝ (magField A) w (ex (sw k))) (r, x) (ex j) := by
    have e1 : iterD e [sw k] (mag A r) =
        fun y => fderiv ℝ (magField A) (r, y) (ex (sw k)) :=
      funext fun y => iterD_mag_one hf hrT (sw k) y
    change fderiv ℝ (iterD e [sw k] (mag A r)) x (e j) = _
    rw [e1]
    exact fderiv_slice (f := fun w => fderiv ℝ (magField A) w (ex (sw k))) (s := r) hd (e j)
  simp only [h1, h2.fderiv_eq, fderiv_fun_neg, fderiv_const_mul hd, neg_apply, smul_apply,
    smul_eq_mul, neg_neg, h3]

end Magnetic.CaloricBound
