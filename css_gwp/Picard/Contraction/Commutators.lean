module

public import css_gwp.Picard.Contraction.PotentialMain
import css_gwp.Picard.Fields
import css_gwp.Picard.Fields.Calc
import css_gwp.Picard.Differences

/-!
# The difference of the commutators

The pointwise bound for `[𝐃_k, schrOp]` applied to the two iterates, minus one another (Lemma C.10
of the paper).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.Contraction

/-- `‖α X - α' X'‖ ≤ d M + A e`. -/
theorem norm_mul_sub_mul_le {α α' X X' : ℂ} {d M A e : ℝ} (h1 : ‖α - α'‖ ≤ d) (h2 : ‖X‖ ≤ M)
    (h3 : ‖α'‖ ≤ A) (h4 : ‖X - X'‖ ≤ e) : ‖α * X - α' * X'‖ ≤ d * M + A * e := by
  have e1 : α * X - α' * X' = (α - α') * X + α' * (X - X') := by ring
  rw [e1]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
  · rw [norm_mul]
    exact mul_le_mul h3 h4 (norm_nonneg _) ((norm_nonneg _).trans h3)

/-- `‖eps j k‖ ≤ 1`. -/
theorem norm_eps_le (j k : Fin 2) : ‖eps j k‖ ≤ 1 := by
  unfold eps
  split_ifs <;> simp

/-- The pointwise structure of the difference of two commutators. -/
theorem norm_comm_sub_le {F F' K K' g g' f f' m m' dg dg' ψ θ : Fin 2 → ℂ} {ψ0 θ0 : ℂ}
    (k : Fin 2) {M A lam dK dg0 df u : ℝ} {dm dgg v : Fin 2 → ℝ} {ε : Fin 2 → ℂ}
    (hε : ∀ j, ‖ε j‖ ≤ 1)
    (hF : F k = K k + g k) (hF' : F' k = K' k + g' k)
    (hK : ‖K k - K' k‖ ≤ dK) (hg : ‖g k - g' k‖ ≤ dg0) (hA : ‖K' k + g' k‖ ≤ A)
    (hf : ∀ j, ‖f j - f' j‖ ≤ df) (hf' : ∀ j, ‖f' j‖ ≤ A)
    (hm : ∀ j, ‖m j - m' j‖ ≤ dm j) (hdg : ∀ j, ‖dg j - dg' j‖ ≤ dgg j)
    (hmg : ∀ j, ‖m' j + dg' j‖ ≤ A) (hm' : ‖m' k‖ ≤ A)
    (hψ : ∀ j, ‖ψ j‖ ≤ M) (hψ0 : ‖ψ0‖ ≤ M) (hv : ∀ j, ‖ψ j - θ j‖ ≤ v j)
    (hu : ‖ψ0 - θ0‖ ≤ u) :
    ‖F k * ψ0 - F' k * θ0 + ∑ j, (2 * Complex.I * ε j * (f j * ψ j - f' j * θ j) +
        Complex.I * ε j * ((-(m j + dg j)) * ψ0 - (-(m' j + dg' j)) * θ0)) -
        ((-(lam : ℂ) * m k) * ψ0 - (-(lam : ℂ) * m' k) * θ0)‖ ≤
      (dK + dg0) * M + A * u + ∑ j, (2 * (df * M + A * v j) + ((dm j + dgg j) * M + A * u)) +
        |lam| * (dm k * M + A * u) := by
  have t1 : ‖F k * ψ0 - F' k * θ0‖ ≤ (dK + dg0) * M + A * u := by
    refine norm_mul_sub_mul_le ?_ hψ0 (hF' ▸ hA) hu
    rw [hF, hF', add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add hK hg)
  have t2 : ∀ j, ‖2 * Complex.I * ε j * (f j * ψ j - f' j * θ j)‖ ≤ 2 * (df * M + A * v j) := by
    intro j
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat, mul_one]
    refine mul_le_mul ?_ (norm_mul_sub_mul_le (hf j) (hψ j) (hf' j) (hv j)) (norm_nonneg _)
      zero_le_two
    exact (mul_le_mul_of_nonneg_left (hε j) zero_le_two).trans_eq (mul_one _)
  have t3 : ∀ j, ‖Complex.I * ε j * ((-(m j + dg j)) * ψ0 - (-(m' j + dg' j)) * θ0)‖ ≤
      (dm j + dgg j) * M + A * u := by
    intro j
    have h : ‖(-(m j + dg j)) * ψ0 - (-(m' j + dg' j)) * θ0‖ ≤ (dm j + dgg j) * M + A * u := by
      refine norm_mul_sub_mul_le ?_ hψ0 ((norm_neg _).trans_le (hmg j)) hu
      rw [neg_sub_neg, norm_sub_rev, add_sub_add_comm]
      exact (norm_add_le _ _).trans (add_le_add (hm j) (hdg j))
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
    exact (mul_le_mul_of_nonneg_right (hε j) (norm_nonneg _)).trans ((one_mul _).trans_le h)
  have t4 : ‖(-(lam : ℂ) * m k) * ψ0 - (-(lam : ℂ) * m' k) * θ0‖ ≤
      |lam| * (dm k * M + A * u) := by
    have e1 : (-(lam : ℂ) * m k) * ψ0 - (-(lam : ℂ) * m' k) * θ0 =
        -(lam : ℂ) * (m k * ψ0 - m' k * θ0) := by ring
    rw [e1, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_mul_sub_mul_le (hm k) hψ0 hm' hu) (abs_nonneg _)
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)))) t4)
  exact (norm_add_le _ _).trans (add_le_add (t2 j) (t3 j))

/-- `Re(φ̄ 𝐃_j φ) = Re(φ̄ ∂_j φ)`, so `∂_j ρ = -Re(φ̄ 𝐃_j φ)`. -/
theorem fderiv_chargeField {a : Pot} {φ : HPlane → ℂ} {z : HPlane} (hφ : DifferentiableAt ℝ φ z)
    (j : Fin 2) : fderiv ℝ (chargeField φ) z (ex j) = -moment a φ j z := by
  have h := ((hφ.hasFDerivAt.norm_sq).const_sub 1).const_smul (2⁻¹ : ℝ)
  have e1 : chargeField φ = (2⁻¹ : ℝ) • fun y => 1 - ‖φ y‖ ^ 2 := by
    funext y
    simp only [chargeField, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e1, h.fderiv]
  have h2 : inner ℝ (φ z) (fderiv ℝ φ z (ex j)) = moment a φ j z := by
    have h3 : (conj (φ z) * (Complex.I * (spConn a z (ex j) : ℂ) * φ z)).re = 0 := by
      have : conj (φ z) * (Complex.I * (spConn a z (ex j) : ℂ) * φ z) =
          Complex.I * ((spConn a z (ex j) * Complex.normSq (φ z) : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
        ring
      rw [this, Complex.I_mul_re, Complex.ofReal_im, neg_zero]
    rw [moment, covD, mul_sub, Complex.sub_re, h3, sub_zero, Complex.inner, mul_comm]
  simp only [smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, h2, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

variable {lam T : ℝ} {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ}
  {a adf acf : Pot} {φ ψ : HPlane → ℂ}

/-- The curvature of an iterate. -/
theorem curv_step (h : IterationStep lam T X₀ aI φI a φ adf acf ψ) (k j : Fin 2) :
    ∀ z ∈ slab T, curv (spConn (hat adf acf)) (ex k) (ex j) z =
      eps k j * (chargeField φ z - gaussI aI φI z.2) := by
  intro z hz
  have h01 := iterate_curv h z hz
  rw [magField] at h01
  have key : ∀ i l : Fin 2, curv (spConn (hat adf acf)) (ex i) (ex l) z =
      fderiv ℝ (hat adf acf l) z (ex i) - fderiv ℝ (hat adf acf i) z (ex l) := fun i l =>
    congrFun (curv_spConn_ex _ i l) z
  rw [key] at h01 ⊢
  fin_cases k <;> fin_cases j <;> simp [eps] <;> linarith

/-- The derivative of the curvature of an iterate. -/
theorem fderiv_curv_step (h : IterationStep lam T X₀ aI φI a φ adf acf ψ) (k j : Fin 2)
    {z : HPlane} (hz : z ∈ slab T) :
    fderiv ℝ (curv (spConn (hat adf acf)) (ex k) (ex j)) z (ex j) =
      eps k j * (-(moment a φ j z + fderiv ℝ (gaussI aI φI) z.2 (e j))) := by
  have hφ := differentiableAt_of_isOpen (isOpen_slab_picard T) h.contDiffOn_old hz
  have hG : Differentiable ℝ (gaussI aI φI) :=
    (h.datum.hinf_gaussI h.back).1.differentiable (by simp)
  have hGz : DifferentiableAt ℝ (fun w : HPlane => gaussI aI φI w.2) z :=
    (hG _).comp z differentiableAt_snd
  have hρ : DifferentiableAt ℝ (chargeField φ) z := by
    have : chargeField φ = fun w => (1 - ‖φ w‖ ^ 2) / 2 := rfl
    rw [this]
    simp only [div_eq_mul_inv]
    exact ((hφ.norm_sq ℝ).const_sub (1 : ℝ)).mul_const _
  have heq : curv (spConn (hat adf acf)) (ex k) (ex j) =ᶠ[𝓝 z]
      fun w => eps k j * (chargeField φ w - gaussI aI φI w.2) := by
    filter_upwards [(isOpen_slab_picard T).mem_nhds hz] with w hw
    exact curv_step h k j w hw
  rw [heq.fderiv_eq, fderiv_const_mul (by exact hρ.sub hGz), smul_apply,
    smul_eq_mul, fderiv_fun_sub hρ hGz, sub_apply, fderiv_chargeField (a := a) hφ,
    fderiv_comp_snd_ex (hG _)]
  ring

/-- The derivative of the potential. -/
theorem fderiv_higgsV {z : HPlane} (hφ : DifferentiableAt ℝ φ z) (k : Fin 2) :
    fderiv ℝ (higgsV lam φ) z (ex k) = -lam * moment a φ k z := by
  have e1 : higgsV lam φ = fun w => lam * chargeField φ w := by
    funext w
    simp only [higgsV, chargeField]
    ring
  have hρ : DifferentiableAt ℝ (chargeField φ) z := by
    have : chargeField φ = fun w => (1 - ‖φ w‖ ^ 2) / 2 := rfl
    rw [this]
    simp only [div_eq_mul_inv]
    exact ((hφ.norm_sq ℝ).const_sub (1 : ℝ)).mul_const _
  rw [e1, fderiv_const_mul hρ, smul_apply, smul_eq_mul,
    fderiv_chargeField (a := a) hφ]
  ring

namespace Pair

variable {M N : ℝ} {bI : Fin 2 → Plane → ℝ} {χI : Plane → ℂ} {b bdf bcf : Pot}
  {χ θ : HPlane → ℂ}
  (P : Pair lam T M N X₀ aI φI a adf acf φ ψ bI χI b bdf bcf χ θ)

include P

/-- The difference of the two commutators, bounded pointwise. -/
theorem comm_sub_le {A Cs : ℝ} (hA : 3 * M ^ 2 + Cs * (3 * N) ≤ A) (hCs : 0 ≤ Cs)
    (hsup : ∀ x, |gaussI bI χI x| ≤ Cs * (3 * N))
    (hsupd : ∀ j x, |fderiv ℝ (gaussI bI χI) x (e j)| ≤ Cs * (3 * N))
    {r : ℝ} (hr : r ∈ Ioo 0 T) (hn : SliceBnd M (hat adf acf) ψ r)
    (k : Fin 2) (x : Plane) :
    ‖schrComm (hat adf acf) (higgsV lam φ) k ψ (r, x) -
        schrComm (hat bdf bcf) (higgsV lam χ) k θ (r, x)‖ ≤
      (9 + |lam|) * (M ^ 2 + A) *
        ((‖φ (r, x) - χ (r, x)‖ + ∑ j, ‖covD (spConn a) (ex j) φ (r, x) -
            covD (spConn b) (ex j) χ (r, x)‖) +
          (|gaussI aI φI x - gaussI bI χI x| +
            ∑ j, |fderiv ℝ (gaussI aI φI) x (e j) - fderiv ℝ (gaussI bI χI) x (e j)|) +
          (‖ψ (r, x) - θ (r, x)‖ + ∑ j, ‖covD (spConn (hat adf acf)) (ex j) ψ (r, x) -
            covD (spConn (hat bdf bcf)) (ex j) θ (r, x)‖)) := by
  have z : ((r, x) : HPlane) ∈ slab T := ⟨hr, mem_univ _⟩
  have hb := P.bnd r hr
  have hb' := P.bnd' r hr
  have hM := P.M_nonneg
  have hM1 := P.one_le_M
  have hN := P.N_nonneg
  have hMM : M ≤ M ^ 2 := le_self_pow₀ hM1 two_ne_zero
  have h1M : 1 ≤ M ^ 2 := one_le_pow₀ hM1
  have hA0 : 0 ≤ A := le_trans (by positivity) hA
  set u0 := ‖φ (r, x) - χ (r, x)‖ with hu0
  set d : Fin 2 → ℝ := fun j => ‖covD (spConn a) (ex j) φ (r, x) -
    covD (spConn b) (ex j) χ (r, x)‖ with hd
  set g0 := |gaussI aI φI x - gaussI bI χI x| with hg0
  set g1 : Fin 2 → ℝ := fun j => |fderiv ℝ (gaussI aI φI) x (e j) -
    fderiv ℝ (gaussI bI χI) x (e j)| with hg1
  set u := ‖ψ (r, x) - θ (r, x)‖ with hu
  set v : Fin 2 → ℝ := fun j => ‖covD (spConn (hat adf acf)) (ex j) ψ (r, x) -
    covD (spConn (hat bdf bcf)) (ex j) θ (r, x)‖ with hv
  -- the currents and the moments of the previous iterates
  have hmom : ∀ (c : Pot) (f : HPlane → ℂ), SliceBnd M c f r → ∀ j,
      |moment c f j (r, x)| ≤ M ^ 2 ∧ |current (spConn c) f (ex j) (r, x)| ≤ M ^ 2 := by
    intro c f hf j
    have h : ‖conj (f (r, x)) * covD (spConn c) (ex j) f (r, x)‖ ≤ M ^ 2 := by
      rw [norm_mul, Complex.norm_conj, sq]
      exact mul_le_mul (hf.φ_le x) (hf.D_le j x) (norm_nonneg _) hM
    exact ⟨(Complex.abs_re_le_norm _).trans h, (Complex.abs_im_le_norm _).trans h⟩
  have hdiff : ∀ j, ‖conj (φ (r, x)) * covD (spConn a) (ex j) φ (r, x) -
      conj (χ (r, x)) * covD (spConn b) (ex j) χ (r, x)‖ ≤ M * u0 + M * d j := by
    intro j
    have h := norm_mul_sub_mul_le (α := conj (φ (r, x))) (α' := conj (χ (r, x)))
      (X := covD (spConn a) (ex j) φ (r, x)) (X' := covD (spConn b) (ex j) χ (r, x))
      (d := u0) (M := M) (A := M) (e := d j)
      (by rw [← map_sub, Complex.norm_conj]) (hb.D_le j x)
      (by rw [Complex.norm_conj]; exact hb'.φ_le x) le_rfl
    rwa [mul_comm u0] at h
  have hdm : ∀ j, |moment a φ j (r, x) - moment b χ j (r, x)| ≤ M * u0 + M * d j := fun j => by
    rw [moment, moment, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hdiff j)
  have hdJ : ∀ j, |current (spConn a) φ (ex j) (r, x) - current (spConn b) χ (ex j) (r, x)| ≤
      M * u0 + M * d j := fun j => by
    rw [current, current, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (hdiff j)
  have hK : ∀ (c : Pot) (f : HPlane → ℂ), SliceBnd M c f r → |fluxK c f k (r, x)| ≤ 3 * M ^ 2 := by
    intro c f hf
    have h1 : ∀ j, |eps k j * current (spConn c) f (ex j) (r, x)| ≤ M ^ 2 := fun j => by
      rw [abs_mul]
      refine le_trans (mul_le_mul ?_ (hmom c f hf j).2 (abs_nonneg _) zero_le_one) (one_mul _).le
      exact norm_eps_le k j
    rw [fluxK, Fin.sum_univ_two]
    have h2 := abs_add_le (eps k 0 * current (spConn c) f (ex 0) (r, x))
      (eps k 1 * current (spConn c) f (ex 1) (r, x))
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith [h1 0, h1 1, (hmom c f hf k).1]
  have hdK : |fluxK a φ k (r, x) - fluxK b χ k (r, x)| ≤
      3 * M * u0 + M * (d 0 + d 1) + M * d k := by
    have h1 : ∀ j, |eps k j * (current (spConn a) φ (ex j) (r, x) -
        current (spConn b) χ (ex j) (r, x))| ≤ M * u0 + M * d j := fun j => by
      rw [abs_mul]
      refine le_trans (mul_le_mul ?_ (hdJ j) (abs_nonneg _) zero_le_one) (one_mul _).le
      exact norm_eps_le k j
    have e1 : fluxK a φ k (r, x) - fluxK b χ k (r, x) =
        -(eps k 0 * (current (spConn a) φ (ex 0) (r, x) - current (spConn b) χ (ex 0) (r, x)) +
          eps k 1 * (current (spConn a) φ (ex 1) (r, x) - current (spConn b) χ (ex 1) (r, x))) +
          (moment a φ k (r, x) - moment b χ k (r, x)) := by
      simp only [fluxK, Fin.sum_univ_two]
      ring
    have h2 := abs_add_le
      (eps k 0 * (current (spConn a) φ (ex 0) (r, x) - current (spConn b) χ (ex 0) (r, x)))
      (eps k 1 * (current (spConn a) φ (ex 1) (r, x) - current (spConn b) χ (ex 1) (r, x)))
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith [h1 0, h1 1, hdm k]
  have hdρ : |chargeField φ (r, x) - chargeField χ (r, x)| ≤ M * u0 := by
    have e1 : chargeField φ (r, x) - chargeField χ (r, x) =
        (‖χ (r, x)‖ - ‖φ (r, x)‖) * ((‖χ (r, x)‖ + ‖φ (r, x)‖) / 2) := by
      simp only [chargeField]
      ring
    rw [e1, abs_mul, mul_comm M]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg _)
    · rw [abs_sub_comm]
      exact abs_norm_sub_norm_le _ _
    · rw [abs_of_nonneg (by positivity)]
      linarith [hb.φ_le x, hb'.φ_le x]
  have hρ' : |chargeField χ (r, x)| ≤ M ^ 2 := by
    have h := hb'.φ_le x
    have h' : ‖χ (r, x)‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [chargeField, abs_le]
    constructor <;> nlinarith [sq_nonneg ‖χ (r, x)‖]
  -- the four terms
  have hn' : ∀ (c : Pot) (j : Fin 2), curv (dtConn c) es (ex j) = curv (dtConn c) es (ex j) :=
    fun _ _ => rfl
  have key := norm_comm_sub_le (k := k) (M := M) (A := A) (lam := lam)
    (F := fun j => (curv (dtConn (hat adf acf)) es (ex j) (r, x) : ℂ))
    (F' := fun j => (curv (dtConn (hat bdf bcf)) es (ex j) (r, x) : ℂ))
    (K := fun j => (fluxK a φ j (r, x) : ℂ)) (K' := fun j => (fluxK b χ j (r, x) : ℂ))
    (g := fun j => (fderiv ℝ (gaussI aI φI) x (e j) : ℂ))
    (g' := fun j => (fderiv ℝ (gaussI bI χI) x (e j) : ℂ))
    (f := fun _ => ((chargeField φ (r, x) - gaussI aI φI x : ℝ) : ℂ))
    (f' := fun _ => ((chargeField χ (r, x) - gaussI bI χI x : ℝ) : ℂ))
    (m := fun j => (moment a φ j (r, x) : ℂ)) (m' := fun j => (moment b χ j (r, x) : ℂ))
    (dg := fun j => (fderiv ℝ (gaussI aI φI) x (e j) : ℂ))
    (dg' := fun j => (fderiv ℝ (gaussI bI χI) x (e j) : ℂ))
    (ψ := fun j => covD (spConn (hat adf acf)) (ex j) ψ (r, x))
    (θ := fun j => covD (spConn (hat bdf bcf)) (ex j) θ (r, x))
    (ψ0 := ψ (r, x)) (θ0 := θ (r, x))
    (ε := fun j => (eps k j : ℂ)) (dK := 3 * M * u0 + M * (d 0 + d 1) + M * d k)
    (dg0 := g1 k) (df := M * u0 + g0) (u := u) (dm := fun j => M * u0 + M * d j) (dgg := g1)
    (v := v)
    (fun j => by
      rw [Complex.norm_real]
      exact norm_eps_le k j)
    (by
      rw [iterate_electric P.step P.prev _ z k, Complex.ofReal_add])
    (by
      rw [iterate_electric P.step' P.prev' _ z k, Complex.ofReal_add])
    (by
      rw [← Complex.ofReal_sub, Complex.norm_real]
      exact hdK)
    (by
      rw [← Complex.ofReal_sub, Complex.norm_real]
      exact le_rfl)
    (by
      rw [← Complex.ofReal_add, Complex.norm_real]
      refine (abs_add_le _ _).trans (le_trans (add_le_add (hK b χ hb') (hsupd k x)) hA))
    (fun j => by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sub_sub_sub_comm]
      exact (abs_sub _ _).trans (add_le_add hdρ le_rfl))
    (fun j => by
      rw [Complex.norm_real]
      refine (abs_sub _ _).trans (le_trans (add_le_add hρ' (hsup x)) (le_trans ?_ hA))
      linarith [sq_nonneg M])
    (fun j => by
      rw [← Complex.ofReal_sub, Complex.norm_real]
      exact hdm j)
    (fun j => by
      rw [← Complex.ofReal_sub, Complex.norm_real]
      exact le_rfl)
    (fun j => by
      rw [← Complex.ofReal_add, Complex.norm_real]
      refine (abs_add_le _ _).trans (le_trans (add_le_add (hmom b χ hb' j).1 (hsupd j x))
        (le_trans ?_ hA))
      linarith [sq_nonneg M])
    (by
      rw [Complex.norm_real]
      refine (hmom b χ hb' k).1.trans (le_trans ?_ hA)
      have : 0 ≤ Cs * (3 * N) := by positivity
      linarith [sq_nonneg M])
    (fun j => hn.D_le j x) (hn.φ_le x) (fun _ => le_rfl) le_rfl
  have hexp : schrComm (hat adf acf) (higgsV lam φ) k ψ (r, x) -
      schrComm (hat bdf bcf) (higgsV lam χ) k θ (r, x) =
      (curv (dtConn (hat adf acf)) es (ex k) (r, x) : ℂ) * ψ (r, x) -
        (curv (dtConn (hat bdf bcf)) es (ex k) (r, x) : ℂ) * θ (r, x) +
      ∑ j, (2 * Complex.I * (eps k j : ℂ) *
          (((chargeField φ (r, x) - gaussI aI φI x : ℝ) : ℂ) *
              covD (spConn (hat adf acf)) (ex j) ψ (r, x) -
            ((chargeField χ (r, x) - gaussI bI χI x : ℝ) : ℂ) *
              covD (spConn (hat bdf bcf)) (ex j) θ (r, x)) +
        Complex.I * (eps k j : ℂ) *
          ((-((moment a φ j (r, x) : ℂ) + (fderiv ℝ (gaussI aI φI) x (e j) : ℂ))) * ψ (r, x) -
            (-((moment b χ j (r, x) : ℂ) + (fderiv ℝ (gaussI bI χI) x (e j) : ℂ))) *
              θ (r, x))) -
      ((-(lam : ℂ) * (moment a φ k (r, x) : ℂ)) * ψ (r, x) -
        (-(lam : ℂ) * (moment b χ k (r, x) : ℂ)) * θ (r, x)) := by
    have hφd := differentiableAt_of_isOpen (isOpen_slab_picard T) P.step.contDiffOn_old z
    have hχd := differentiableAt_of_isOpen (isOpen_slab_picard T) P.step'.contDiffOn_old z
    unfold schrComm
    rw [fderiv_higgsV (a := a) hφd, fderiv_higgsV (a := b) hχd]
    simp only [Fin.sum_univ_two, curv_step P.step _ _ _ z, curv_step P.step' _ _ _ z,
      fderiv_curv_step P.step _ _ z, fderiv_curv_step P.step' _ _ z]
    push_cast
    ring
  rw [hexp]
  refine key.trans ?_
  have hu00 : 0 ≤ u0 := norm_nonneg _
  have hd0 : ∀ j, 0 ≤ d j := fun j => norm_nonneg _
  have hg00 : 0 ≤ g0 := abs_nonneg _
  have hg10 : ∀ j, 0 ≤ g1 j := fun j => abs_nonneg _
  have hu0' : 0 ≤ u := norm_nonneg _
  have hv0 : ∀ j, 0 ≤ v j := fun j => norm_nonneg _
  have hdk : d k ≤ d 0 + d 1 := by
    fin_cases k <;> simp [hd0]
  have hg1k : g1 k ≤ g1 0 + g1 1 := by
    fin_cases k <;> simp [hg10]
  simp only [Fin.sum_univ_two]
  set s := u0 + (d 0 + d 1) with hs
  set gg := g0 + (g1 0 + g1 1) with hgg
  set t := u + (v 0 + v 1) with ht
  have hs0 : 0 ≤ s := by rw [hs]; linarith [hd0 0, hd0 1]
  have hgg0 : 0 ≤ gg := by rw [hgg]; linarith [hg10 0, hg10 1]
  have ht0 : 0 ≤ t := by rw [ht]; linarith [hv0 0, hv0 1]
  set P2 := M ^ 2 + A with hP2
  have hP20 : 0 ≤ P2 := by rw [hP2]; positivity
  have hdK' : 3 * M * u0 + M * (d 0 + d 1) + M * d k ≤ 3 * M * s := by
    have h1 := mul_le_mul_of_nonneg_left hdk hM
    have h2 : 0 ≤ M * (d 0 + d 1) := mul_nonneg hM (add_nonneg (hd0 0) (hd0 1))
    rw [hs]
    nlinarith only [h1, h2]
  have hdmk : M * u0 + M * d k ≤ M * s := by
    rw [hs, mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hdk hM)
  have e1 : (3 * M * u0 + M * (d 0 + d 1) + M * d k + g1 k) * M ≤
      3 * (M ^ 2 * s) + M * (g1 0 + g1 1) := by
    refine (mul_le_mul_of_nonneg_right (add_le_add hdK' hg1k) hM).trans_eq ?_
    ring
  have e2 : (M * u0 + M * d k) * M ≤ M ^ 2 * s :=
    (mul_le_mul_of_nonneg_right hdmk hM).trans_eq (by ring)
  have e3 : |lam| * ((M * u0 + M * d k) * M + A * u) ≤ |lam| * (P2 * s + P2 * t) := by
    refine mul_le_mul_of_nonneg_left (add_le_add (e2.trans ?_) ?_) (abs_nonneg _)
    · exact mul_le_mul_of_nonneg_right (by rw [hP2]; linarith) hs0
    · refine mul_le_mul (by rw [hP2]; linarith [sq_nonneg M]) ?_ hu0' hP20
      rw [ht]
      linarith [hv0 0, hv0 1]
  have e4 : 3 * (M ^ 2 * s) + M * (g1 0 + g1 1) + A * u +
      (2 * ((M * u0 + g0) * M + A * v 0) + ((M * u0 + M * d 0 + g1 0) * M + A * u) +
        (2 * ((M * u0 + g0) * M + A * v 1) + ((M * u0 + M * d 1 + g1 1) * M + A * u))) =
      M ^ 2 * (3 * s + 6 * u0 + (d 0 + d 1)) + M * (4 * g0 + 2 * (g1 0 + g1 1)) +
        A * (3 * u + 2 * (v 0 + v 1)) := by ring
  have e5 : M ^ 2 * (3 * s + 6 * u0 + (d 0 + d 1)) ≤ P2 * (9 * s) := by
    refine mul_le_mul (by rw [hP2]; linarith) ?_ ?_ hP20
    · rw [hs]
      linarith [hd0 0, hd0 1]
    · linarith [hd0 0, hd0 1]
  have e6 : M * (4 * g0 + 2 * (g1 0 + g1 1)) ≤ P2 * (4 * gg) := by
    refine mul_le_mul (by rw [hP2]; linarith) ?_ ?_ hP20
    · rw [hgg]
      linarith [hg10 0, hg10 1]
    · linarith [hg10 0, hg10 1]
  have e7 : A * (3 * u + 2 * (v 0 + v 1)) ≤ P2 * (3 * t) := by
    refine mul_le_mul (by rw [hP2]; linarith [sq_nonneg M]) ?_ ?_ hP20
    · rw [ht]
      linarith [hv0 0, hv0 1]
    · linarith [hv0 0, hv0 1]
  have fin : P2 * (9 * s) + P2 * (4 * gg) + P2 * (3 * t) + |lam| * (P2 * s + P2 * t) ≤
      (9 + |lam|) * P2 * (s + gg + t) := by
    have h1 : 0 ≤ |lam| * (P2 * gg) := mul_nonneg (abs_nonneg _) (mul_nonneg hP20 hgg0)
    have h2 : 0 ≤ P2 * gg := mul_nonneg hP20 hgg0
    have h3 : 0 ≤ P2 * t := mul_nonneg hP20 ht0
    nlinarith only [h1, h2, h3]
  linarith only [e1, e3, e4, e5, e6, e7, fin]

end Pair

end Magnetic.Contraction
