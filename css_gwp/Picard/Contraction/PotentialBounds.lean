module

public import css_gwp.Picard.Contraction.Potential
import css_gwp.Picard.Fields.Calc
import css_gwp.Caloric.DivCurl
import css_gwp.Magnetic.Analysis.WeakDeriv.Basic

/-!
# Bounds for the difference of two magnetic potentials

`‖w‖₂ ≲ D₀ + T D` for `w = Â - B̂`, `‖div w‖₂` is integrable in time with the same bound, and `‖w‖₄`
is controlled (Lemma C.10 of the paper).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.Contraction

namespace Pair

variable {lam T M N : ℝ} {X₀ : FEConfig} {aI bI : Fin 2 → Plane → ℝ} {φI χI : Plane → ℂ}
  {a adf acf b bdf bcf : Pot} {φ ψ χ θ : HPlane → ℂ}
  (P : Pair lam T M N X₀ aI φI a adf acf φ ψ bI χI b bdf bcf χ θ) {D D₀ : ℝ≥0∞}

include P

/-! #### Previous iterates -/

theorem cont_sl {r : ℝ} (hr : r ∈ Ioo 0 T) :
    Continuous (sl φ r) ∧ Continuous (sl χ r) :=
  ⟨(contDiff_slice_slab P.step.contDiffOn_old hr).continuous,
    (contDiff_slice_slab P.step'.contDiffOn_old hr).continuous⟩

theorem cont_cov {r : ℝ} (hr : r ∈ Ioo 0 T) (k : Fin 2) :
    Continuous (fun x : Plane => covD (spConn a) (ex k) φ (r, x)) ∧
      Continuous (fun x : Plane => covD (spConn b) (ex k) χ (r, x)) := by
  have key : ∀ (a : Pot) (φ : HPlane → ℂ), ContDiffOn ℝ ∞ (a k) (slab T) →
      ContDiffOn ℝ ∞ φ (slab T) →
      Continuous (fun x : Plane => covD (spConn a) (ex k) φ (r, x)) := by
    intro a φ ha hφ
    have : (fun x : Plane => covD (spConn a) (ex k) φ (r, x)) =
        fun x => fderiv ℝ φ (r, x) (ex k) - Complex.I * (a k (r, x) : ℂ) * φ (r, x) := by
      funext x
      rw [covD, spConn_ex]
    rw [this]
    exact ((contDiff_slice_slab ((hφ.fderiv_of_isOpen (isOpen_slab_picard T) (m := ∞)
      le_rfl).clm_apply contDiffOn_const) hr).continuous).sub ((continuous_const.mul
        (Complex.continuous_ofReal.comp (contDiff_slice_slab ha hr).continuous)).mul
          (contDiff_slice_slab hφ hr).continuous)
  exact ⟨key a φ (P.step.path.contDiffOn_a P.step.back k) P.step.contDiffOn_old,
    key b χ (P.step'.path.contDiffOn_a P.step'.back k) P.step'.contDiffOn_old⟩

/-- `‖K_j(a, φ) - K_j(b, χ)‖₂ ≤ 3 M D`. -/
theorem flux_sub_le (S : Small T aI φI a φ bI χI b χ D D₀) {r : ℝ} (hr : r ∈ Ioo 0 T)
    (j : Fin 2) :
    eLpNorm (fun x : Plane => fluxK a φ j (r, x) - fluxK b χ j (r, x)) 2 volume ≤
      ENNReal.ofReal (3 * M) * D := by
  have hb := P.bnd r hr
  have hb' := P.bnd' r hr
  have hM := P.M_nonneg
  obtain ⟨hφ, hχ⟩ := P.cont_sl hr
  set u : Plane → ℝ := fun x => ‖sl φ r x - sl χ r x‖ with hu
  set d : Fin 2 → Plane → ℝ := fun k x => ‖covD (spConn a) (ex k) φ (r, x) -
    covD (spConn b) (ex k) χ (r, x)‖ with hd
  have huc : Continuous u := (hφ.sub hχ).norm
  have hdc : ∀ k, Continuous (d k) := fun k =>
    ((P.cont_cov hr k).1.sub (P.cont_cov hr k).2).norm
  have hle : ∀ x, ‖fluxK a φ j (r, x) - fluxK b χ j (r, x)‖ ≤
      (∑ k, (fun x => M * u x + M * d k x) + fun x => M * u x + M * d j x) x := by
    intro x
    have h1 : ∀ k, ‖conj (φ (r, x) - χ (r, x)) * covD (spConn a) (ex k) φ (r, x) +
        conj (χ (r, x)) * (covD (spConn a) (ex k) φ (r, x) -
          covD (spConn b) (ex k) χ (r, x))‖ ≤ M * u x + M * d k x := fun k => by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_conj, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hb.D_le k x) (norm_nonneg _)
      · rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_right (hb'.φ_le x) (norm_nonneg _)
    rw [fluxK_sub, Pi.add_apply, Finset.sum_apply]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_neg]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      have he : ‖eps j k‖ ≤ 1 := by
        unfold eps
        split_ifs <;> simp
      rw [norm_mul]
      refine le_trans (mul_le_mul he ?_ (norm_nonneg _) zero_le_one) (by rw [one_mul])
      exact (Complex.abs_im_le_norm _).trans (h1 k)
    · exact (Complex.abs_re_le_norm _).trans (h1 j)
  refine (eLpNorm_mono_real (P.contDiff_flux hr j).continuous.aestronglyMeasurable hle).trans ?_
  set Du := eLpNorm (fun x => sl φ r x - sl χ r x) 2 volume with hDu
  set Dd : Fin 2 → ℝ≥0∞ := fun k => eLpNorm (fun x : Plane =>
    covD (spConn a) (ex k) φ (r, x) - covD (spConn b) (ex k) χ (r, x)) 2 volume with hDd
  have hterm : ∀ k, eLpNorm (fun x => M * u x + M * d k x) 2 volume ≤
      ENNReal.ofReal M * Du + ENNReal.ofReal M * Dd k := fun k => by
    refine (eLpNorm_add_le (f := fun x => M * u x) (g := fun x => M * d k x) one_le_two).trans
      (add_le_add ?_ ?_)
    · refine l2_le (continuous_const.mul huc).aestronglyMeasurable fun x => ?_
      rw [norm_mul, Real.norm_of_nonneg hM, hu, norm_norm]
    · refine l2_le (continuous_const.mul (hdc k)).aestronglyMeasurable fun x => ?_
      rw [norm_mul, Real.norm_of_nonneg hM, hd, norm_norm]
  refine (eLpNorm_add_le one_le_two).trans ?_
  refine (add_le_add ((eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun k _ => hterm k))
    (hterm j)).trans ?_
  have hS : Du + (Dd 0 + Dd 1) ≤ D := by
    have := S.prev r hr
    rwa [Fin.sum_univ_two] at this
  have hj : Dd j ≤ Dd 0 + Dd 1 := by
    fin_cases j
    exacts [le_self_add, le_add_self]
  rw [Fin.sum_univ_two, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  calc ENNReal.ofReal M * Du + ENNReal.ofReal M * Dd 0 +
        (ENNReal.ofReal M * Du + ENNReal.ofReal M * Dd 1) +
        (ENNReal.ofReal M * Du + ENNReal.ofReal M * Dd j)
      ≤ ENNReal.ofReal M * Du + ENNReal.ofReal M * Dd 0 +
        (ENNReal.ofReal M * Du + ENNReal.ofReal M * Dd 1) +
        (ENNReal.ofReal M * Du + ENNReal.ofReal M * (Dd 0 + Dd 1)) := by gcongr
    _ = ENNReal.ofReal M * (3 * Du + 2 * (Dd 0 + Dd 1)) := by ring
    _ ≤ ENNReal.ofReal M * (3 * Du + 3 * (Dd 0 + Dd 1)) := by gcongr; norm_num
    _ = 3 * ENNReal.ofReal M * (Du + (Dd 0 + Dd 1)) := by ring
    _ ≤ 3 * ENNReal.ofReal M * D := by gcongr

/-- `‖K_j(a, φ) - K_j(b, χ)‖₂ ≤ 6 M²`. -/
theorem flux_sub_le_unif {r : ℝ} (hr : r ∈ Ioo 0 T) (j : Fin 2) :
    eLpNorm (fun x : Plane => fluxK a φ j (r, x) - fluxK b χ j (r, x)) 2 volume ≤
      ENNReal.ofReal (6 * M ^ 2) := by
  have P' : Pair lam T M N X₀ bI χI b bdf bcf χ θ aI φI a adf acf φ ψ :=
    ⟨P.pos, P.le_one, P.one_le_M, P.one_le_N, P.step', P.step, P.prev', P.prev, P.bnd',
      P.bnd, P.gauss', P.gauss, by
        refine le_of_eq_of_le (Finset.sum_congr rfl fun k _ => ?_) P.close
        refine Finset.sum_congr rfl fun n _ => ?_
        refine Finset.sum_congr rfl fun J _ => ?_
        have hs : ContDiff ℝ ∞ fun x => aI k x - bI k x :=
          ((P.step.datum.contDiff_a P.step.back k).sub
            (P.step'.datum.contDiff_a P.step'.back k))
        rw [show (fun x => bI k x - aI k x) = -fun x => aI k x - bI k x by
          funext x; simp]
        rw [← eLpNorm_neg (f := iterD e (List.ofFn J) fun x => aI k x - bI k x)]
        congr 1
        have key : ∀ L : List (Fin 2), iterD e L (-fun x => aI k x - bI k x) =
            -iterD e L (fun x => aI k x - bI k x) := by
          intro L
          induction L with
          | nil => rfl
          | cons i L ih =>
            funext x
            simp only [iterD, ih, fderiv_neg, Pi.neg_apply, neg_apply]
        exact key _⟩
  refine (eLpNorm_sub_le one_le_two).trans ?_
  refine (add_le_add (P.flux_le hr j) (P'.flux_le hr j)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-! #### The data -/

theorem gauss_two :
    eLpNorm (fun x => gaussI aI φI x - gaussI bI χI x) 2 volume ≤ ENNReal.ofReal (2 * N) := by
  have h := P.gauss 0 (by norm_num)
  have h' := P.gauss' 0 (by norm_num)
  rw [gradNorm_zero'] at h h'
  refine (eLpNorm_sub_le one_le_two).trans ((add_le_add h h').trans_eq ?_)
  rw [← ENNReal.ofReal_add P.N_nonneg P.N_nonneg, two_mul]

theorem gauss_d_unif (j : Fin 2) :
    eLpNorm (fun x => fderiv ℝ (gaussI aI φI) x (e j) - fderiv ℝ (gaussI bI χI) x (e j))
      2 volume ≤ ENNReal.ofReal (2 * N) := by
  have key : ∀ (G : Plane → ℝ), gradNorm 1 2 G ≤ ENNReal.ofReal N →
      eLpNorm (fun x => fderiv ℝ G x (e j)) 2 volume ≤ ENNReal.ofReal N := fun G hG => by
    rw [gradNorm_one'] at hG
    exact (Finset.single_le_sum (f := fun i => eLpNorm (fun x => fderiv ℝ G x (e i)) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ j)).trans hG
  refine (eLpNorm_sub_le one_le_two).trans ((add_le_add (key _ (P.gauss 1 (by norm_num)))
    (key _ (P.gauss' 1 (by norm_num)))).trans_eq ?_)
  rw [← ENNReal.ofReal_add P.N_nonneg P.N_nonneg, two_mul]

theorem gauss_d_le (S : Small T aI φI a φ bI χI b χ D D₀) (j : Fin 2) :
    eLpNorm (fun x => fderiv ℝ (gaussI aI φI) x (e j) - fderiv ℝ (gaussI bI χI) x (e j))
      2 volume ≤ D₀ := by
  have hG := (P.step.datum.hinf_gaussI P.step.back).1
  have hG' := (P.step'.datum.hinf_gaussI P.step'.back).1
  have e1 : (fun x => fderiv ℝ (gaussI aI φI) x (e j) - fderiv ℝ (gaussI bI χI) x (e j)) =
      fun x => fderiv ℝ (fun y => gaussI aI φI y - gaussI bI χI y) x (e j) := by
    funext x
    rw [fderiv_fun_sub ((hG.differentiable (by simp)) x) ((hG'.differentiable (by simp)) x)]
    rfl
  rw [e1]
  refine le_trans ?_ (le_add_self.trans S.data)
  refine le_trans ?_ (Finset.single_le_sum (f := fun n =>
    gradNorm n 2 fun x => gaussI aI φI x - gaussI bI χI x) (fun _ _ => zero_le)
    (Finset.mem_range.2 one_lt_two))
  rw [gradNorm_one']
  exact Finset.single_le_sum (f := fun i => eLpNorm (fun x =>
    fderiv ℝ (fun y => gaussI aI φI y - gaussI bI χI y) x (e i)) 2 volume)
    (fun _ _ => zero_le) (Finset.mem_univ j)

omit P in
theorem gauss_le (S : Small T aI φI a φ bI χI b χ D D₀) :
    eLpNorm (fun x => gaussI aI φI x - gaussI bI χI x) 2 volume ≤ D₀ := by
  refine le_trans ?_ (le_add_self.trans S.data)
  refine le_trans ?_ (Finset.single_le_sum (f := fun n =>
    gradNorm n 2 fun x => gaussI aI φI x - gaussI bI χI x) (fun _ _ => zero_le)
    (Finset.mem_range.2 two_pos))
  rw [gradNorm_zero']

/-! #### The curl and the divergence -/

theorem wcf_slice_diff {r : ℝ} (hr : r ∈ Ioo 0 T) (k : Fin 2) (x : Plane) (l : Fin 2) :
    fderiv ℝ (fun y => wcf acf bcf k (r, y)) x (e l) =
      fderiv ℝ (acf k) (r, x) (ex l) - fderiv ℝ (bcf k) (r, x) (ex l) := by
  have h1 := P.step.contDiffOn_acf k
  have h2 := P.step'.contDiffOn_acf k
  have d1 := (contDiff_slice_slab h1 hr).differentiable (by simp) x
  have d2 := (contDiff_slice_slab h2 hr).differentiable (by simp) x
  change fderiv ℝ (fun y => acf k (r, y) - bcf k (r, y)) x (e l) = _
  rw [fderiv_fun_sub d1 d2, ← fderiv_slice_slab h1 hr, ← fderiv_slice_slab h2 hr]
  rfl

theorem wdf_slice_diff {r : ℝ} (hr : r ∈ Ioo 0 T) (k : Fin 2) (x : Plane) (l : Fin 2) :
    fderiv ℝ (fun y => wdf adf acf bdf bcf k (r, y)) x (e l) =
      fderiv ℝ (adf k) (r, x) (ex l) - fderiv ℝ (bdf k) (r, x) (ex l) := by
  have h1 := P.step.contDiffOn_adf k
  have h2 := P.step'.contDiffOn_adf k
  have d1 := (contDiff_slice_slab h1 hr).differentiable (by simp) x
  have d2 := (contDiff_slice_slab h2 hr).differentiable (by simp) x
  rw [wdf_apply]
  change fderiv ℝ (fun y => adf k (r, y) - bdf k (r, y)) x (e l) = _
  rw [fderiv_fun_sub d1 d2, ← fderiv_slice_slab h1 hr, ← fderiv_slice_slab h2 hr]
  rfl

theorem charge_cont {r : ℝ} (hr : r ∈ Ioo 0 T) :
    Continuous (fun x : Plane => chargeField φ (r, x)) ∧
      Continuous (fun x : Plane => chargeField χ (r, x)) := by
  obtain ⟨hφ, hχ⟩ := P.cont_sl hr
  exact ⟨(continuous_const.sub (hφ.norm.pow 2)).div_const _,
    (continuous_const.sub (hχ.norm.pow 2)).div_const _⟩

/-- `‖ρ(φ) - ρ(χ)‖₂ ≤ M D`. -/
theorem charge_sub_le (S : Small T aI φI a φ bI χI b χ D D₀) {r : ℝ} (hr : r ∈ Ioo 0 T) :
    eLpNorm (fun x : Plane => chargeField φ (r, x) - chargeField χ (r, x)) 2 volume ≤
      ENNReal.ofReal M * D := by
  have hM := P.M_nonneg
  have hD : eLpNorm (fun x => sl φ r x - sl χ r x) 2 volume ≤ D :=
    le_self_add.trans (S.prev r hr)
  refine le_trans (l2_le (g := fun x => sl φ r x - sl χ r x) (c := M)
    ((P.charge_cont hr).1.sub (P.charge_cont hr).2).aestronglyMeasurable fun x => ?_)
    (mul_le_mul_right hD _)
  have h1 := (P.bnd r hr).φ_le x
  have h2 := (P.bnd' r hr).φ_le x
  have h3 := abs_norm_sub_norm_le (φ (r, x)) (χ (r, x))
  have e1 : chargeField φ (r, x) - chargeField χ (r, x) =
      (‖χ (r, x)‖ - ‖φ (r, x)‖) * ((‖χ (r, x)‖ + ‖φ (r, x)‖) / 2) := by
    simp only [chargeField]
    ring
  rw [e1, norm_mul, mul_comm M]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _)
  · rw [Real.norm_eq_abs, abs_sub_comm]
    exact h3
  · rw [Real.norm_of_nonneg (by positivity)]
    linarith

end Pair

namespace Pair

/-- The derivatives of the divergence free part are controlled by the charge. -/
theorem grad_wdf_uniform : ∃ C : ℝ≥0, ∀ (lam T M N : ℝ) (X₀ : FEConfig)
    (aI bI : Fin 2 → Plane → ℝ) (φI χI : Plane → ℂ) (a adf acf b bdf bcf : Pot)
    (φ ψ χ θ : HPlane → ℂ)
    (_ : Pair lam T M N X₀ aI φI a adf acf φ ψ bI χI b bdf bcf χ θ),
    ∀ r ∈ Ioo 0 T, ∀ j l,
    eLpNorm (fun x => fderiv ℝ (fun y => wdf adf acf bdf bcf j (r, y)) x (e l)) 2 volume ≤
      C * eLpNorm (fun x : Plane => (chargeField φ (r, x) - chargeField χ (r, x)) -
        (gaussI aI φI x - gaussI bI χI x)) 2 volume := by
  obtain ⟨C, hC⟩ := eLpNorm_grad_le_div_curl
  obtain ⟨C4, h4⟩ := l4_hinf
  refine ⟨C, fun lam T M N X₀ aI bI φI χI a adf acf b bdf bcf φ ψ χ θ P r hr j l => ?_⟩
  have hs : ∀ k, Hinf fun x => wdf adf acf bdf bcf k (r, x) := fun k =>
    HinfPath.slice P.pos (P.path_wdf k) r (Ioo_subset_Icc_self hr)
  have h := hC (fun k x => wdf adf acf bdf bcf k (r, x))
    (fun i k x => fderiv ℝ (fun y => wdf adf acf bdf bcf k (r, y)) x (e i))
    (fun k => (h4 _ (hs k)).1) (fun i k => hasWeakDeriv_of_contDiffOn isOpen_univ
      ((hs k).1.of_le (by simp)).contDiffOn (e i))
  have hdiv : (fun x => fderiv ℝ (fun y => wdf adf acf bdf bcf 0 (r, y)) x (e 0) +
      fderiv ℝ (fun y => wdf adf acf bdf bcf 1 (r, y)) x (e 1)) = fun _ => 0 := by
    funext x
    have z : ((r, x) : HPlane) ∈ slab T := ⟨hr, mem_univ _⟩
    have h1 := P.step.div_adf _ z
    have h2 := P.step'.div_adf _ z
    rw [P.wdf_slice_diff hr, P.wdf_slice_diff hr]
    linarith
  have hcurl : (fun x => fderiv ℝ (fun y => wdf adf acf bdf bcf 1 (r, y)) x (e 0) -
      fderiv ℝ (fun y => wdf adf acf bdf bcf 0 (r, y)) x (e 1)) =
      fun x : Plane => (chargeField φ (r, x) - chargeField χ (r, x)) -
        (gaussI aI φI x - gaussI bI χI x) := by
    funext x
    have z : ((r, x) : HPlane) ∈ slab T := ⟨hr, mem_univ _⟩
    have h1 := P.step.curl_adf _ z
    have h2 := P.step'.curl_adf _ z
    rw [P.wdf_slice_diff hr, P.wdf_slice_diff hr]
    dsimp only at h1 h2
    linarith
  rw [hdiv, hcurl] at h
  have hz : eLpNorm (fun _ : Plane => (0 : ℝ)) 2 volume = 0 := eLpNorm_fun_zero
  rw [hz, add_zero] at h
  refine le_trans ?_ h
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ l))
  exact Finset.single_le_sum (f := fun k => eLpNorm (fun x =>
    fderiv ℝ (fun y => wdf adf acf bdf bcf k (r, y)) x (e l)) 2 volume)
    (fun _ _ => zero_le) (Finset.mem_univ j)

end Pair

end Magnetic.Contraction
