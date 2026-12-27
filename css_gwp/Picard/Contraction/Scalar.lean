module

public import css_gwp.Picard.Contraction.Commutators
import css_gwp.Picard.Fields
import css_gwp.Picard.Differences

/-!
# The difference of the scalar fields of two iterates

Energy estimates for `ψ - θ` and `𝐃_Â ψ - 𝐃_B̂ θ` (Lemma C.10 of the paper), with the sources
written covariantly, so that no sup norm of the potentials enters.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.Contraction

/-- Magnetic Schrödinger operators are local. -/
theorem schrOp_congr {a : Pot} {V : HPlane → ℝ} {f g : HPlane → ℂ} {z : HPlane}
    (h : f =ᶠ[𝓝 z] g) : schrOp a V f z = schrOp a V g z := by
  have hd : ∀ j : Fin 2, covD (spConn a) (ex j) f =ᶠ[𝓝 z] covD (spConn a) (ex j) g := fun j => by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    simp only [covD, hy.fderiv_eq, hy.self_of_nhds]
  have hl : covLap (spConn a) ex f z = covLap (spConn a) ex g z := by
    refine Finset.sum_congr rfl fun j _ => ?_
    change fderiv ℝ (covD (spConn a) (ex j) f) z (ex j) - _ =
      fderiv ℝ (covD (spConn a) (ex j) g) z (ex j) - _
    rw [(hd j).fderiv_eq, (hd j).self_of_nhds]
  simp only [schrOp, h.fderiv_eq, h.self_of_nhds, hl]

/-- `x ≤ A + x/2` with `x` finite gives `x ≤ 2 A`. -/
theorem le_two_mul_of_le_add_half {x A : ℝ≥0∞} (hx : x ≠ ⊤) (h : x ≤ A + 2⁻¹ * x) :
    x ≤ 2 * A := by
  have h2 : 2⁻¹ * x + 2⁻¹ * x = x := by
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have h3 : 2⁻¹ * x ≤ A := by
    refine (ENNReal.add_le_add_iff_right
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 two_ne_zero) hx)).1 ?_
    rwa [h2]
  rw [← h2, two_mul]
  exact add_le_add h3 h3

/-- The `L²` norm of the source of the difference equation. -/
theorem source_norm_le {R : Plane → ℂ} {d u C : Plane → ℂ} {w : Fin 2 → Plane → ℝ}
    {Dz : Fin 2 → Plane → ℂ} {M l : ℝ} (hM : 0 ≤ M) (hR : Continuous R) (hd : Continuous d)
    (hu : Continuous u) (hC : Continuous C) (hw : ∀ j, Continuous (w j))
    (hDz : ∀ j, Continuous (Dz j))
    (hle : ∀ x, ‖R x‖ ≤ 2 * M * ‖d x‖ + (∑ j, (M * ‖w j x * w j x‖ + 2 * ‖w j x * ‖Dz j x‖‖)) +
      l * M ^ 2 * ‖u x‖ + ‖C x‖) (hl : 0 ≤ l)
    {W : ℝ≥0∞} (hW : ∀ j, eLpNorm (w j) 4 volume ≤ W)
    (hD4 : ∀ j, eLpNorm (Dz j) 4 volume ≤ ENNReal.ofReal M) :
    eLpNorm R 2 volume ≤ ENNReal.ofReal (2 * M) * eLpNorm d 2 volume +
      (∑ j, (ENNReal.ofReal M * W + 2 * ENNReal.ofReal M) * eLpNorm (w j) 4 volume) +
      ENNReal.ofReal (l * M ^ 2) * eLpNorm u 2 volume + eLpNorm C 2 volume := by
  set f1 : Plane → ℝ := fun x => 2 * M * ‖d x‖ with hf1
  set f2 : Fin 2 → Plane → ℝ := fun j x => M * ‖w j x * w j x‖ with hf2
  set f3 : Fin 2 → Plane → ℝ := fun j x => 2 * ‖w j x * ‖Dz j x‖‖ with hf3
  set f4 : Plane → ℝ := fun x => l * M ^ 2 * ‖u x‖ with hf4
  set f5 : Plane → ℝ := fun x => ‖C x‖ with hf5
  have hg : ∀ x, ‖R x‖ ≤ (f1 + (∑ j, (f2 j + f3 j)) + f4 + f5) x := fun x => by
    simp only [Pi.add_apply, Finset.sum_apply]
    exact hle x
  refine (eLpNorm_mono_real hR.aestronglyMeasurable hg).trans ?_
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ((eLpNorm_add_le one_le_two).trans
    (add_le_add ((eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)) ?_)) ?_)
  · refine l2_le (continuous_const.mul hd.norm).aestronglyMeasurable fun x => ?_
    change ‖2 * M * ‖d x‖‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity)]
  · refine (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (eLpNorm_add_le one_le_two).trans ?_
    rw [add_mul]
    refine add_le_add ?_ ?_
    · have h1 : eLpNorm (f2 j) 2 volume ≤
          ENNReal.ofReal M * eLpNorm (fun x => w j x * w j x) 2 volume := by
        refine l2_le (continuous_const.mul ((hw j).mul (hw j)).norm).aestronglyMeasurable
          fun x => ?_
        change ‖M * ‖w j x * w j x‖‖ ≤ _
        rw [Real.norm_of_nonneg (by positivity)]
      refine h1.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_right ((l2_mul_le_l4 (hw j).aestronglyMeasurable
        (hw j).aestronglyMeasurable).trans (mul_le_mul_left (hW j) _)) _
    · have h1 : eLpNorm (f3 j) 2 volume ≤
          ENNReal.ofReal 2 * eLpNorm (fun x => w j x * ‖Dz j x‖) 2 volume := by
        refine l2_le (continuous_const.mul ((hw j).mul (hDz j).norm).norm).aestronglyMeasurable
          fun x => ?_
        change ‖2 * ‖w j x * ‖Dz j x‖‖‖ ≤ _
        rw [Real.norm_of_nonneg (by positivity)]
      refine h1.trans ?_
      rw [ENNReal.ofReal_ofNat, mul_assoc]
      refine mul_le_mul_right ((l2_mul_le_l4 (hw j).aestronglyMeasurable
        (hDz j).norm.aestronglyMeasurable).trans ?_) _
      rw [eLpNorm_norm _ (hDz j).aestronglyMeasurable, mul_comm]
      exact mul_le_mul_left (hD4 j) _
  · refine l2_le (continuous_const.mul hu.norm).aestronglyMeasurable fun x => ?_
    change ‖l * M ^ 2 * ‖u x‖‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity)]
  · rw [hf5, eLpNorm_norm _ hC.aestronglyMeasurable]

namespace Pair

variable {lam T M N : ℝ} {X₀ : FEConfig} {aI bI : Fin 2 → Plane → ℝ} {φI χI : Plane → ℂ}
  {a adf acf b bdf bcf : Pot} {φ ψ χ θ : HPlane → ℂ}
  (P : Pair lam T M N X₀ aI φI a adf acf φ ψ bI χI b bdf bcf χ θ) {D D₀ : ℝ≥0∞}

include P

/-- The energy estimate for a difference `f` of two fields: `zf` is the field of the second iterate
and `C` the difference of the commutators. -/
theorem energy_diff (S : Small T aI φI a φ bI χI b χ D D₀) {Q : ℝ → ℝ≥0∞} (hQ : Measurable Q)
    {cw W B : ℝ} (hcw : 0 ≤ cw) (hB : 0 ≤ B)
    (hQi : ∫⁻ r in Ioo 0 T, Q r ≤ ENNReal.ofReal cw * (D₀ + ENNReal.ofReal T * D))
    (hQdiv : ∀ r ∈ Ioo 0 T, eLpNorm (fun x : Plane => sdiv (hat adf acf) (r, x) -
      sdiv (hat bdf bcf) (r, x)) 2 volume ≤ Q r)
    (hw4 : ∀ r ∈ Ioo 0 T, ∀ j, eLpNorm (fun x : Plane => wpot adf acf bdf bcf j (r, x))
      4 volume ≤ ENNReal.ofReal cw * (D₀ + D + Q r))
    (hwW : ∀ r ∈ Ioo 0 T, ∀ j, eLpNorm (fun x : Plane => wpot adf acf bdf bcf j (r, x))
      4 volume ≤ ENNReal.ofReal W) (hW : 0 ≤ W)
    {f zf C : HPlane → ℂ} (hf : HinfPath T f) (hz : ContDiffOn ℝ ∞ zf (slab T))
    (hC : ∀ r ∈ Ioo 0 T, Continuous fun x : Plane => C (r, x))
    (heq : ∀ z ∈ slab T, schrOp (hat adf acf) (higgsV lam φ) f z =
      -schrDiff (hat adf acf) (hat bdf bcf) (higgsV lam φ) (higgsV lam χ) z * zf z +
        2 * Complex.I * ∑ j, ((hat adf acf j z - hat bdf bcf j z : ℝ) : ℂ) *
          fderiv ℝ zf z (ex j) + C z)
    (hzM : ∀ r ∈ Ioo 0 T, ∀ x : Plane, ‖zf (r, x)‖ ≤ M)
    (hz4 : ∀ r ∈ Ioo 0 T, ∀ j, eLpNorm (fun x : Plane =>
      covD (spConn (hat bdf bcf)) (ex j) zf (r, x)) 4 volume ≤ ENNReal.ofReal M)
    {BS : ℝ≥0∞} {C' : ℝ}
    (hCB : ∀ r ∈ Ioo 0 T, eLpNorm (fun x : Plane => C (r, x)) 2 volume ≤
      ENNReal.ofReal B * (D₀ + D) + ENNReal.ofReal C' * BS)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    eLpNorm (fun x : Plane => f (t, x)) 2 volume ≤
      eLpNorm (fun x : Plane => f (0, x)) 2 volume +
        ENNReal.ofReal ((2 * M + 2 * ((M * W + 2 * M) * cw) + |lam| * M ^ 2) * (1 + cw) + B) *
          (D₀ + ENNReal.ofReal T * D) + ENNReal.ofReal (C' * T) * BS := by
  have hM := P.M_nonneg
  set Δ := D₀ + ENNReal.ofReal T * D with hΔ
  set K : ℝ := 2 * M + 2 * ((M * W + 2 * M) * cw) + |lam| * M ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hfields := P.step.path_hat.fields P.pos P.step.back
  have hfields₀ := P.step.path.fields P.pos P.step.back
  have hV : CbPath T (higgsV lam φ) := by
    have h := (hfields₀.2.2.1.clm (lam • ContinuousLinearMap.id ℝ ℝ)).cb P.pos
    have e1 : higgsV lam φ = fun z => (lam • ContinuousLinearMap.id ℝ ℝ) (chargeField φ z) := by
      funext z
      simp only [higgsV, chargeField, smul_apply, ContinuousLinearMap.coe_id', id_eq,
        smul_eq_mul]
      ring
    rwa [e1]
  have hE := schrodinger_energy P.pos hfields.1 (f := f)
    (R := schrOp (hat adf acf) (higgsV lam φ) f) hf hV (fun _ _ => rfl) 0 ⟨le_rfl, P.pos.le⟩ t
    ⟨ht.1.le, ht.2.le⟩
  -- the source at one time
  have hR : ∀ r ∈ Ioo 0 T, eLpNorm (fun x : Plane => schrOp (hat adf acf) (higgsV lam φ) f (r, x))
      2 volume ≤ ENNReal.ofReal K * (D₀ + D + Q r) +
        (ENNReal.ofReal B * (D₀ + D) + ENNReal.ofReal C' * BS) := by
    intro r hr
    have hslab := isOpen_slab_picard T
    have hBc : ∀ k, ContDiffOn ℝ ∞ (hat bdf bcf k) (slab T) := P.step'.contDiffOn_hat
    have hAc : ∀ k, ContDiffOn ℝ ∞ (hat adf acf k) (slab T) := P.step.contDiffOn_hat
    have hzs : Continuous fun x : Plane => zf (r, x) := (contDiff_slice_slab hz hr).continuous
    have hDz : ∀ j, Continuous fun x : Plane => covD (spConn (hat bdf bcf)) (ex j) zf (r, x) := by
      intro j
      have e1 : (fun x : Plane => covD (spConn (hat bdf bcf)) (ex j) zf (r, x)) =
          fun x => fderiv ℝ zf (r, x) (ex j) -
            Complex.I * (hat bdf bcf j (r, x) : ℂ) * zf (r, x) := by
        funext x
        rw [covD, spConn_ex]
      rw [e1]
      exact ((contDiff_slice_slab ((hz.fderiv_of_isOpen hslab (m := ∞) le_rfl).clm_apply
        contDiffOn_const) hr).continuous).sub ((continuous_const.mul
          (Complex.continuous_ofReal.comp (contDiff_slice_slab (hBc j) hr).continuous)).mul hzs)
    have hws : ∀ j, Continuous fun x : Plane => wpot adf acf bdf bcf j (r, x) := fun j =>
      (HinfPath.slice P.pos (P.path_wpot j) r (Ioo_subset_Icc_self hr)).1.continuous
    have hu0 : Continuous fun x => sl φ r x - sl χ r x :=
      (P.cont_sl hr).1.sub (P.cont_sl hr).2
    have hsdiv : Continuous fun x : Plane =>
        sdiv (hat adf acf) (r, x) - sdiv (hat bdf bcf) (r, x) := by
      have h1 := (hfields.2.2.2.2.1.slice P.pos r (Ioo_subset_Icc_self hr)).1.continuous
      have h2 := ((P.step'.path_hat.fields P.pos P.step'.back).2.2.2.2.1.slice P.pos r
        (Ioo_subset_Icc_self hr)).1.continuous
      exact h1.sub h2
    have hdivc : Continuous fun x : Plane =>
        ((sdiv (hat adf acf) (r, x) - sdiv (hat bdf bcf) (r, x) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp hsdiv
    have hRc : Continuous fun x : Plane => schrOp (hat adf acf) (higgsV lam φ) f (r, x) := by
      have e1 : (fun x : Plane => schrOp (hat adf acf) (higgsV lam φ) f (r, x)) = fun x =>
          -schrDiff (hat adf acf) (hat bdf bcf) (higgsV lam φ) (higgsV lam χ) (r, x) * zf (r, x) +
            2 * Complex.I * ∑ j, ((hat adf acf j (r, x) - hat bdf bcf j (r, x) : ℝ) : ℂ) *
              fderiv ℝ zf (r, x) (ex j) + C (r, x) := by
        funext x
        exact heq (r, x) ⟨hr, mem_univ _⟩
      rw [e1]
      have hA : ∀ j, Continuous fun x : Plane => hat adf acf j (r, x) := fun j =>
        (contDiff_slice_slab (hAc j) hr).continuous
      have hB' : ∀ j, Continuous fun x : Plane => hat bdf bcf j (r, x) := fun j =>
        (contDiff_slice_slab (hBc j) hr).continuous
      have hVc : Continuous fun x : Plane => higgsV lam φ (r, x) - higgsV lam χ (r, x) :=
        (contDiff_slice_slab P.step.contDiffOn_V hr).continuous.sub
          (contDiff_slice_slab P.step'.contDiffOn_V hr).continuous
      have hsq : Continuous fun x : Plane =>
          ∑ j, (hat adf acf j (r, x) ^ 2 - hat bdf bcf j (r, x) ^ 2) :=
        continuous_finsetSum _ fun j _ => ((hA j).pow 2).sub ((hB' j).pow 2)
      have hsc : Continuous fun x : Plane =>
          schrDiff (hat adf acf) (hat bdf bcf) (higgsV lam φ) (higgsV lam χ) (r, x) :=
        ((continuous_const.mul hdivc).sub (Complex.continuous_ofReal.comp hsq)).add
          (Complex.continuous_ofReal.comp hVc)
      have hdz : ∀ j, Continuous fun x : Plane => fderiv ℝ zf (r, x) (ex j) := fun j =>
        (contDiff_slice_slab ((hz.fderiv_of_isOpen hslab (m := ∞) le_rfl).clm_apply
          contDiffOn_const) hr).continuous
      refine ((hsc.neg.mul hzs).add (continuous_const.mul
        (continuous_finsetSum _ fun j _ => ?_))).add (hC r hr)
      exact (Complex.continuous_ofReal.comp ((hA j).sub (hB' j))).mul (hdz j)
    have hpt : ∀ x : Plane, ‖schrOp (hat adf acf) (higgsV lam φ) f (r, x)‖ ≤
        2 * M * ‖((sdiv (hat adf acf) (r, x) - sdiv (hat bdf bcf) (r, x) : ℝ) : ℂ)‖ +
          (∑ j, (M * ‖wpot adf acf bdf bcf j (r, x) * wpot adf acf bdf bcf j (r, x)‖ +
            2 * ‖wpot adf acf bdf bcf j (r, x) *
              ‖covD (spConn (hat bdf bcf)) (ex j) zf (r, x)‖‖)) +
          |lam| * M ^ 2 * ‖sl φ r x - sl χ r x‖ + ‖C (r, x)‖ := by
      intro x
      have z : ((r, x) : HPlane) ∈ slab T := ⟨hr, mem_univ _⟩
      set Δd : ℝ := sdiv (hat adf acf) (r, x) - sdiv (hat bdf bcf) (r, x) with hΔd
      set ΔV : ℝ := higgsV lam φ (r, x) - higgsV lam χ (r, x) with hΔV
      set Z := zf (r, x) with hZ
      set w : Fin 2 → ℝ := fun j => wpot adf acf bdf bcf j (r, x) with hw
      set DZ : Fin 2 → ℂ := fun j => covD (spConn (hat bdf bcf)) (ex j) zf (r, x) with hDZ
      have hid : schrOp (hat adf acf) (higgsV lam φ) f (r, x) =
          -((1 - Complex.I) * (Δd : ℂ) * Z) + (∑ j, (w j : ℂ) * w j * Z) - (ΔV : ℂ) * Z +
            (∑ j, 2 * Complex.I * (w j : ℂ) * DZ j) + C (r, x) := by
        rw [heq _ z]
        have hD : ∀ j, fderiv ℝ zf (r, x) (ex j) =
            DZ j + Complex.I * (hat bdf bcf j (r, x) : ℂ) * Z := fun j => by
          simp only [hDZ, covD, spConn_ex, hZ]
          ring
        unfold schrDiff
        simp only [Fin.sum_univ_two, hD]
        simp only [← hΔd, ← hΔV, ← hZ, hw, wpot]
        push_cast
        ring_nf
        simp only [Complex.I_sq]
        ring
      have hZM : ‖Z‖ ≤ M := hzM r hr x
      have h1 : ‖-((1 - Complex.I) * (Δd : ℂ) * Z)‖ ≤ 2 * M * ‖(Δd : ℂ)‖ := by
        rw [norm_neg, norm_mul, norm_mul]
        have h2 : ‖(1 : ℂ) - Complex.I‖ ≤ 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_one, Complex.norm_I]
          norm_num
        refine (mul_le_mul (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) hZM (norm_nonneg _)
          (by positivity)).trans_eq ?_
        ring
      have h2 : ∀ j, ‖(w j : ℂ) * w j * Z‖ ≤ M * ‖w j * w j‖ := fun j => by
        rw [norm_mul, norm_mul, Complex.norm_real, norm_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left hZM (by positivity)
      have h3 : ‖(ΔV : ℂ) * Z‖ ≤ |lam| * M ^ 2 * ‖sl φ r x - sl χ r x‖ := by
        have hφM := (P.bnd r hr).φ_le x
        have hχM := (P.bnd' r hr).φ_le x
        have h4 : |ΔV| ≤ |lam| * (M * ‖sl φ r x - sl χ r x‖) := by
          have e1 : ΔV = lam * ((‖χ (r, x)‖ - ‖φ (r, x)‖) *
              ((‖χ (r, x)‖ + ‖φ (r, x)‖) / 2)) := by
            simp only [hΔV, higgsV]
            ring
          rw [e1, abs_mul, abs_mul, mul_comm M]
          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg _))
            (abs_nonneg _)
          · rw [abs_sub_comm]
            exact abs_norm_sub_norm_le _ _
          · rw [abs_of_nonneg (by positivity)]
            linarith
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine (mul_le_mul h4 hZM (norm_nonneg _) (by positivity)).trans_eq ?_
        ring
      have h5 : ∀ j, ‖2 * Complex.I * (w j : ℂ) * DZ j‖ = 2 * ‖w j * ‖DZ j‖‖ := fun j => by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, Complex.norm_real,
          norm_mul, norm_norm]
        ring
      rw [hid]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add h1 ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h2 j)))) h3))
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (h5 j).le))).trans_eq ?_
      rw [Finset.sum_add_distrib]
      ring
    have hsn := source_norm_le (M := M) (l := |lam|) hM hRc hdivc hu0 (hC r hr) hws hDz hpt
      (abs_nonneg _) (W := ENNReal.ofReal W) (hwW r hr) (hz4 r hr)
    refine hsn.trans (add_le_add ?_ (hCB r hr))
    set Y := D₀ + D + Q r with hY
    have hdiv : eLpNorm (fun x : Plane => ((sdiv (hat adf acf) (r, x) -
        sdiv (hat bdf bcf) (r, x) : ℝ) : ℂ)) 2 volume ≤ Y := by
      refine le_trans ?_ ((hQdiv r hr).trans le_add_self)
      refine (eLpNorm_congr_norm_ae hdivc.aestronglyMeasurable hsdiv.aestronglyMeasurable
        (ae_of_all _ fun x => Complex.norm_real _)).le
    have hu : eLpNorm (fun x => sl φ r x - sl χ r x) 2 volume ≤ Y :=
      (le_self_add.trans (S.prev r hr)).trans (le_add_self.trans le_self_add)
    set k := ENNReal.ofReal M * ENNReal.ofReal W + 2 * ENNReal.ofReal M with hk
    have eK : ENNReal.ofReal K = ENNReal.ofReal (2 * M) +
        (k * ENNReal.ofReal cw + k * ENNReal.ofReal cw) + ENNReal.ofReal (|lam| * M ^ 2) := by
      have e1 : ENNReal.ofReal ((M * W + 2 * M) * cw) = k * ENNReal.ofReal cw := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul hM, ENNReal.ofReal_mul (p := 2) (q := M) zero_le_two,
          ENNReal.ofReal_ofNat]
      rw [hK, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (p := 2) (q := (M * W + 2 * M) * cw) zero_le_two, e1,
        ENNReal.ofReal_ofNat, two_mul (k * ENNReal.ofReal cw)]
    have hsum : ∑ j, k * eLpNorm (fun x : Plane => wpot adf acf bdf bcf j (r, x)) 4 volume ≤
        (k * ENNReal.ofReal cw + k * ENNReal.ofReal cw) * Y := by
      rw [Fin.sum_univ_two, add_mul (k * ENNReal.ofReal cw), mul_assoc k (ENNReal.ofReal cw)]
      exact add_le_add (mul_le_mul_right (hw4 r hr 0) _) (mul_le_mul_right (hw4 r hr 1) _)
    rw [eK, add_mul, add_mul]
    exact add_le_add (add_le_add (mul_le_mul_right hdiv _) hsum) (mul_le_mul_right hu _)
  -- integration in time
  have hDY : ENNReal.ofReal T * (D₀ + D) ≤ Δ := mul_add_le P.le_one D D₀
  have hconst : ∫⁻ _ in Ioo 0 t, (D₀ + D) ≤ Δ :=
    (lintegral_le_const ht.2.le fun _ _ => le_rfl).trans hDY
  have hQt : ∫⁻ r in Ioo 0 t, Q r ≤ ENNReal.ofReal cw * Δ :=
    (lintegral_mono_set (Ioo_subset_Ioo_right ht.2.le)).trans hQi
  have hint : ∫⁻ r in Ioo 0 t, eLpNorm (fun x : Plane =>
      schrOp (hat adf acf) (higgsV lam φ) f (r, x)) 2 volume ≤
        ENNReal.ofReal (K * (1 + cw) + B) * Δ + ENNReal.ofReal (C' * T) * BS := by
    refine (lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).2
      (ae_of_all _ fun r hr => hR r ⟨hr.1, hr.2.trans ht.2⟩))).trans ?_
    have hm : Measurable fun r => ENNReal.ofReal K * (D₀ + D + Q r) :=
      (measurable_const.add hQ).const_mul _
    have hm2 : Measurable fun r => D₀ + D + Q r := measurable_const.add hQ
    have hm3 : Measurable fun _ : ℝ => D₀ + D := measurable_const
    rw [lintegral_add_left hm, lintegral_const_mul _ hm2, lintegral_add_left hm3]
    have h2 : ∫⁻ _ in Ioo 0 t, (ENNReal.ofReal B * (D₀ + D) + ENNReal.ofReal C' * BS) ≤
        ENNReal.ofReal B * Δ + ENNReal.ofReal (C' * T) * BS := by
      refine (lintegral_le_const ht.2.le fun _ _ => le_rfl).trans ?_
      rw [mul_add, mul_left_comm, mul_comm C' T, ENNReal.ofReal_mul P.pos.le, mul_assoc]
      exact add_le_add (mul_le_mul_right hDY _) le_rfl
    refine (add_le_add (mul_le_mul_right (add_le_add hconst hQt) _) h2).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) hB, ENNReal.ofReal_mul hK0,
      ENNReal.ofReal_add zero_le_one hcw, ENNReal.ofReal_one]
    ring
  refine hE.trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl hint

end Pair

end Magnetic.Contraction
