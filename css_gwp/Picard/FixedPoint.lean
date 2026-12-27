module

public import css_gwp.Picard.Fields
public import css_gwp.Picard.PathHelmholtz
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Lemma C.2 and the fixed points of the iteration map

The decomposition of a solution of (CSS-DT) into its divergence free part, which solves an
elliptic equation, and its curl free part, which solves a heat equation. Solutions of (CSS-DT) are
exactly the fixed points of the iteration map.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {lam T : ℝ} {X₀ : FEConfig} {a adf acf : Pot} {φ : HPlane → ℂ}

/-- The magnetic field of `spConn a` is smooth where `a` is. -/
private theorem fp_contDiffOn_magField (ha : ∀ k, ContDiffOn ℝ ∞ (a k) (slab T)) :
    ContDiffOn ℝ ∞ (magField (spConn a)) (slab T) := by
  have hΩ := isOpen_slab_picard T
  have e1 : magField (spConn a) =
      fun z => fderiv ℝ (a 1) z (ex 0) - fderiv ℝ (a 0) z (ex 1) :=
    curv_spConn_ex a 0 1
  rw [e1]
  exact (contDiffOn_fderiv_apply hΩ (ha 1) (ex 0)).sub
    (contDiffOn_fderiv_apply hΩ (ha 0) (ex 1))

private theorem fp_contDiffOn_charge (hφ : ContDiffOn ℝ ∞ φ (slab T)) :
    ContDiffOn ℝ ∞ (chargeField φ) (slab T) :=
  (contDiffOn_const.sub ((contDiff_norm_sq ℝ).comp_contDiffOn hφ)).div_const _

private theorem fp_contDiffOn_gauss (ha : ∀ k, ContDiffOn ℝ ∞ (a k) (slab T))
    (hφ : ContDiffOn ℝ ∞ φ (slab T)) :
    ContDiffOn ℝ ∞ (gaussField (spConn a) φ) (slab T) :=
  (fp_contDiffOn_charge hφ).sub (fp_contDiffOn_magField ha)

/-- The `j`-th heat equation of (CSS-DT) says `F_{tj} = K_j + ∂_j G`. -/
private theorem fp_heat_iff (ha : ∀ k, ContDiffOn ℝ ∞ (a k) (slab T))
    (hφ : ContDiffOn ℝ ∞ φ (slab T)) {z : HPlane} (hz : z ∈ slab T) (j : Fin 2) :
    fderiv ℝ (a j) z es - lap ex (a j) z = dtSource a φ (gaussField (spConn a) φ) j z ↔
      fderiv ℝ (a j) z es -
          fderiv ℝ (fun y => fderiv ℝ (a 0) y (ex 0) + fderiv ℝ (a 1) y (ex 1)) z (ex j) =
        fluxK a φ j z + fderiv ℝ (gaussField (spConn a) φ) z (ex j) := by
  have hΩ := isOpen_slab_picard T
  have hF := differentiableAt_of_isOpen hΩ (fp_contDiffOn_magField ha) hz
  have hρ := differentiableAt_of_isOpen hΩ (fp_contDiffOn_charge hφ) hz
  have hg : ∀ l : Fin 2, moment a φ l z + fderiv ℝ (gaussField (spConn a) φ) z (ex l) =
      -fderiv ℝ (magField (spConn a)) z (ex l) := by
    intro l
    have hm : moment a φ l z = -fderiv ℝ (chargeField φ) z (ex l) := by
      rw [show chargeField φ = fun y => (1 - ‖φ y‖ ^ 2) / 2 from rfl,
        fderiv_half_one_sub_normSq (spConn a) (differentiableAt_of_isOpen hΩ hφ hz), neg_neg]
      rfl
    have e1 : gaussField (spConn a) φ = fun w => chargeField φ w - magField (spConn a) w := rfl
    rw [hm, e1, fderiv_fun_sub hρ hF, sub_apply]
    ring
  have hlap := lap_eq_grad_div_add_rot_curl hΩ ha hz j
  have e2 : (fun y => fderiv ℝ (a 1) y (ex 0) - fderiv ℝ (a 0) y (ex 1)) =
      magField (spConn a) := (curv_spConn_ex a 0 1).symm
  rw [e2] at hlap
  unfold dtSource
  simp only [hg, mul_neg, Finset.sum_neg_distrib]
  rw [hlap]
  constructor <;> intro h <;> linear_combination h

/-- A smooth function in `H^∞` belongs to `L⁴`. -/
private theorem fp_memLp_four {f : Plane → ℝ} (hf : Hinf f) : MemLp f 4 volume := by
  obtain ⟨C, hC⟩ := norm_le_hNorm_two
  have h2 : MemLp f 2 volume := hf.2 []
  have hfin : hNorm 2 f < ⊤ := by
    unfold hNorm gradNorm
    exact ENNReal.sum_lt_top.2 fun n _ => ENNReal.sum_lt_top.2 fun J _ => (hf.2 _).eLpNorm_lt_top
  set M : ℝ := (C * hNorm 2 f).toReal with hM
  have hMfin : (C : ℝ≥0∞) * hNorm 2 f ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hfin.ne
  have hb : ∀ x, ‖f x‖ ≤ M := fun x => by
    have := ENNReal.toReal_mono hMfin (hC f hf.1 hfin x)
    rwa [toReal_eNorm] at this
  have hsq : MemLp (fun x => ‖f x‖ ^ (2 : ℝ≥0∞).toReal) 2 volume := by
    refine MemLp.of_le_mul (c := M) h2
      ((hf.1.continuous.norm.rpow_const fun _ => Or.inr (by simp)).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_pow, norm_norm, sq]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  have h42 : (4 : ℝ≥0∞) / 2 = 2 := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
  have := (memLp_norm_rpow_iff (p := 4) (q := 2) (μ := (volume : Measure Plane))
    hf.1.continuous.aestronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top)
  rw [h42] at this
  exact this.1 hsq

/-- Lemma C.2, (C.3) and (C.4): the curl free and the divergence free part of `A`. -/
theorem css_deturck_parts {lam T : ℝ} (hT : 0 < T) {X₀ : FEConfig} (hX₀ : IsBackground X₀) {a : Pot}
    {φ : HPlane → ℂ} (h : IsAffinePath T X₀ a φ) (heq : ∀ z ∈ slab T, SolvesCSSDT lam a φ z) :
    ∃ adf acf : Pot, (∀ k z, a k z = adf k z + acf k z) ∧
      (∀ t ∈ Icc 0 T, IsHelmholtz 4 (a.at t) (adf.at t) (acf.at t)) ∧
      (∀ k, HinfPath T (acf k)) ∧ (∀ k, HinfPath T fun z => adf k z - X₀.a k z.2) ∧
      (∀ t ∈ Ioo 0 T, ∃ Kdf Kcf : Fin 2 → Plane → ℝ,
        IsHelmholtz 2 (fun j x => fluxK a φ j (t, x)) Kdf Kcf ∧
          ∀ j, (fun x : Plane => fderiv ℝ (acf j) (t, x) es - lap ex (acf j) (t, x)) =ᵐ[volume]
            fun x => Kcf j x + fderiv ℝ (gaussField (spConn a) φ) (t, x) (ex j)) ∧
      ∀ z ∈ slab T, ∀ j, lap ex (adf j) z = ∑ l, eps l j *
        fderiv ℝ (fun w => (1 - ‖φ w‖ ^ 2) / 2 - gaussField (spConn a) φ w) z (ex l) := by
  have hΩ := isOpen_slab_picard T
  obtain ⟨B, C, hB, hC, -, hp⟩ := HinfPath.helmholtz hT h.a
  set adf : Pot := fun k z => a k z - C k z with hadf
  have hsplit : ∀ k z, a k z = adf k z + C k z := fun k z => by
    simp only [hadf, sub_add_cancel]
  have hadfB : ∀ k, ∀ z ∈ Icc 0 T ×ˢ (univ : Set Plane), adf k z - X₀.a k z.2 = B k z := by
    intro k z hz
    have := (hp z hz).1 k
    simp only [hadf]
    linear_combination this
  have hP : ∀ k, HinfPath T fun z => adf k z - X₀.a k z.2 := fun k => (hB k).congr (hadfB k)
  have ha := h.contDiffOn_a hX₀
  have hφ := h.contDiffOn_φ hX₀
  have hacf : ∀ k, ContDiffOn ℝ ∞ (C k) (slab T) := fun k =>
    (hC k).1.mono (slab_subset_closed T)
  have hadfs : ∀ k, ContDiffOn ℝ ∞ (adf k) (slab T) := fun k => (ha k).sub (hacf k)
  -- the slices up to the boundary
  have hBs : ∀ t ∈ Icc 0 T, ∀ k, ContDiff ℝ ∞ fun x : Plane => B k (t, x) := fun t ht k =>
    contDiff_slice_closed (hB k).1 ht
  have hCs : ∀ t ∈ Icc 0 T, ∀ k, ContDiff ℝ ∞ fun x : Plane => C k (t, x) := fun t ht k =>
    contDiff_slice_closed (hC k).1 ht
  have hadfx : ∀ t ∈ Icc 0 T, ∀ k, (fun x : Plane => adf k (t, x)) =
      fun x => X₀.a k x + B k (t, x) := by
    intro t ht k
    funext x
    have := hadfB k (t, x) ⟨ht, mem_univ x⟩
    linear_combination this
  have hdiv0 : ∀ t ∈ Icc 0 T, ∀ x : Plane,
      fderiv ℝ (fun y => adf 0 (t, y)) x (e 0) +
        fderiv ℝ (fun y => adf 1 (t, y)) x (e 1) = 0 := by
    intro t ht x
    have d : ∀ k, DifferentiableAt ℝ (X₀.a k) x ∧ DifferentiableAt ℝ (fun y => B k (t, y)) x :=
      fun k => ⟨(hX₀.smooth_a k).differentiable (by simp) _,
        (hBs t ht k).differentiable (by simp) _⟩
    have h1 := hX₀.div_eq_zero x
    have h2 := (hp (t, x) ⟨ht, mem_univ x⟩).2.1
    rw [Fin.sum_univ_two] at h1
    change fderiv ℝ (fun y => B 0 (t, y)) x (e 0) +
      fderiv ℝ (fun y => B 1 (t, y)) x (e 1) = 0 at h2
    rw [hadfx t ht 0, hadfx t ht 1, fderiv_fun_add (d 0).1 (d 0).2,
      fderiv_fun_add (d 1).1 (d 1).2, add_apply, add_apply]
    linear_combination h1 + h2
  have hcurl0 : ∀ t ∈ Icc 0 T, ∀ x : Plane,
      fderiv ℝ (fun y => C 1 (t, y)) x (e 0) - fderiv ℝ (fun y => C 0 (t, y)) x (e 1) = 0 :=
    fun t ht x => (hp (t, x) ⟨ht, mem_univ x⟩).2.2
  have hcurls : ∀ z ∈ slab T, fderiv ℝ (C 1) z (ex 0) - fderiv ℝ (C 0) z (ex 1) = 0 := by
    rintro ⟨t, x⟩ hz
    have := hcurl0 t (Ioo_subset_Icc_self hz.1) x
    rwa [fderiv_slice_slab (hacf 1) hz.1, fderiv_slice_slab (hacf 0) hz.1] at this
  have hdivs : ∀ z ∈ slab T, fderiv ℝ (adf 0) z (ex 0) + fderiv ℝ (adf 1) z (ex 1) = 0 := by
    rintro ⟨t, x⟩ hz
    have := hdiv0 t (Ioo_subset_Icc_self hz.1) x
    rwa [fderiv_slice_slab (hadfs 0) hz.1, fderiv_slice_slab (hadfs 1) hz.1] at this
  have hzero : ∀ (f : HPlane → ℝ), (∀ z ∈ slab T, f z = 0) → ∀ z ∈ slab T, ∀ v,
      fderiv ℝ f z v = 0 := by
    intro f hf z hz v
    have : f =ᶠ[𝓝 z] fun _ => (0 : ℝ) := Filter.eventually_of_mem (hΩ.mem_nhds hz) hf
    rw [this.fderiv_eq]
    simp
  have hgs := fp_contDiffOn_gauss ha hφ
  refine ⟨adf, C, hsplit, fun t ht => ?_, hC, hP, fun t ht => ?_, fun z hz j => ?_⟩
  · -- the decomposition in `L⁴`
    have hadfsm : ∀ k, ContDiff ℝ ∞ fun x : Plane => adf k (t, x) := fun k => by
      rw [hadfx t ht k]
      exact (hX₀.smooth_a k).add (hBs t ht k)
    refine ⟨fun k => ?_, fun k => fp_memLp_four ((hC k).slice hT t ht),
      fun k => Eventually.of_forall fun x => hsplit k (t, x), fun χ hχ hc => ?_,
      fun χ hχ hc => ?_⟩
    · change MemLp (fun x : Plane => adf k (t, x)) 4 volume
      rw [hadfx t ht k]
      exact (X₀.memLp_a k).add (fp_memLp_four ((hB k).slice hT t ht))
    · simpa only [one_mul, Pot.at] using weak_of_classical (s := 1) (hadfsm 0) (hadfsm 1)
        (v := e 0) (w := e 1) (fun x => by simpa only [one_mul] using hdiv0 t ht x) hχ hc
    · simpa only [neg_one_mul, ← sub_eq_add_neg, Pot.at] using
        weak_of_classical (s := -1) (hCs t ht 1) (hCs t ht 0) (v := e 0) (w := e 1)
          (fun x => by simpa only [neg_one_mul, ← sub_eq_add_neg] using hcurl0 t ht x) hχ hc
  · -- the heat equation
    have htI := Ioo_subset_Icc_self ht
    have hz : ∀ x : Plane, ((t, x) : HPlane) ∈ slab T := fun x => ⟨ht, mem_univ x⟩
    have hKH : ∀ j, Hinf fun x : Plane => fluxK a φ j (t, x) := fun j => by
      obtain ⟨K, hK, he⟩ := (IsAffinePath.fields hT hX₀ h).2.2.2.2.2.2.1 j
      have e1 : (fun x : Plane => fluxK a φ j (t, x)) = fun x => K (t, x) :=
        funext fun x => he (t, x) (hz x)
      rw [e1]
      exact hK.slice hT t htI
    have hBH : ∀ j, Hinf fun x : Plane => fderiv ℝ (adf j) (t, x) es := fun j => by
      have := ((hP j).tderiv hT).slice hT t htI
      have e1 : (fun x : Plane => tderiv T (fun z => adf j z - X₀.a j z.2) (t, x)) =
          fun x => fderiv ℝ (adf j) (t, x) es := by
        funext x
        have hX : DifferentiableAt ℝ (X₀.a j) x :=
          (hX₀.smooth_a j).differentiable (by simp) _
        rw [tderiv_eq (hP j).1 (t, x) (hz x), fderiv_fun_sub (g := fun w : HPlane => X₀.a j w.2)
          (differentiableAt_of_isOpen hΩ (hadfs j) (hz x))
          (hX.comp ((t, x) : HPlane) differentiableAt_snd), sub_apply,
          fderiv_comp_snd_es (z := (t, x)) hX, sub_zero]
      rwa [e1] at this
    set E : Fin 2 → HPlane → ℝ := fun j z =>
      slabHeat (C j) z - fderiv ℝ (gaussField (spConn a) φ) z (ex j) with hE
    have hEs : ∀ j, ContDiffOn ℝ ∞ (E j) (slab T) := fun j =>
      (contDiffOn_slabHeat hΩ (hacf j)).sub (contDiffOn_fderiv_apply hΩ hgs (ex j))
    have hEK : ∀ j x, E j (t, x) = fluxK a φ j (t, x) - fderiv ℝ (adf j) (t, x) es := by
      intro j x
      have hel := (fp_heat_iff ha hφ (hz x) j).1 ((heq (t, x) (hz x)).heat j)
      have d : ∀ k, DifferentiableAt ℝ (adf k) (t, x) ∧ DifferentiableAt ℝ (C k) (t, x) :=
        fun k => ⟨differentiableAt_of_isOpen hΩ (hadfs k) (hz x),
          differentiableAt_of_isOpen hΩ (hacf k) (hz x)⟩
      have e1 : ∀ k, a k = fun w => adf k w + C k w := fun k => funext (hsplit k)
      have e2 : fderiv ℝ (a j) (t, x) es =
          fderiv ℝ (adf j) (t, x) es + fderiv ℝ (C j) (t, x) es := by
        rw [e1 j, fderiv_fun_add (d j).1 (d j).2, add_apply]
      have e3 : (fun y => fderiv ℝ (a 0) y (ex 0) + fderiv ℝ (a 1) y (ex 1)) =ᶠ[𝓝 (t, x)]
          fun y => fderiv ℝ (C 0) y (ex 0) + fderiv ℝ (C 1) y (ex 1) := by
        refine Filter.eventually_of_mem (hΩ.mem_nhds (hz x)) fun y hy => ?_
        have dy : ∀ k, DifferentiableAt ℝ (adf k) y ∧ DifferentiableAt ℝ (C k) y :=
          fun k => ⟨differentiableAt_of_isOpen hΩ (hadfs k) hy,
            differentiableAt_of_isOpen hΩ (hacf k) hy⟩
        have e4 : ∀ k : Fin 2, fderiv ℝ (a k) y (ex k) =
            fderiv ℝ (adf k) y (ex k) + fderiv ℝ (C k) y (ex k) := fun k => by
          rw [e1 k, fderiv_fun_add (dy k).1 (dy k).2, add_apply]
        have := hdivs y hy
        change fderiv ℝ (a 0) y (ex 0) + fderiv ℝ (a 1) y (ex 1) =
          fderiv ℝ (C 0) y (ex 0) + fderiv ℝ (C 1) y (ex 1)
        rw [e4, e4]
        linear_combination this
      have hlap := lap_eq_grad_div_add_rot_curl hΩ hacf (hz x) j
      simp only [hzero _ hcurls _ (hz x), mul_zero, Finset.sum_const_zero, add_zero] at hlap
      rw [e2, e3.fderiv_eq, ← hlap] at hel
      simp only [hE, slabHeat]
      linear_combination hel
    have hcurlE : ∀ x : Plane, fderiv ℝ (fun y => E 1 (t, y)) x (e 0) -
        fderiv ℝ (fun y => E 0 (t, y)) x (e 1) = 0 := by
      intro x
      rw [fderiv_slice_slab (hEs 1) ht, fderiv_slice_slab (hEs 0) ht]
      have key : ∀ j l : Fin 2, fderiv ℝ (E j) (t, x) (ex l) =
          slabHeat (fun w => fderiv ℝ (C j) w (ex l)) (t, x) -
            fderiv ℝ (fun w => fderiv ℝ (gaussField (spConn a) φ) w (ex j)) (t, x) (ex l) := by
        intro j l
        simp only [hE]
        rw [fderiv_fun_sub
          (differentiableAt_of_isOpen hΩ (contDiffOn_slabHeat hΩ (hacf j)) (hz x))
          (differentiableAt_of_isOpen hΩ (contDiffOn_fderiv_apply hΩ hgs (ex j)) (hz x)),
          sub_apply, fderiv_slabHeat hΩ (hacf j) (ex l) (hz x)]
      have d1 := contDiffOn_fderiv_apply hΩ (hacf 1) (ex 0)
      have d0 := contDiffOn_fderiv_apply hΩ (hacf 0) (ex 1)
      have hh : slabHeat (fun w => fderiv ℝ (C 1) w (ex 0) - fderiv ℝ (C 0) w (ex 1)) (t, x) =
          0 := by
        rw [slabHeat_congr (g := fun _ => (0 : ℝ)) hΩ hcurls (hz x)]
        simp [slabHeat, lap]
      rw [slabHeat_sub hΩ d1 d0 (hz x)] at hh
      rw [key, key, fderiv_comm_of_isOpen hΩ hgs (hz x) (ex 0) (ex 1)]
      linear_combination hh
    have hEx : ∀ j, ContDiff ℝ ∞ fun x : Plane => E j (t, x) := fun j =>
      contDiff_slice_slab (hEs j) ht
    refine ⟨fun j x => fderiv ℝ (adf j) (t, x) es, fun j x => E j (t, x), ?_, fun j => ?_⟩
    · refine ⟨fun j => (hBH j).2 [], fun j => ?_, fun j => ?_, fun χ hχ hc => ?_,
        fun χ hχ hc => ?_⟩
      · exact (((hKH j).2 []).sub ((hBH j).2 [])).ae_eq
          (Eventually.of_forall fun x => (hEK j x).symm)
      · refine Eventually.of_forall fun x => ?_
        simp only [hEK, add_sub_cancel]
      · have hdt : ∀ x : Plane,
            fderiv ℝ (fun y => fderiv ℝ (adf 0) (t, y) es) x (e 0) +
              fderiv ℝ (fun y => fderiv ℝ (adf 1) (t, y) es) x (e 1) = 0 := by
          intro x
          have d : ∀ k : Fin 2,
              DifferentiableAt ℝ (fun w => fderiv ℝ (adf k) w (ex k)) (t, x) := fun k =>
            differentiableAt_of_isOpen hΩ
              (contDiffOn_fderiv_apply hΩ (hadfs k) (ex k)) (hz x)
          have h1 := hzero _ hdivs (t, x) (hz x) es
          rw [fderiv_fun_add (d 0) (d 1), add_apply,
            fderiv_comm_of_isOpen hΩ (hadfs 0) (hz x),
            fderiv_comm_of_isOpen hΩ (hadfs 1) (hz x)] at h1
          rw [fderiv_slice_slab (f := fun w => fderiv ℝ (adf 0) w es)
              (contDiffOn_fderiv_apply hΩ (hadfs 0) es) ht,
            fderiv_slice_slab (f := fun w => fderiv ℝ (adf 1) w es)
              (contDiffOn_fderiv_apply hΩ (hadfs 1) es) ht]
          exact h1
        simpa only [one_mul] using weak_of_classical (s := 1) (hBH 0).1 (hBH 1).1
          (v := e 0) (w := e 1) (fun x => by simpa only [one_mul] using hdt x) hχ hc
      · simpa only [neg_one_mul, ← sub_eq_add_neg] using
          weak_of_classical (s := -1) (hEx 1) (hEx 0) (v := e 0) (w := e 1)
            (fun x => by simpa only [neg_one_mul, ← sub_eq_add_neg] using hcurlE x) hχ hc
    · refine Eventually.of_forall fun x => ?_
      simp only [hE, slabHeat, sub_add_cancel]
  · -- the elliptic equation
    have hlap := lap_eq_grad_div_add_rot_curl hΩ hadfs hz j
    have e1 : (fun w => (1 - ‖φ w‖ ^ 2) / 2 - gaussField (spConn a) φ w) =
        magField (spConn a) := by
      funext w
      simp only [gaussField, gaussTension, sub_sub_cancel]
    have e2 : (fun y => fderiv ℝ (adf 1) y (ex 0) - fderiv ℝ (adf 0) y (ex 1)) =ᶠ[𝓝 z]
        magField (spConn a) := by
      refine Filter.eventually_of_mem (hΩ.mem_nhds hz) fun y hy => ?_
      have dy : ∀ k, DifferentiableAt ℝ (adf k) y ∧ DifferentiableAt ℝ (C k) y :=
        fun k => ⟨differentiableAt_of_isOpen hΩ (hadfs k) hy,
          differentiableAt_of_isOpen hΩ (hacf k) hy⟩
      have e4 : ∀ k l : Fin 2, fderiv ℝ (a k) y (ex l) =
          fderiv ℝ (adf k) y (ex l) + fderiv ℝ (C k) y (ex l) := fun k l => by
        have : a k = fun w => adf k w + C k w := funext (hsplit k)
        rw [this, fderiv_fun_add (dy k).1 (dy k).2, add_apply]
      have h3 : magField (spConn a) y =
          fderiv ℝ (a 1) y (ex 0) - fderiv ℝ (a 0) y (ex 1) :=
        congrFun (curv_spConn_ex a 0 1) y
      have := hcurls y hy
      change fderiv ℝ (adf 1) y (ex 0) - fderiv ℝ (adf 0) y (ex 1) = magField (spConn a) y
      rw [h3, e4, e4]
      linear_combination -this
    have h0 : ∀ v, fderiv ℝ (fun y => fderiv ℝ (adf 0) y (ex 0) +
        fderiv ℝ (adf 1) y (ex 1)) z v = 0 := hzero _ hdivs z hz
    rw [hlap, h0, zero_add, e1, e2.fderiv_eq]

/-- Solutions of (CSS-DT) are the fixed points of the iteration map. -/
theorem fixed_point_iff {lam T : ℝ} (hT : 0 < T) {X₀ : FEConfig} (hX₀ : IsBackground X₀)
    {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ} (hI : IsAffineDatum X₀ aI φI) {a : Pot}
    {φ : HPlane → ℂ} (h : IsAffinePath T X₀ a φ) :
    (∃ adf acf : Pot, (∀ k z, a k z = adf k z + acf k z) ∧
      IterationStep lam T X₀ aI φI a φ adf acf φ ∧ SolvesPrev T a φ) ↔
    (∀ z ∈ slab T, SolvesCSSDT lam a φ z) ∧ (∀ k x, a k (0, x) = aI k x) ∧
      ∀ x, φ (0, x) = φI x := by
  have hΩ := isOpen_slab_picard T
  have ha := h.contDiffOn_a hX₀
  have hφ := h.contDiffOn_φ hX₀
  have hgs := fp_contDiffOn_gauss ha hφ
  constructor
  · rintro ⟨adf, acf, hsplit, hstep, hprev⟩
    have ehat : hat adf acf = a := by
      funext k z
      exact (hsplit k z).symm
    have hinit := hstep.init hT
    rw [ehat] at hinit
    refine ⟨fun z hz => ⟨?_, fun j => ?_⟩, hinit.1, hinit.2⟩
    · have := hstep.iterate.schrodinger z hz
      rwa [ehat] at this
    · -- the Gauss tension field is that of the data
      have hg : ∀ y ∈ slab T, gaussField (spConn a) φ y = gaussI aI φI y.2 := by
        intro y hy
        have := iterate_curv hstep y hy
        rw [ehat] at this
        change chargeField φ y - magField (spConn a) y = _
        rw [this, sub_sub_cancel]
      have hel := iterate_electric hstep hprev z hz j
      rw [ehat] at hel
      rw [fp_heat_iff ha hφ hz j]
      have hdg : fderiv ℝ (gaussField (spConn a) φ) z (ex j) =
          fderiv ℝ (gaussI aI φI) z.2 (e j) := by
        have : gaussField (spConn a) φ =ᶠ[𝓝 z] fun w => gaussI aI φI w.2 :=
          Filter.eventually_of_mem (hΩ.mem_nhds hz) hg
        rw [this.fderiv_eq, fderiv_comp_snd_ex (hstep.contDiff_gaussI.differentiable (by simp) _)]
      have e1 : (fun y => dtConn a y (ex j)) = a j := funext fun y => dtConn_ex _ _ _
      have e2 : (fun y => dtConn a y es) =ᶠ[𝓝 z]
          fun y => fderiv ℝ (a 0) y (ex 0) + fderiv ℝ (a 1) y (ex 1) := by
        refine Filter.eventually_of_mem (hΩ.mem_nhds hz) fun y hy => ?_
        change dtConn a y es = _
        rw [dtConn_es, sdiv_eq_sum_fderiv
          (fun k => differentiableAt_of_isOpen hΩ (ha k) hy), Fin.sum_univ_two]
      unfold curv at hel
      rw [e1, e2.fderiv_eq] at hel
      rw [hdg]
      exact hel
  · rintro ⟨hsol, ha0, hφ0⟩
    obtain ⟨adf, acf, hsplit, hH, hcf, hdf, hheat, hell⟩ := css_deturck_parts hT hX₀ h hsol
    have ehat : hat adf acf = a := by
      funext k z
      exact (hsplit k z).symm
    have hprev : SolvesPrev T a φ := by
      refine ⟨fun z => sdiv a z + higgsV lam φ z, fun z hz => ?_⟩
      exact (hsol z hz).schrodinger
    have h0I : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    -- the Gauss tension field is conserved
    have hg : ∀ t ∈ Ioo 0 T, ∀ x, gaussField (spConn a) φ (t, x) = gaussI aI φI x := by
      intro t ht x
      have F := IsAffinePath.fields hT hX₀ h
      set Gp : HPlane → ℝ := fun z => chargeField φ z -
        (sderiv 0 (a 1) z - sderiv 1 (a 0) z) with hGp
      have hGpP : HinfPath T Gp := F.2.2.1.sub F.2.2.2.1
      have hGg : EqOn Gp (gaussField (spConn a) φ) (slab T) := by
        intro y hy
        have h3 : magField (spConn a) y =
            fderiv ℝ (a 1) y (ex 0) - fderiv ℝ (a 0) y (ex 1) :=
          congrFun (curv_spConn_ex a 0 1) y
        change chargeField φ y - (sderiv 0 (a 1) y - sderiv 1 (a 0) y) =
          chargeField φ y - magField (spConn a) y
        have d : ∀ k, DifferentiableAt ℝ (a k) y := fun k =>
          differentiableAt_of_isOpen hΩ (ha k) hy
        rw [h3]
        unfold sderiv
        rw [fderiv_slice (s := y.1) (x := y.2) (d 1), fderiv_slice (s := y.1) (x := y.2) (d 0)]
        rfl
      have hcss : ∀ y ∈ slab T, SolvesCSS lam (dtConn a) φ y :=
        (css_deturck_iff hΩ (fun k => (ha k).of_le (WithTop.coe_le_coe.2 le_top))
          (hφ.of_le (WithTop.coe_le_coe.2 le_top))).2 hsol
      have hA : ContDiffOn ℝ 3 (dtConn a) (slab T) :=
        contDiffOn_dtConn hΩ (m := ∞) ha (WithTop.coe_le_coe.2 le_top)
      have hgd : gaussField (dtConn a) φ = gaussField (spConn a) φ := by
        have : magField (dtConn a) = magField (spConn a) := by
          funext y
          simp only [magField, curv, dtConn_ex, spConn_ex]
        unfold gaussField
        rw [this]
      have htr := transport_gauss hΩ hA (hφ.of_le (WithTop.coe_le_coe.2 le_top)) hcss
      rw [hgd] at htr
      have hcont : ContinuousOn (fun s : ℝ => Gp (s, x)) (Icc 0 t) := by
        have h1 : ContinuousOn (fun s : ℝ => Gp (s, x)) (Icc 0 T) :=
          hGpP.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
            fun s hs => ⟨hs, mem_univ x⟩
        exact h1.mono (Icc_subset_Icc le_rfl ht.2.le)
      have hder : ∀ s ∈ Ioo 0 t, HasDerivAt (fun s : ℝ => Gp (s, x)) 0 s := by
        intro s hs
        have hz : ((s, x) : HPlane) ∈ slab T := ⟨⟨hs.1, hs.2.trans ht.2⟩, mem_univ x⟩
        have h1 := (differentiableAt_of_isOpen hΩ hgs hz).hasFDerivAt.comp_hasDerivAt s
          (HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s x))
        have h2 : HasDerivAt (fun s : ℝ => gaussField (spConn a) φ (s, x)) 0 s := by
          have h3 := htr (s, x) hz
          exact h1.congr_deriv h3
        refine h2.congr_of_eventuallyEq ?_
        have : ∀ᶠ r in 𝓝 s, r ∈ Ioo 0 T := isOpen_Ioo.mem_nhds hz.1
        exact this.mono fun r hr => hGg (show ((r, x) : HPlane) ∈ slab T from ⟨hr, mem_univ x⟩)
      obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => Gp (s, x)) (fun _ => 0)
        ht.1 hcont hder
      have h00 : Gp (t, x) = Gp (0, x) := by
        have := (div_eq_zero_iff.1 hc.symm).resolve_right (by simpa using ht.1.ne')
        linear_combination this
      have h01 : Gp (0, x) = gaussI aI φI x := by
        have ec : ∀ (y : Plane) (j : Fin 2), conn aI y (e j) = aI j y := fun y j => by
          fin_cases j <;> simp [conn, e, Fin.sum_univ_two]
        have ea : ∀ k, (fun y : Plane => a k (0, y)) = aI k := fun k => funext (ha0 k)
        simp only [hGp, chargeField, sderiv, gaussI, gaussTension, curv, ec, ea, hφ0]
      rw [← hGg (show ((t, x) : HPlane) ∈ slab T from ⟨ht, mem_univ x⟩), h00, h01]
    have hdg : ∀ t ∈ Ioo 0 T, ∀ x j, fderiv ℝ (gaussField (spConn a) φ) (t, x) (ex j) =
        fderiv ℝ (gaussI aI φI) x (e j) := by
      intro t ht x j
      rw [← fderiv_slice_slab hgs ht]
      have : (fun y => gaussField (spConn a) φ (t, y)) = gaussI aI φI := funext (hg t ht)
      rw [this]
    have hdiv : ∀ z ∈ slab T, sdiv adf z = 0 := by
      rintro ⟨t, x⟩ hz
      have ht : t ∈ Icc 0 T := Ioo_subset_Icc_self hz.1
      have hs : ∀ k, ContDiff ℝ ∞ fun y : Plane => adf k (t, y) := fun k => by
        have h1 := (contDiff_slice_closed (hdf k).1 ht).add (hX₀.smooth_a k)
        simpa only [sub_add_cancel] using h1
      have := classical_of_weak (s := 1) (v := e 0) (w := e 1) (hs 0) (hs 1)
        (fun χ hχ hc => by simpa only [one_mul, Pot.at] using (hH t ht).div_free χ hχ hc) x
      rw [one_mul] at this
      simpa only [sdiv, Fin.sum_univ_two] using this
    have h0H := hH 0 h0I
    have ea0 : a.at 0 = aI := by
      funext k x
      exact ha0 k x
    have hstep : IterationStep lam T X₀ aI φI a φ adf acf φ := by
      refine ⟨hX₀, hI, h, Or.inl ⟨hprev, hφ0⟩, ?_, by rwa [ehat], hcf⟩
      refine ⟨fun z hz => ?_, fun t ht => ?_, fun z hz j => ?_, hdiv, fun t ht j => ?_,
        ea0 ▸ h0H, hφ0⟩
      · rw [ehat]
        exact (hsol z hz).schrodinger
      · obtain ⟨Kdf, Kcf, hK, hE⟩ := hheat t ht
        refine ⟨Kdf, Kcf, hK, fun j => ?_⟩
        filter_upwards [hE j] with x hx
        rw [hx, hdg t ht]
      · rw [hell z hz j]
        have : (fun w => (1 - ‖φ w‖ ^ 2) / 2 - gaussField (spConn a) φ w) =ᶠ[𝓝 z]
            fun w => (1 - ‖φ w‖ ^ 2) / 2 - gaussI aI φI w.2 := by
          refine Filter.eventually_of_mem (hΩ.mem_nhds hz) fun y hy => ?_
          exact congrArg (fun r => (1 - ‖φ y‖ ^ 2) / 2 - r) (hg y.1 hy.1 y.2)
        rw [this.fderiv_eq]
      · have h1 := (((hdf j).slice hT t ht).2 []).sub (((hdf j).slice hT 0 h0I).2 [])
        refine h1.ae_eq (Eventually.of_forall fun x => ?_)
        change (adf j (t, x) - X₀.a j x) - (adf j (0, x) - X₀.a j x) =
          adf j (t, x) - adf j (0, x)
        ring
    exact ⟨adf, acf, hsplit, hstep, hprev⟩

end Magnetic
