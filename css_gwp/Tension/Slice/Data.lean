module

public import css_gwp.Tension.Slice.Fields
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.Analysis.WeakDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The data and the bounds at a fixed time

Traces of functions which are continuous up to `s = 0`, the identification of the data of the
finite-energy slice `X t 0`, and the uniform bounds given by the energy.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- A function which agrees on the open slab with a function continuous on the closed slab attains
its value at `s = 0` as a trace in `L^p_loc`. -/
theorem hasTrace_of_eqOn_continuousOn {F : Type*} [NormedAddCommGroup F] {S : ℝ} (hS : 0 < S)
    {g U : HPlane → F} {U₀ : Plane → F} (hg : ContinuousOn g (clSlab S)) (hU : EqOn U g (slab S))
    (h0 : (fun x => g (0, x)) =ᵐ[volume] U₀) (p : ℝ≥0∞) : HasTrace p U U₀ := by
  intro K hK
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  set C : ℝ≥0∞ := (volume.restrict K) univ ^ p.toReal⁻¹ with hC
  have hCt : C ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) ?_
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top.ne
  have h1 : Tendsto (fun r : ℝ => C * ENNReal.ofReal r) (𝓝 0) (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := C)
      (ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 (0 : ℝ)))) (Or.inr hCt)
    simpa using this
  obtain ⟨r, hr, hrε⟩ : ∃ r : ℝ, 0 < r ∧ C * ENNReal.ofReal r < ε := by
    have h2 := (h1.mono_left nhdsWithin_le_nhds).eventually_lt_const hε
      (f := fun r : ℝ => C * ENNReal.ofReal r) (l := 𝓝[>] 0)
    obtain ⟨r, hr1, hr2⟩ := (h2.and self_mem_nhdsWithin).exists
    exact ⟨r, hr2, hr1⟩
  have huc := (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous
    (hg.mono (prod_mono (Subset.refl (Icc (0 : ℝ) S)) (subset_univ K)))
  obtain ⟨δ, hδ, h3⟩ := Metric.uniformContinuousOn_iff.1 huc r hr
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hS)] with s hs
  have hsS : s < S := hs.2.trans_le (min_le_right _ _)
  have hsI : s ∈ Icc 0 S := ⟨hs.1.le, hsS.le⟩
  have h0I : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have hsl : ∀ a ∈ Icc (0 : ℝ) S, Continuous fun x : Plane => g (a, x) := fun a ha =>
    hg.comp_continuous (Continuous.prodMk_right a) fun _ => ⟨ha, mem_univ _⟩
  have he : (fun x => U (s, x) - U₀ x) =ᵐ[volume.restrict K] fun x => g (s, x) - g (0, x) := by
    filter_upwards [ae_restrict_of_ae h0] with x hx
    rw [hU (show (s, x) ∈ slab S from ⟨⟨hs.1, hsS⟩, mem_univ _⟩), hx]
  rw [eLpNorm_congr_ae he]
  refine (eLpNorm_le_of_ae_bound (C := r)
    ((hsl s hsI).sub (hsl 0 h0I)).aestronglyMeasurable ?_).trans hrε.le
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  have h4 := h3 (s, x) ⟨hsI, hx⟩ (0, x) ⟨h0I, hx⟩ (by
    rw [Prod.dist_eq]
    simp only [dist_self]
    refine max_lt ?_ hδ
    rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
    exact hs.2.trans_le (min_le_left _ _))
  rw [dist_eq_norm] at h4
  exact h4.le

/-- A function on the open slab whose slices are uniformly bounded in `L²` is in `L²` of the
slab. -/
theorem memLp_slab_of_slices {S : ℝ} {g : HPlane → ℝ} (hg : ContinuousOn g (slab S)) {M : ℝ≥0∞}
    (hM : M ≠ ⊤) (h : ∀ s ∈ Ioo 0 S, eLpNorm (fun x : Plane => g (s, x)) 2 volume ≤ M) :
    MemLp g 2 (volume.restrict (slab S)) := by
  have hm : AEStronglyMeasurable g (volume.restrict (slab S)) :=
    hg.aestronglyMeasurable (isOpen_Ioo.prod isOpen_univ).measurableSet
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  have hmu : (volume.restrict (slab S) : Measure HPlane) =
      (volume.restrict (Ioo 0 S)).prod (volume : Measure Plane) := by
    have h1 := Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure Plane))
      (Ioo 0 S) univ
    rw [Measure.restrict_univ] at h1
    exact h1.symm
  have hb : ∀ s ∈ Ioo 0 S, ∫⁻ x : Plane, ‖g (s, x)‖ₑ ^ (2 : ℝ≥0∞).toReal ≤
      M ^ (2 : ℝ) := by
    intro s hs
    have hc : Continuous fun x : Plane => g (s, x) :=
      hg.comp_continuous (Continuous.prodMk_right s) fun _ => ⟨hs, mem_univ _⟩
    have h2 := h s hs
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hc.aestronglyMeasurable] at h2
    have h3 := ENNReal.rpow_le_rpow h2 (show (0 : ℝ) ≤ 2 by norm_num)
    rw [← ENNReal.rpow_mul] at h3
    norm_num at h3 ⊢
    exact h3
  have hm' := hm.eNorm.pow_const (2 : ℝ≥0∞).toReal
  rw [hmu] at hm' ⊢
  rw [lintegral_prod _ hm']
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo hb) ?_
  rw [setLIntegral_const, Real.volume_Ioo]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hM)
    ENNReal.ofReal_lt_top

section

variable {lam T S t : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}

/-- The classical covariant derivative of the slice at heat-time `s`. -/
theorem covD_dslice (hφ : ContDiffOn ℝ ∞ φ (dboxClosed T S)) (ht : t ∈ Icc 0 T) {s : ℝ}
    (hs : s ∈ Icc 0 S) (j : Fin 2) (x : Plane) :
    covD (sliceA (A.atS s) t) (e j) (dslice φ t s) x = boxCovD T S A (ex j) φ (atPt t (s, x)) := by
  rw [covD_apply, fderiv_dslice hφ ht hs]
  rfl

/-- The classical magnetic field of the slice at heat-time `s`. -/
theorem curv_slice (hA : ContDiffOn ℝ ∞ A (dboxClosed T S)) (ht : t ∈ Icc 0 T) {s : ℝ}
    (hs : s ∈ Icc 0 S) (x : Plane) :
    curv (sliceA (A.atS s) t) (e 0) (e 1) x = boxCurv T S A (ex 0) (ex 1) (atPt t (s, x)) := by
  have h : ∀ j k : Fin 2, fderiv ℝ (fun y => sliceA (A.atS s) t y (e j)) x (e k) =
      fderivWithin ℝ (fun q => A q (inST (ex j))) (dboxClosed T S) (atPt t (s, x))
        (inST (ex k)) := fun j k =>
    fderiv_dslice (f := fun q => A q (inST (ex j))) (hA.clm_apply contDiffOn_const) ht hs x (e k)
  rw [curv_apply, h, h]
  rfl

private theorem conn_apply_e (a : Fin 2 → Plane → ℝ) (x : Plane) (j : Fin 2) :
    conn a x (e j) = a j x := by
  simp only [conn, Fin.sum_univ_two, add_apply, smul_apply, PiLp.proj_apply, e, PiLp.single_apply]
  fin_cases j <;> simp

/-- The weak derivatives of the data `X t 0` are the classical ones. -/
theorem IsSmoothDP.data_ae (h : IsSmoothDP lam T S A φ X) (hS : 0 < S) (ht : t ∈ Icc 0 T) :
    (∀ j, (X t 0).Dφ j =ᵐ[volume] fun x => boxCovD T S A (ex j) φ (atPt t (0, x))) ∧
      (X t 0).F =ᵐ[volume] fun x => boxCurv T S A (ex 0) (ex 1) (atPt t (0, x)) := by
  have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have hslice : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : DSpace → F},
      ContDiffOn ℝ ∞ f (dboxClosed T S) → ContDiff ℝ 1 (dslice f t 0) := by
    intro F _ _ f hf
    refine (contDiffOn_univ.1 ?_).of_le
      (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    exact (contDiffOn_comp_atPt hf ht).comp (contDiff_prodMk_right (0 : ℝ)).contDiffOn
      fun _ _ => ⟨h0, mem_univ _⟩
  have hw : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : DSpace → F},
      ContDiffOn ℝ ∞ f (dboxClosed T S) → ∀ v, HasWeakDeriv univ v (dslice f t 0)
        (fun x => fderiv ℝ (dslice f t 0) x v) := fun hf v =>
    hasWeakDeriv_of_contDiffOn isOpen_univ (hslice hf).contDiffOn v
  have ha : ∀ k, (X t 0).a k = dslice (fun q => A q (dx k)) t 0 := fun k =>
    h.slice_a t ht 0 h0 k
  have hφ : (X t 0).φ = dslice φ t 0 := h.slice_φ t ht 0 h0
  have hAc : ∀ k, ContDiffOn ℝ ∞ (fun q => A q (dx k)) (dboxClosed T S) := fun k =>
    h.smooth_A.clm_apply contDiffOn_const
  refine ⟨fun j => ?_, ?_⟩
  · have h1 := ((X t 0).weak_Dφ j).2
    rw [hφ] at h1
    have h2 := h1.ae_unique isOpen_univ (hw h.smooth_φ (e j))
    rw [Measure.restrict_univ] at h2
    filter_upwards [h2] with x hx
    rw [conn_apply_e, ha] at hx
    rw [fderiv_dslice h.smooth_φ ht h0] at hx
    rw [boxCovD, show inST (ex j) = inST (0, e j) from rfl, ← hx]
    change _ = (X t 0).Dφ j x + Complex.I * (A (atPt t (0, x)) (dx j) : ℂ) * φ (atPt t (0, x)) -
      Complex.I * (A (atPt t (0, x)) (dx j) : ℂ) * φ (atPt t (0, x))
    ring
  · have h1 : ∀ j k : Fin 2, (X t 0).da j k =ᵐ[volume]
        fun x => fderiv ℝ (dslice (fun q => A q (dx k)) t 0) x (e j) := by
      intro j k
      have h2 := (X t 0).weak_da j k
      rw [ha] at h2
      have h3 := h2.ae_unique isOpen_univ (hw (hAc k) (e j))
      rwa [Measure.restrict_univ] at h3
    filter_upwards [h1 0 1, h1 1 0] with x hx hy
    rw [FEConfig.F, hx, hy, fderiv_dslice (hAc 1) ht h0, fderiv_dslice (hAc 0) ht h0]
    rfl

/-- The uniform `L²` bounds for `𝐃φ` and `F₁₂` given by the energy. -/
theorem IsSmoothDP.slice_bounds (h : IsSmoothDP lam T S A φ X) (ht : t ∈ Icc 0 T) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ s ∈ Icc 0 S,
      (∀ j, eLpNorm (fun x => covD (sliceA (A.atS s) t) (e j) (dslice φ t s) x) 2 volume ≤ M) ∧
        eLpNorm (fun x => curv (sliceA (A.atS s) t) (e 0) (e 1) x) 2 volume ≤ M := by
  obtain ⟨M, hM, hb⟩ := h.energy 1
  have hsq : ∀ a : ℝ≥0∞, a ^ 2 ≤ M → a ≤ M + 1 := by
    intro a ha
    rcases le_total a 1 with h1 | h1
    · exact h1.trans le_add_self
    · exact (le_self_pow h1 two_ne_zero).trans (ha.trans le_self_add)
  have hM1 : M + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hM, ENNReal.one_ne_top⟩
  refine ⟨M + 1 + (M + 1), ENNReal.add_ne_top.2 ⟨hM1, hM1⟩, fun s hs => ?_⟩
  have hE := hb t ht s hs
  unfold covEnergy at hE
  set a := sliceA (A.atS s) t with ha
  set u : Plane → ℂ := fun x => φ (s, (t, x)) with hu
  change (∀ j, eLpNorm (fun x => covD a (e j) u x) 2 volume ≤ M + 1 + (M + 1)) ∧
    eLpNorm (fun x => curv a (e 0) (e 1) x) 2 volume ≤ M + 1 + (M + 1)
  refine ⟨fun j => ?_, ?_⟩
  · have h1 : jetNorm (fun J => iterCovD a e J u) 1 2 ^ 2 ≤ M := by
      refine le_trans ?_ (le_add_self.trans hE)
      exact Finset.single_le_sum (f := fun n => jetNorm (fun J => iterCovD a e J u) n 2 ^ 2)
        (fun _ _ => zero_le) (Finset.mem_Icc.2 ⟨le_rfl, le_rfl⟩)
    refine le_trans ?_ ((hsq _ h1).trans le_self_add)
    exact Finset.single_le_sum
      (f := fun J : Fin 1 → Fin 2 => eLpNorm (iterCovD a e (List.ofFn J) u) 2 volume)
      (a := fun _ => j) (fun _ _ => zero_le) (Finset.mem_univ fun _ => j)
  · have h1 : eLpNorm (fun x => 1 - ‖u x‖ ^ 2) 2 volume ^ 2 ≤ M :=
      le_trans (le_self_add.trans le_self_add) hE
    have h2 : gradNorm 0 2 (gaussTension u (curv a (e 0) (e 1))) ^ 2 ≤ M := by
      refine le_trans ?_ ((le_add_self.trans le_self_add).trans hE)
      exact Finset.single_le_sum
        (f := fun n => gradNorm n 2 (gaussTension u (curv a (e 0) (e 1))) ^ 2)
        (fun _ _ => zero_le) (Finset.mem_range.2 Nat.zero_lt_two)
    have h3 : eLpNorm (gaussTension u (curv a (e 0) (e 1))) 2 volume ≤ M + 1 := by
      refine le_trans (le_of_eq ?_) (hsq _ h2)
      simp [gradNorm]
    have h4 : (fun x => curv a (e 0) (e 1) x) =
        (fun x => (1 / 2 : ℝ) • (1 - ‖u x‖ ^ 2)) - gaussTension u (curv a (e 0) (e 1)) := by
      funext x
      simp only [Pi.sub_apply, gaussTension, smul_eq_mul]
      ring
    rw [h4]
    refine (eLpNorm_sub_le one_le_two).trans (add_le_add ?_ h3)
    refine le_trans ?_ (hsq _ h1)
    change eLpNorm ((1 / 2 : ℝ) • fun x => 1 - ‖u x‖ ^ 2) 2 volume ≤ _
    rw [eLpNorm_const_smul]
    refine mul_le_of_le_one_left zero_le ?_
    exact (eNorm_le_iff_norm_le.2 (show ‖(1 / 2 : ℝ)‖ ≤ ‖(1 : ℝ)‖ by norm_num)).trans_eq
      eNorm_one

end

end Magnetic
