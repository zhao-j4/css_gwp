module

public import css_gwp.Tension.SchrodingerDiff.Fields
import css_gwp.Tension.HeatTools.Uniqueness
import css_gwp.Caloric.MagneticDiff
import css_gwp.Caloric.TraceMap.Basic
import css_gwp.Caloric.GradientSmoothing.Tools
import css_gwp.Magnetic.Parabolic.Norms

/-!
# Section 6: the difference of the sources at heat-times above `s₀`

`∫_{s₀}^S ‖s δ(s^{1/2}𝐃)^{(n)} N(s)‖₂ ds/s ≤ C log^{1/2}(S/s₀) (s₀^{1/2} + dist)`, where `N` is
the source of the equation for the Schrödinger tension field, given the bounds for the electric
fields.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

private theorem scaleNorm_const_mul_mul_le {I : Set ℝ} {c : ℝ≥0∞} (hc : c ≠ ⊤) {f g : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict I)) (hg : AEMeasurable g (volume.restrict I)) :
    scaleNorm I 1 (fun s => c * (f s * g s)) ≤ c * (scaleNorm I 2 f * scaleNorm I 2 g) := by
  obtain ⟨c', rfl⟩ : ∃ c' : ℝ≥0, (c' : ℝ≥0∞) = c := ⟨c.toNNReal, ENNReal.coe_toNNReal hc⟩
  exact (scaleNorm_const_mul_le (g := fun s => f s * g s) c' (hf.mul hg)).trans
    (mul_le_mul' le_rfl (scaleNorm_one_mul_le hf hg))

/-- The integral of the five products which bound the difference of the sources. -/
private theorem lintegral_five_le {I : Set ℝ} {a g q Δ w : ℝ → ℝ≥0∞}
    (ha : AEMeasurable a (volume.restrict I)) (hg : AEMeasurable g (volume.restrict I))
    (hq : AEMeasurable q (volume.restrict I)) (hΔ : AEMeasurable Δ (volume.restrict I))
    (hw : AEMeasurable w (volume.restrict I)) {c ρ ρ' : ℝ≥0∞} (hc : c ≠ ⊤) (hρ : ρ ≠ ⊤)
    (hρ' : ρ' ≠ ⊤) :
    ∫⁻ s in I, (a s * g s + q s * Δ s + c * (g s * Δ s) + ρ * (g s * g s) +
        ρ' * (g s * w s)) * ENNReal.ofReal s⁻¹ ≤
      scaleNorm I 2 a * scaleNorm I 2 g + scaleNorm I 2 q * scaleNorm I 2 Δ +
        c * (scaleNorm I 2 g * scaleNorm I 2 Δ) + ρ * (scaleNorm I 2 g * scaleNorm I 2 g) +
        ρ' * (scaleNorm I 2 g * scaleNorm I 2 w) := by
  rw [← scaleNorm_one_eq (g := fun s => a s * g s + q s * Δ s + c * (g s * Δ s) +
    ρ * (g s * g s) + ρ' * (g s * w s))
    (((((ha.mul hg).add (hq.mul hΔ)).add ((hg.mul hΔ).const_mul c)).add
    ((hg.mul hg).const_mul ρ)).add ((hg.mul hw).const_mul ρ'))]
  refine (scaleNorm_add_le le_rfl _ _).trans (add_le_add ?_
    (scaleNorm_const_mul_mul_le hρ' hg hw))
  refine (scaleNorm_add_le le_rfl _ _).trans (add_le_add ?_
    (scaleNorm_const_mul_mul_le hρ hg hg))
  refine (scaleNorm_add_le le_rfl _ _).trans (add_le_add ?_
    (scaleNorm_const_mul_mul_le hc hg hΔ))
  exact (scaleNorm_add_le le_rfl _ _).trans (add_le_add (scaleNorm_one_mul_le ha hg)
    (scaleNorm_one_mul_le hq hΔ))

theorem lap_ofReal_comp {S : ℝ} {f : HPlane → ℝ} (hf : ContDiffOn ℝ ∞ f (slab S))
    {z : HPlane} (hz : z ∈ slab S) :
    lap ex (fun w => (f w : ℂ)) z = ((lap ex f z : ℝ) : ℂ) := by
  have hΩ := isOpen_slab S
  have hd : ∀ y ∈ slab S, DifferentiableAt ℝ f y := fun y hy =>
    (hf.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
  have h1 : ∀ j : Fin 2, fderiv ℝ (fun y => fderiv ℝ (fun w => (f w : ℂ)) y (ex j)) z (ex j) =
      ((fderiv ℝ (fun y => fderiv ℝ f y (ex j)) z (ex j) : ℝ) : ℂ) := by
    intro j
    have he : (fun y => fderiv ℝ (fun w => (f w : ℂ)) y (ex j)) =ᶠ[𝓝 z]
        fun y => ((fderiv ℝ f y (ex j) : ℝ) : ℂ) := by
      filter_upwards [hΩ.mem_nhds hz] with y hy
      exact fderiv_ofReal (hd y hy) _
    have hdd : DifferentiableAt ℝ (fun y => fderiv ℝ f y (ex j)) z :=
      ((contDiffOn_fderiv_apply hΩ hf (ex j)).contDiffAt
        (hΩ.mem_nhds hz)).differentiableAt (by simp)
    rw [he.fderiv_eq]
    exact fderiv_ofReal hdd _
  simp only [lap, h1, Complex.ofReal_sum]

/-- The complexification of a bounded solution of the heat equation is given by the heat
propagator from the time `r`. -/
private theorem ofReal_heat_rep {S r : ℝ} {f : HPlane → ℝ} (hf : ContDiffOn ℝ ∞ f (slab S))
    (heq : ∀ z ∈ slab S, fderiv ℝ f z es = lap ex f z) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hb : ∀ s ∈ Ioo 0 S, eLpNorm (fun x : Plane => f (s, x)) 2 volume ≤ M) (hr : 0 < r)
    {τ : ℝ} (hτ : τ ∈ Ioo 0 (S - r)) :
    (fun x : Plane => (f (τ + r, x) : ℂ)) = heat τ (fun y => (f (r, y) : ℂ)) := by
  have hfc : ContDiffOn ℝ ∞ (fun w => (f w : ℂ)) (slab S) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hf
  have heqc : ∀ z ∈ slab S, fderiv ℝ (fun w => (f w : ℂ)) z es =
      lap ex (fun w => (f w : ℂ)) z := by
    intro z hz
    have hd : DifferentiableAt ℝ f z :=
      (hf.contDiffAt ((isOpen_slab S).mem_nhds hz)).differentiableAt (by simp)
    rw [fderiv_ofReal hd, lap_ofReal_comp hf hz, heq z hz]
  have hbc : ∀ s ∈ Ioo 0 S, eLpNorm (fun x : Plane => (f (s, x) : ℂ)) 2 volume ≤ M := by
    intro s hs
    refine le_of_eq_of_le ?_ (hb s hs)
    have hc : Continuous fun x : Plane => f (s, x) := (contDiff_slice hf hs).continuous
    exact eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp hc).aestronglyMeasurable
      hc.aestronglyMeasurable (Eventually.of_forall fun x => by simp)
  funext x
  have h := heat_eq_of_solution (u := fun w => (f w : ℂ)) hfc heqc hM hbc (r := r) (s := τ + r) hr
    (by linarith [hτ.1]) (by linarith [hτ.2]) x
  rwa [add_sub_cancel_right] at h

/-- The derivatives of a bounded solution of the heat equation in `L²_{ds/s} L^∞_x (s₀, S)`, in
terms of its `L²` norm at the time `s₀ / 2`. -/
theorem exists_scaleNorm_top_le_of_heat (n : ℕ) : ∃ C : ℝ≥0, ∀ (S s₀ : ℝ) (f : HPlane → ℝ),
    0 < s₀ → s₀ < S → ContDiffOn ℝ ∞ f (slab S) →
    (∀ z ∈ slab S, fderiv ℝ f z es = lap ex f z) →
    (∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ s ∈ Ioo 0 S, eLpNorm (fun x : Plane => f (s, x)) 2 volume ≤ M) →
    scaleNorm (Ioo s₀ S) 2 (parNorm 0 (1 / 2) n ⊤ (fun w => (f w : ℂ))) ≤
      C * eLpNorm (fun x : Plane => f (s₀ / 2, x)) 2 volume := by
  obtain ⟨C, hC⟩ := exists_scaleNorm_heat_top_le n
  refine ⟨C, fun S s₀ f hs₀ hsS hf heq ⟨M, hM, hb⟩ => ?_⟩
  have hr : s₀ / 2 ∈ Ioo 0 S := ⟨by positivity, by linarith⟩
  have hc : Continuous fun x : Plane => f (s₀ / 2, x) := (contDiff_slice hf hr).continuous
  have hn : eLpNorm (fun x : Plane => (f (s₀ / 2, x) : ℂ)) 2 volume =
      eLpNorm (fun x : Plane => f (s₀ / 2, x)) 2 volume :=
    eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp hc).aestronglyMeasurable
      hc.aestronglyMeasurable (Eventually.of_forall fun x => by simp)
  have hm : MemLp (fun x : Plane => (f (s₀ / 2, x) : ℂ)) 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
      (hn.le.trans (hb _ hr) |>.trans_lt hM.lt_top)
  rw [← hn]
  exact hC S s₀ _ _ hs₀ hsS (Complex.ofRealCLM.contDiff.comp_contDiffOn hf) hm fun τ hτ =>
    ofReal_heat_rep hf heq hM hb hr.1 hτ

/-! ### The scalar functions of the heat-time -/

/-- The sum of the `L^∞` norms of the covariant derivatives of `φ` of orders `1, …, N + 2`. -/
private noncomputable def topSum (N : ℕ) (A : HConn) (φ : HPlane → ℂ) (s : ℝ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (N + 2), parNorm A 0 (k + 1) ⊤ φ s

/-- The sum of the `L²` norms of the differences of the covariant derivatives of `φ`, `φ'`. -/
private noncomputable def diffSum (N : ℕ) (A A' : HConn) (φ φ' : HPlane → ℂ) (s : ℝ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (N + 2), parNormDiff A A' 0 (k + 1) 2 φ φ' s

/-- The `L²` norms of the derivatives of the differences of the electric and magnetic
fields. -/
private noncomputable def fieldDiff (N : ℕ) (A A' : HConn) (E E' : Fin 2 → HPlane → ℝ)
    (s : ℝ) : ℝ≥0∞ :=
  ∑ a ∈ Finset.range (N + 2),
    ((∑ j, parNorm 0 (1 / 2) a 2 (fun z => ((E j z - E' j z : ℝ) : ℂ)) s) +
      parNorm 0 0 (a + 1) 2 (fun z => ((magField A z - magField A' z : ℝ) : ℂ)) s)

/-- The `L^∞` norms of the derivatives of the second solution's electric field and `∂ F`. -/
private noncomputable def fieldTop (N : ℕ) (A' : HConn) (E' : Fin 2 → HPlane → ℝ) (s : ℝ) :
    ℝ≥0∞ :=
  ∑ a ∈ Finset.range (N + 2), ∑ j : Fin 2,
    (parNorm 0 (1 / 2) a ⊤ (fun w => (E' j w : ℂ)) s + parNorm 0 (1 / 2) a ⊤ (dMag A' j) s)

/-- The five products which bound the difference of the sources at a heat-time. -/
private noncomputable def fiveProducts (a g q Δ w : ℝ → ℝ≥0∞) (c ρ ρ' : ℝ≥0∞) (s : ℝ) : ℝ≥0∞ :=
  a s * g s + q s * Δ s + c * (g s * Δ s) + ρ * (g s * g s) + ρ' * (g s * w s)

/-! ### Measurability -/

private lemma aemeasurable_topSum {S : ℝ} (N : ℕ) {A : HConn} {φ : HPlane → ℂ}
    (hA : ContDiffOn ℝ ∞ A (slab S)) (hφ : ContDiffOn ℝ ∞ φ (slab S)) :
    AEMeasurable (topSum N A φ) (volume.restrict (Ioo 0 S)) :=
  Finset.aemeasurable_fun_sum _ fun _ _ => aemeasurable_parNorm hA hφ _ _ _

private lemma aemeasurable_diffSum {S : ℝ} (N : ℕ) {A A' : HConn} {φ φ' : HPlane → ℂ}
    (hA : ContDiffOn ℝ ∞ A (slab S)) (hA' : ContDiffOn ℝ ∞ A' (slab S))
    (hφ : ContDiffOn ℝ ∞ φ (slab S)) (hφ' : ContDiffOn ℝ ∞ φ' (slab S)) :
    AEMeasurable (diffSum N A A' φ φ') (volume.restrict (Ioo 0 S)) :=
  Finset.aemeasurable_fun_sum _ fun _ _ => aemeasurable_parNormDiff hA hA' hφ hφ' _ _ _

private lemma aemeasurable_fieldDiff {S : ℝ} (N : ℕ) {A A' : HConn}
    {E E' : Fin 2 → HPlane → ℝ} (hA : ContDiffOn ℝ ∞ A (slab S))
    (hA' : ContDiffOn ℝ ∞ A' (slab S)) (hE : ∀ j, ContDiffOn ℝ ∞ (E j) (slab S))
    (hE' : ∀ j, ContDiffOn ℝ ∞ (E' j) (slab S)) :
    AEMeasurable (fieldDiff N A A' E E') (volume.restrict (Ioo 0 S)) := by
  have hz : ContDiffOn ℝ ∞ (0 : HConn) (slab S) := contDiffOn_const
  refine Finset.aemeasurable_fun_sum _ fun a _ => (Finset.aemeasurable_fun_sum _ fun j _ =>
    aemeasurable_parNorm hz ?_ _ _ _).add (aemeasurable_parNorm hz ?_ _ _ _)
  · exact Complex.ofRealCLM.contDiff.comp_contDiffOn ((hE j).sub (hE' j))
  · exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((contDiffOn_magField (isOpen_slab S) hA).sub (contDiffOn_magField (isOpen_slab S) hA'))

private lemma aemeasurable_fieldTop {S : ℝ} (N : ℕ) {A' : HConn} {E' : Fin 2 → HPlane → ℝ}
    (hA' : ContDiffOn ℝ ∞ A' (slab S)) (hE' : ∀ j, ContDiffOn ℝ ∞ (E' j) (slab S)) :
    AEMeasurable (fieldTop N A' E') (volume.restrict (Ioo 0 S)) := by
  have hz : ContDiffOn ℝ ∞ (0 : HConn) (slab S) := contDiffOn_const
  refine Finset.aemeasurable_fun_sum _ fun a _ => Finset.aemeasurable_fun_sum _ fun j _ =>
    (aemeasurable_parNorm hz ?_ _ _ _).add
      (aemeasurable_parNorm hz (contDiffOn_dMag hA' j) _ _ _)
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn (hE' j)

/-! ### The norms in `L²_{ds/s} (s₀, S)` -/

/-- The differences of the derivatives of `φ` are controlled by the distance of the solutions. -/
private lemma scaleNorm_diffSum_le {S s₀ : ℝ} (N M : ℕ) (X X' : FEConfig) (A A' : HConn)
    (φ φ' : HPlane → ℂ) (hs₀ : 0 < s₀) :
    scaleNorm (Ioo s₀ S) 2 (diffSum N A A' φ φ') ≤
      (N + 2 : ℕ) * distE0 N M S X X' A A' φ φ' := by
  refine (scaleNorm_mono_set (Ioo_subset_Ioo hs₀.le le_rfl) _ _).trans
    ((scaleNorm_sum_le one_le_two _ _).trans ?_)
  refine (Finset.sum_le_sum (g := fun _ => distE0 N M S X X' A A' φ φ') fun k hk => ?_).trans_eq
    (by simp)
  refine (Finset.single_le_sum
    (f := fun m => scaleNorm (Ioo 0 S) 2 (parNormDiff A A' 0 (m + 1) 2 φ φ'))
    (fun _ _ => zero_le) hk).trans ?_
  unfold distE0
  exact le_add_right (le_add_right (le_add_right le_self_add))

/-- The norm of the differences of the fields, from that of the electric fields. -/
private lemma exists_scaleNorm_fieldDiff_le {lam S : ℝ} (hlam : 0 < lam) (N M : ℕ) (cD : ℝ≥0) :
    ∃ Ka : ℝ≥0, ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ)
    (E E' : Fin 2 → HPlane → ℝ) (s₀ : ℝ), IsSmoothExt lam S X A φ → IsSmoothExt lam S X' A' φ' →
    0 < s₀ → s₀ < S / 1000 →
    (∀ a ≤ N + 1, scaleNorm (Ioo 0 S) 2
        (fun s => ∑ j, parNorm 0 (1 / 2) a 2 (fun z => ((E j z - E' j z : ℝ) : ℂ)) s) ≤
      cD * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) *
        (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + distE0 N M S X X' A A' φ φ')) →
    scaleNorm (Ioo s₀ S) 2 (fieldDiff N A A' E E') ≤
      Ka * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) *
        (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + distE0 N M S X X' A A' φ φ') := by
  choose cF hcF using fun a => magField_diff (S := S) hlam a N M
  refine ⟨∑ a ∈ Finset.range (N + 2), (cD + cF a),
    fun X X' A A' φ φ' E E' s₀ h h' hs₀ hsS hdE => ?_⟩
  refine (scaleNorm_mono_set (Ioo_subset_Ioo hs₀.le le_rfl) _ _).trans
    ((scaleNorm_sum_le one_le_two _ _).trans ?_)
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  refine (scaleNorm_add_le one_le_two _ _).trans ?_
  rw [ENNReal.coe_add, add_mul, add_mul]
  refine add_le_add (hdE a (by have := Finset.mem_range.1 ha; omega)) ?_
  exact le_add_self.trans (hcF a X X' A A' φ φ' s₀ h h' hs₀ hsS)

/-- The norm of the `L^∞` norms of the fields of the second solution. -/
private lemma exists_scaleNorm_fieldTop_le {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (N : ℕ)
    (cE : ℝ≥0) : ∃ Kq : ℝ≥0, ∀ (X' : FEConfig) (A' : HConn) (φ' : HPlane → ℂ)
    (E' : Fin 2 → HPlane → ℝ) (Ψ' : HPlane → ℂ) (s₀ : ℝ), IsTensionSlice lam S X' A' φ' E' Ψ' →
    0 < s₀ → s₀ < S / 1000 →
    (∀ j, eLpNorm (fun x : Plane => E' j (s₀ / 2, x)) 2 volume ≤
      cE * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ))) →
    scaleNorm (Ioo s₀ S) 2 (fieldTop N A' E') ≤
      Kq * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) := by
  choose cq hcq using exists_scaleNorm_top_le_of_heat
  choose cm hcm using exists_scaleNorm_dMag_top_le lam S hlam hS
  refine ⟨∑ a ∈ Finset.range (N + 2), ∑ _j : Fin 2, (cq a * cE + cm a),
    fun X' A' φ' E' Ψ' s₀ h' hs₀ hsS hE => ?_⟩
  have hs₀S : s₀ < S := by linarith
  refine (scaleNorm_sum_le one_le_two _ _).trans ?_
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  refine (scaleNorm_sum_le one_le_two _ _).trans ?_
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (scaleNorm_add_le one_le_two _ _).trans ?_
  rw [ENNReal.coe_add, ENNReal.coe_mul, add_mul, mul_assoc]
  refine add_le_add ?_ (hcm a X' A' φ' s₀ j h'.ext hs₀ hsS)
  exact (hcq a S s₀ (E' j) hs₀ hs₀S (h'.smooth_E j) (h'.heat_E j)
    (by
      obtain ⟨Mb, hMb, hb⟩ := h'.bound_E
      exact ⟨Mb, hMb, fun s hs => hb s hs j⟩)).trans (mul_le_mul' le_rfl (hE j))

/-! ### The estimate at a fixed heat-time -/

/-- The jets of `ψ`, `ψ'` satisfy the factor bounds of `eLpNorm_srcSum_sub_le`, when the
derivatives of orders `0, …, N + 2` are bounded by `m` and the positive orders are bounded in
`L²` by `h`. -/
theorem isDiffFactor_jetW {S s : ℝ} {N : ℕ} {B B' : HConn} {ψ ψ' : HPlane → ℂ}
    {m h ρ : ℝ≥0∞} (hs : s ∈ Ioo 0 S) (hB : ContDiffOn ℝ ∞ B (slab S))
    (hB' : ContDiffOn ℝ ∞ B' (slab S)) (hψ : ContDiffOn ℝ ∞ ψ (slab S))
    (hψ' : ContDiffOn ℝ ∞ ψ' (slab S)) (h0 : eLpNorm (jetW s B ψ []) ⊤ volume ≤ m)
    (h0' : eLpNorm (jetW s B' ψ' []) ⊤ volume ≤ m)
    (hk : ∀ k < N + 2, parNorm B 0 (k + 1) ⊤ ψ s ≤ m ∧ parNorm B 0 (k + 1) 2 ψ s ≤ h)
    (hk' : ∀ k < N + 2, parNorm B' 0 (k + 1) ⊤ ψ' s ≤ m ∧ parNorm B' 0 (k + 1) 2 ψ' s ≤ h)
    (hρ : normL2Linf (fun x : Plane => ψ (s, x) - ψ' (s, x)) ≤ ρ) {w : List (Fin 2)}
    (hw : w.length ≤ N + 2) :
    IsDiffFactor m ((∑ k ∈ Finset.range (N + 2), parNorm B 0 (k + 1) ⊤ ψ s) +
        ∑ k ∈ Finset.range (N + 2), parNorm B' 0 (k + 1) ⊤ ψ' s) h
      (∑ k ∈ Finset.range (N + 2), parNormDiff B B' 0 (k + 1) 2 ψ ψ' s) ρ
      (!w.isEmpty) (jetW s B ψ w) (jetW s B' ψ' w) := by
  have hs0 : 0 < s := hs.1
  -- positive orders are of the form `k + 1`
  have hord : w ≠ [] → ∃ k < N + 2, w.length = k + 1 := fun hne => by
    have hpos : 0 < w.length := List.length_pos_iff.2 hne
    exact ⟨w.length - 1, by omega, by omega⟩
  have hbound : ∀ (B₀ : HConn) (ψ₀ : HPlane → ℂ), eLpNorm (jetW s B₀ ψ₀ []) ⊤ volume ≤ m →
      (∀ k < N + 2, parNorm B₀ 0 (k + 1) ⊤ ψ₀ s ≤ m ∧ parNorm B₀ 0 (k + 1) 2 ψ₀ s ≤ h) →
      eLpNorm (jetW s B₀ ψ₀ w) ⊤ volume ≤ m ∧ (w ≠ [] →
        eLpNorm (jetW s B₀ ψ₀ w) ⊤ volume ≤
          (∑ k ∈ Finset.range (N + 2), parNorm B₀ 0 (k + 1) ⊤ ψ₀ s) ∧
        eLpNorm (jetW s B₀ ψ₀ w) 2 volume ≤ h) := by
    intro B₀ ψ₀ e0 ek
    have hpos : w ≠ [] → eLpNorm (jetW s B₀ ψ₀ w) ⊤ volume ≤ m ∧
        eLpNorm (jetW s B₀ ψ₀ w) ⊤ volume ≤
          (∑ k ∈ Finset.range (N + 2), parNorm B₀ 0 (k + 1) ⊤ ψ₀ s) ∧
        eLpNorm (jetW s B₀ ψ₀ w) 2 volume ≤ h := by
      intro hne
      obtain ⟨k, hk, e⟩ := hord hne
      have h1 := eLpNorm_jetW_le hs0 B₀ ψ₀ w ⊤
      have h2 := eLpNorm_jetW_le hs0 B₀ ψ₀ w 2
      rw [e] at h1 h2
      exact ⟨h1.trans (ek k hk).1, h1.trans (Finset.single_le_sum
        (f := fun k => parNorm B₀ 0 (k + 1) ⊤ ψ₀ s) (fun _ _ => zero_le)
        (Finset.mem_range.2 hk)), h2.trans (ek k hk).2⟩
    refine ⟨?_, fun hne => (hpos hne).2⟩
    by_cases hne : w = []
    · rw [hne]
      exact e0
    · exact (hpos hne).1
  have a1 := hbound B ψ h0 hk
  have a2 := hbound B' ψ' h0' hk'
  refine ⟨continuous_jetW hB hψ hs w, continuous_jetW hB' hψ' hs w, a1.1, a2.1,
    fun he => ?_, fun he => ?_⟩
  · have hne : w ≠ [] := by
      rintro rfl
      simp at he
    refine ⟨(a1.2 hne).1.trans le_self_add, (a2.2 hne).1.trans le_add_self, (a1.2 hne).2,
      (a2.2 hne).2, ?_⟩
    obtain ⟨k, hk, e⟩ := hord hne
    refine (eLpNorm_jetW_sub_le hs0 B B' ψ ψ' w 2).trans ?_
    rw [e]
    exact Finset.single_le_sum (f := fun k => parNormDiff B B' 0 (k + 1) 2 ψ ψ' s)
      (fun _ _ => zero_le) (Finset.mem_range.2 hk)
  · have hnil : w = [] := by simpa using he
    subst hnil
    have e : (fun x => jetW s B ψ [] x - jetW s B' ψ' [] x) =
        fun x : Plane => ψ (s, x) - ψ' (s, x) := by
      funext x
      simp [jetW, iterCovD]
    rw [e]
    exact hρ

/-- The difference of `φ` in `L²L^∞` is at most twice `log (S / s₀) ^ (1/2)` times the distance
of the solutions. -/
private lemma normL2Linf_phi_sub_le {lam S s₀ s : ℝ} (hS : 0 < S) (N M : ℕ) {X X' : FEConfig}
    {A A' : HConn} {φ φ' : HPlane → ℂ} (h : IsSmoothExt lam S X A φ)
    (h' : IsSmoothExt lam S X' A' φ') (hs₀ : 0 < s₀) (hlog : 1 ≤ Real.log (S / s₀))
    (hs : s ∈ Ioo s₀ S) :
    normL2Linf (fun x : Plane => φ (s, x) - φ' (s, x)) ≤
      2 * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) * distE0 N M S X X' A A' φ φ' := by
  set d := distE0 N M S X X' A A' φ φ' with hd
  set L := ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) with hL
  have hL1 : 1 ≤ L := ENNReal.one_le_ofReal.2 (Real.one_le_rpow hlog (by norm_num))
  have hs0 : 0 < s := hs₀.trans hs.1
  obtain ⟨T, hST, hf, hf'⟩ := h.common_flow h'
  refine (phi_diff hST hf hf' ⟨hs0, hs.2.le⟩).trans ?_
  have h1 := (le_distE0_parts N M S X X' A A' φ φ').2.1
  have h3 : scaleNorm (Ioo s S) 2 (parNormDiff A A' 0 2 2 φ φ') ≤ d :=
    (scaleNorm_mono_set (Ioo_subset_Ioo hs0.le le_rfl) _ _).trans
      (le_distE0_parts N M S X X' A A' φ φ').2.2.2.2
  have h4 : ENNReal.ofReal (Real.log (S / s) ^ (1 / 2 : ℝ)) ≤ L := by
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (Real.log_nonneg ?_) ?_ (by norm_num))
    · rw [le_div_iff₀ hs0]
      linarith [hs.2]
    · exact Real.log_le_log (div_pos hS hs0) (div_le_div_of_nonneg_left hS.le hs₀ hs.1.le)
  rw [two_mul, add_mul]
  exact add_le_add (h1.trans (le_mul_of_one_le_left' hL1)) (mul_le_mul' h4 h3)

/-- The bound of `‖φ(s)‖_∞` at a heat-time `s ∈ (s₀, S)`. -/
private lemma eLpNorm_jetW_nil_le {S s₀ s : ℝ} (hS : 0 < S) (hs₀ : 0 < s₀)
    (hlog : 1 ≤ Real.log (S / s₀)) (hs : s ∈ Ioo s₀ S) {A : HConn} {φ : HPlane → ℂ}
    {cP c1 : ℝ≥0}
    (h : eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume ≤
      cP * ENNReal.ofReal (1 + Real.log (S / s) ^ (1 / 2 : ℝ))) :
    eLpNorm (jetW s A φ []) ⊤ volume ≤
      (cP * 2 + 2 * c1 : ℝ≥0) * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) := by
  set l : ℝ := Real.log (S / s₀) ^ (1 / 2 : ℝ) with hl
  have hs0 : 0 < s := hs₀.trans hs.1
  have hl1 : 1 ≤ l := Real.one_le_rpow hlog (by norm_num)
  have h0 : parNorm A 0 ([] : List (Fin 2)).length ⊤ φ s =
      eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume := by
    unfold parNorm
    rw [List.length_nil, Fintype.sum_unique]
    simp
  refine (eLpNorm_jetW_le hs0 A φ [] ⊤).trans (h0.le.trans (h.trans ?_))
  have h5 : ENNReal.ofReal (1 + Real.log (S / s) ^ (1 / 2 : ℝ)) ≤ 2 * ENNReal.ofReal l := by
    have h6 : Real.log (S / s) ^ (1 / 2 : ℝ) ≤ l := by
      refine Real.rpow_le_rpow (Real.log_nonneg ?_) ?_ (by norm_num)
      · rw [le_div_iff₀ hs0]
        linarith [hs.2]
      · exact Real.log_le_log (div_pos hS hs0) (div_le_div_of_nonneg_left hS.le hs₀ hs.1.le)
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine (mul_le_mul' le_rfl h5).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul' ?_ le_rfl
  rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_ofNat]
  exact le_self_add

/-- The difference of the sources at a heat-time, from the factor bounds of the jets of `φ`:
each derivative of order `m` is bounded, and there are `2^m` of them. -/
private lemma parNormDiff_schrSource_le (lam : ℝ) {S s : ℝ} {N m : ℕ} (hm : m ≤ N + 1)
    {A A' : HConn} {φ φ' : HPlane → ℂ} {E E' : Fin 2 → HPlane → ℝ}
    (hA : ContDiffOn ℝ ∞ A (slab S)) (hA' : ContDiffOn ℝ ∞ A' (slab S))
    (hφ : ContDiffOn ℝ ∞ φ (slab S)) (hφ' : ContDiffOn ℝ ∞ φ' (slab S))
    (hEs : ∀ j, ContDiffOn ℝ ∞ (E j) (slab S)) (hEs' : ∀ j, ContDiffOn ℝ ∞ (E' j) (slab S))
    (hs : s ∈ Ioo 0 S) {P g h Δ ρ : ℝ≥0∞} (hg : g ≠ ⊤) (hh : h ≠ ⊤)
    (hfac : ∀ w : List (Fin 2), w.length ≤ N + 2 →
      IsDiffFactor P g h Δ ρ (!w.isEmpty) (jetW s A φ w) (jetW s A' φ' w)) :
    parNormDiff A A' 1 m 2 (schrSource lam A φ E) (schrSource lam A' φ' E') s ≤
      2 ^ m * (12 * 2 ^ m * (fieldDiff N A A' E E' s * g + fieldTop N A' E' s * Δ) +
        6 * ‖(lam : ℂ)‖ₑ * 4 ^ m * (3 * (P * g * Δ) + ρ * (g * g + g * h))) := by
  have hs0 : 0 < s := hs.1
  set aS := fieldDiff N A A' E E' s with haS
  set qS := fieldTop N A' E' s with hqS
  set dE : Fin 2 → HPlane → ℂ := fun j z => ((E j z - E' j z : ℝ) : ℂ) with hdE
  set dF : HPlane → ℂ := fun z => ((magField A z - magField A' z : ℝ) : ℂ) with hdF
  have haS1 : ∀ (j : Fin 2) (a : ℕ), a < N + 2 →
      parNorm 0 (1 / 2) a 2 (dE j) s ≤ aS ∧ parNorm 0 0 (a + 1) 2 dF s ≤ aS := by
    intro j a ha
    set f : Fin 2 → ℝ≥0∞ := fun j => parNorm 0 (1 / 2) a 2 (dE j) s with hf
    have h1 : (∑ j, f j) + parNorm 0 0 (a + 1) 2 dF s ≤ aS :=
      Finset.single_le_sum (f := fun a =>
        (∑ j, parNorm 0 (1 / 2) a 2 (dE j) s) + parNorm 0 0 (a + 1) 2 dF s)
        (fun _ _ => zero_le) (Finset.mem_range.2 ha)
    refine ⟨le_trans ?_ (le_self_add.trans h1), le_add_self.trans h1⟩
    exact Finset.single_le_sum (f := f) (fun _ _ => zero_le) (Finset.mem_univ j)
  have hqS1 : ∀ (j : Fin 2) (a : ℕ), a < N + 2 →
      parNorm 0 (1 / 2) a ⊤ (fun w => (E' j w : ℂ)) s ≤ qS ∧
        parNorm 0 (1 / 2) a ⊤ (dMag A' j) s ≤ qS := by
    intro j a ha
    set f : ℕ → Fin 2 → ℝ≥0∞ := fun a j =>
      parNorm 0 (1 / 2) a ⊤ (fun w => (E' j w : ℂ)) s + parNorm 0 (1 / 2) a ⊤ (dMag A' j) s
      with hf
    have h1 : f a j ≤ qS :=
      (Finset.single_le_sum (f := f a) (fun _ _ => zero_le) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun a => ∑ j, f a j) (fun _ _ => zero_le)
          (Finset.mem_range.2 ha))
    exact ⟨le_self_add.trans h1, le_add_self.trans h1⟩
  -- one derivative of order `m`
  have hJ : ∀ J : Fin m → Fin 2, ENNReal.ofReal (s ^ (1 + (m : ℝ) / 2)) *
      eLpNorm (fun x : Plane =>
        iterCovD A ex (List.ofFn J) (schrSource lam A φ E) (s, x) -
          iterCovD A' ex (List.ofFn J) (schrSource lam A' φ' E') (s, x)) 2 volume ≤
      12 * 2 ^ m * (aS * g + qS * Δ) +
        6 * ‖(lam : ℂ)‖ₑ * 4 ^ m * (3 * (P * g * Δ) + ρ * (g * g + g * h)) := by
    intro J
    have hlen : (List.ofFn J).length = m := List.length_ofFn
    have hb := eLpNorm_srcJet_sub_le lam hA hA' hφ hφ' hEs hEs' hs (List.ofFn J)
      (P := P) (g := g) (h := h) (Δ := Δ) (ρ := ρ) (dq := aS) (q := qS) hg hh
      (fun w hw => hfac w (by omega)) (fun j a ha => by
        have ha' : a.length < N + 2 := by omega
        refine ⟨(eLpNorm_jetQ_le hs0 _ a ⊤).trans (hqS1 j _ ha').1,
          (eLpNorm_jetQ_sub_le hs (Complex.ofRealCLM.contDiff.comp_contDiffOn (hEs j))
            (Complex.ofRealCLM.contDiff.comp_contDiffOn (hEs' j)) a 2).trans ?_⟩
        have e : (fun w => (E j w : ℂ) - (E' j w : ℂ)) = dE j := by
          funext w
          simp only [hdE, Complex.ofReal_sub]
        simp only [Function.comp_def, Complex.ofRealCLM_apply, e]
        exact (haS1 j _ ha').1) (fun j a ha => by
        have ha' : a.length < N + 2 := by omega
        exact ⟨(eLpNorm_jetQ_le hs0 (dMag A' j) a ⊤).trans (hqS1 j _ ha').2,
          (eLpNorm_jetQ_dMag_sub_le hs hA hA' j a 2).trans (haS1 j _ ha').2⟩)
    rw [hlen] at hb
    refine le_of_eq_of_le ?_ hb
    rw [← eLpNorm_ofReal_mul_left (Real.rpow_nonneg hs0.le _)]
    congr 1
    funext x
    have e1 := rpow_mul_iterCovD_schrSource lam hA hφ hEs (List.ofFn J) hs x
    have e2 := rpow_mul_iterCovD_schrSource lam hA' hφ' hEs' (List.ofFn J) hs x
    rw [hlen] at e1 e2
    rw [mul_sub, e1, e2]
  unfold parNormDiff
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun J _ => hJ J).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Collecting the constants of the pointwise bound, for `m ≤ N + 1`. -/
private lemma schrSource_const_arith {N m : ℕ} (hm : m ≤ N + 1) {lam : ℝ} {K : ℝ≥0}
    (hK : K = 2 ^ (N + 1) * (12 * 2 ^ (N + 1)) +
      2 ^ (N + 1) * (6 * ‖(lam : ℂ)‖₊ * 4 ^ (N + 1))) {X Z Y : ℝ≥0∞} (hX : X ≤ Y)
    (hZ : Z ≤ Y) :
    2 ^ m * (12 * 2 ^ m * X + 6 * ‖(lam : ℂ)‖ₑ * 4 ^ m * Z) ≤ K * Y := by
  have h2m : (2 : ℝ≥0∞) ^ m ≤ 2 ^ (N + 1) := pow_le_pow_right₀ one_le_two hm
  have h4m : (4 : ℝ≥0∞) ^ m ≤ 4 ^ (N + 1) := pow_le_pow_right₀ (by norm_num) hm
  have hKe : (K : ℝ≥0∞) = 2 ^ (N + 1) * (12 * 2 ^ (N + 1)) +
      2 ^ (N + 1) * (6 * ‖(lam : ℂ)‖ₑ * 4 ^ (N + 1)) := by
    rw [hK, eNorm_eq_nnNorm]
    push_cast
    ring
  refine (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hX)
    (mul_le_mul' le_rfl hZ))).trans ?_
  rw [hKe, add_mul, mul_add, mul_assoc _ (12 * 2 ^ (N + 1)),
    mul_assoc _ (6 * ‖(lam : ℂ)‖ₑ * 4 ^ (N + 1))]
  exact add_le_add (mul_le_mul' h2m (mul_le_mul' (mul_le_mul' le_rfl h2m) le_rfl))
    (mul_le_mul' h2m (mul_le_mul' (mul_le_mul' le_rfl h4m) le_rfl))

/-- The difference of the sources at a heat-time `s ∈ (s₀, S)` is at most a constant times the
five products of the norms whose `L²_{ds/s}` norms are known. -/
private lemma exists_parNormDiff_schrSource_le {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S)
    (N M : ℕ) : ∃ c1 P K : ℝ≥0, ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ)
    (E E' : Fin 2 → HPlane → ℝ) (Ψ Ψ' : HPlane → ℂ) (s₀ : ℝ) (m : ℕ),
    IsTensionSlice lam S X A φ E Ψ → IsTensionSlice lam S X' A' φ' E' Ψ' → 0 < s₀ →
    s₀ < S / 1000 → m ≤ N + 1 →
    scaleNorm (Ioo s₀ S) 2 (fun s => topSum N A φ s + topSum N A' φ' s) ≤ 2 * c1 ∧
    ∀ s ∈ Ioo s₀ S,
      parNormDiff A A' 1 m 2 (schrSource lam A φ E) (schrSource lam A' φ' E') s ≤
        K * fiveProducts (fieldDiff N A A' E E') (fun s => topSum N A φ s + topSum N A' φ' s)
          (fieldTop N A' E') (diffSum N A A' φ φ') (fun s => ENNReal.ofReal (√s))
          (3 * (P * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ))))
          (2 * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) * distE0 N M S X X' A A' φ φ')
          (2 * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) * distE0 N M S X X' A A' φ φ' *
            c1) s := by
  obtain ⟨c1, hc1⟩ := exists_scalar_jet_bounds lam S hlam hS (N + 2)
  obtain ⟨cP, hcP⟩ := exists_scalar_top_bound lam S hlam hS
  set P : ℝ≥0 := cP * 2 + 2 * c1 with hP
  set K : ℝ≥0 := 2 ^ (N + 1) * (12 * 2 ^ (N + 1)) +
    2 ^ (N + 1) * (6 * ‖(lam : ℂ)‖₊ * 4 ^ (N + 1)) with hK
  refine ⟨c1, P, K, fun X X' A A' φ φ' E E' Ψ Ψ' s₀ m h h' hs₀ hsS hm => ?_⟩
  have hsub : Ioo s₀ S ⊆ Ioo 0 S := Ioo_subset_Ioo hs₀.le le_rfl
  refine ⟨?_, fun s hs => ?_⟩
  · refine (scaleNorm_mono_set hsub _ _).trans ((scaleNorm_add_le one_le_two _ _).trans ?_)
    rw [two_mul]
    exact add_le_add (hc1 X A φ h.ext).1 (hc1 X' A' φ' h'.ext).1
  set L := ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) with hL
  set ρ : ℝ≥0∞ := 2 * L * distE0 N M S X X' A A' φ φ' with hρ
  have hlog := one_le_log_div hs₀ hsS
  have hL1 : 1 ≤ L := ENNReal.one_le_ofReal.2 (Real.one_le_rpow hlog (by norm_num))
  have hs0 : 0 < s := hs₀.trans hs.1
  have hsS' : s ∈ Ioo 0 S := hsub hs
  set w : ℝ≥0∞ := ENNReal.ofReal (√s) with hw
  have hsq : w = ENNReal.ofReal (s ^ (1 / 2 : ℝ)) := by rw [hw, Real.sqrt_eq_rpow]
  obtain ⟨T, hST, hf, hf'⟩ := h.ext.common_flow h'.ext
  have hA := (hf.mono hST.le).ym.smooth
  have hA' := (hf'.mono hST.le).ym.smooth
  have hφ := (hf.mono hST.le).smooth
  have hφ' := (hf'.mono hST.le).smooth
  -- Step 1: the bounds of the jets of `φ`
  have hbounds : ∀ (B : HConn) (ψ : HPlane → ℂ) (Y : FEConfig), IsSmoothExt lam S Y B ψ →
      (∀ k < N + 2, parNorm B 0 (k + 1) ⊤ ψ s ≤ P * L ∧
        parNorm B 0 (k + 1) 2 ψ s ≤ w * c1) ∧
      eLpNorm (jetW s B ψ []) ⊤ volume ≤ P * L ∧ topSum N B ψ s ≠ ⊤ := by
    intro B ψ Y hY
    have htop : topSum N B ψ s ≤ c1 := (hc1 Y B ψ hY).2.1 s hsS'
    refine ⟨fun k hk => ⟨?_, ?_⟩,
      eLpNorm_jetW_nil_le hS hs₀ hlog hs (hcP Y B ψ hY s hsS'),
      ne_top_of_le_ne_top ENNReal.coe_ne_top htop⟩
    · refine ((Finset.single_le_sum (f := fun k => parNorm B 0 (k + 1) ⊤ ψ s)
        (fun _ _ => zero_le) (Finset.mem_range.2 hk)).trans htop).trans
        (le_trans ?_ (le_mul_of_one_le_right' hL1))
      rw [ENNReal.coe_le_coe, hP, two_mul]
      exact le_add_left le_self_add
    · rw [hsq]
      exact (hc1 Y B ψ hY).2.2 _ hk s hsS'
  have hb := hbounds A φ X h.ext
  have hb' := hbounds A' φ' X' h'.ext
  -- Step 2: the factors, and the derivatives of the source
  have hmain := parNormDiff_schrSource_le lam (N := N) hm hA hA' hφ hφ' h.smooth_E h'.smooth_E
    hsS' (P := P * L) (g := topSum N A φ s + topSum N A' φ' s) (h := w * c1)
    (Δ := diffSum N A A' φ φ' s) (ρ := ρ) (ENNReal.add_ne_top.2 ⟨hb.2.2, hb'.2.2⟩)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top) (fun v hv =>
      isDiffFactor_jetW hsS' hA hA' hφ hφ' hb.2.1 hb'.2.1 hb.1 hb'.1
        (normL2Linf_phi_sub_le hS N M h.ext h'.ext hs₀ hlog hs) hv)
  -- Step 3: the constants
  refine hmain.trans (schrSource_const_arith hm hK ?_ ?_)
  · exact le_add_right (le_add_right le_self_add)
  · have e : ∀ g Δ : ℝ≥0∞, 3 * (P * L * g * Δ) + ρ * (g * g + g * (w * c1)) =
        3 * (P * L) * (g * Δ) + ρ * (g * g) + ρ * c1 * (g * w) := fun g Δ => by ring
    rw [e]
    exact add_le_add (add_le_add le_add_self le_rfl) le_rfl

/-! ### Integration -/

/-- The integral of `ds/s` over `[s₀, S)` of a function bounded by a constant times the five
products. -/
private lemma lintegral_le_of_le_fiveProducts {S s₀ : ℝ} (hs₀ : 0 ≤ s₀) {F : ℝ → ℝ≥0∞}
    {a g q Δ w : ℝ → ℝ≥0∞} (ha : AEMeasurable a (volume.restrict (Ioo 0 S)))
    (hg : AEMeasurable g (volume.restrict (Ioo 0 S)))
    (hq : AEMeasurable q (volume.restrict (Ioo 0 S)))
    (hΔ : AEMeasurable Δ (volume.restrict (Ioo 0 S)))
    (hw : AEMeasurable w (volume.restrict (Ioo 0 S))) {c ρ ρ' : ℝ≥0∞} (hc : c ≠ ⊤)
    (hρ : ρ ≠ ⊤) (hρ' : ρ' ≠ ⊤) (K : ℝ≥0)
    (hF : ∀ s ∈ Ioo s₀ S, F s ≤ K * fiveProducts a g q Δ w c ρ ρ' s) :
    ∫⁻ s in Ico s₀ S, F s * ENNReal.ofReal s⁻¹ ≤
      K * (scaleNorm (Ioo s₀ S) 2 a * scaleNorm (Ioo s₀ S) 2 g +
        scaleNorm (Ioo s₀ S) 2 q * scaleNorm (Ioo s₀ S) 2 Δ +
        c * (scaleNorm (Ioo s₀ S) 2 g * scaleNorm (Ioo s₀ S) 2 Δ) +
        ρ * (scaleNorm (Ioo s₀ S) 2 g * scaleNorm (Ioo s₀ S) 2 g) +
        ρ' * (scaleNorm (Ioo s₀ S) 2 g * scaleNorm (Ioo s₀ S) 2 w)) := by
  have hsm : ∀ {f : ℝ → ℝ≥0∞}, AEMeasurable f (volume.restrict (Ioo 0 S)) →
      AEMeasurable f (volume.restrict (Ioo s₀ S)) := fun hf =>
    hf.mono_set (Ioo_subset_Ioo hs₀ le_rfl)
  rw [setLIntegral_congr (Ioo_ae_eq_Ico (a := s₀) (b := S) (μ := volume)).symm]
  refine (setLIntegral_mono' measurableSet_Ioo (g := fun s => (K : ℝ≥0∞) *
    (fiveProducts a g q Δ w c ρ ρ' s * ENNReal.ofReal s⁻¹)) fun s hs => ?_).trans ?_
  · rw [← mul_assoc]
    exact mul_le_mul' (hF s hs) le_rfl
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact mul_le_mul' le_rfl
    (lintegral_five_le (hsm ha) (hsm hg) (hsm hq) (hsm hΔ) (hsm hw) hc hρ hρ')

/-- **The difference of the sources at heat-times above `s₀`**, given that the electric fields at
time `s₀ / 2` are bounded by `c_E log^{1/2}(S/s₀)` and that the difference of the electric fields
is bounded by `c_D log^{1/2}(S/s₀) (s₀^{1/2} + dist)`. -/
theorem exists_lintegral_schrSource_diff_high {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S)
    (N M : ℕ) (cE cD : ℝ≥0) : ∃ C : ℝ≥0, ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ)
    (E E' : Fin 2 → HPlane → ℝ) (Ψ Ψ' : HPlane → ℂ) (s₀ : ℝ) (m : ℕ),
    IsTensionSlice lam S X A φ E Ψ → IsTensionSlice lam S X' A' φ' E' Ψ' → 0 < s₀ →
    s₀ < S / 1000 → m ≤ N + 1 →
    (∀ j, eLpNorm (fun x : Plane => E' j (s₀ / 2, x)) 2 volume ≤
      cE * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ))) →
    (∀ a ≤ N + 1, scaleNorm (Ioo 0 S) 2
        (fun s => ∑ j, parNorm 0 (1 / 2) a 2 (fun z => ((E j z - E' j z : ℝ) : ℂ)) s) ≤
      cD * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) *
        (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + distE0 N M S X X' A A' φ φ')) →
    ∫⁻ s in Ico s₀ S, parNormDiff A A' 1 m 2 (schrSource lam A φ E)
        (schrSource lam A' φ' E') s * ENNReal.ofReal s⁻¹ ≤
      C * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) *
        (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + distE0 N M S X X' A A' φ φ') := by
  obtain ⟨c1, P, K, hslice⟩ := exists_parNormDiff_schrSource_le hlam hS N M
  obtain ⟨Ka, hKa⟩ := exists_scaleNorm_fieldDiff_le (S := S) hlam N M cD
  obtain ⟨Kq, hKq⟩ := exists_scaleNorm_fieldTop_le hlam hS N cE
  set Kt : ℝ≥0 := Ka * (2 * c1) + Kq * (N + 2 : ℕ) + 3 * P * (2 * c1 * (N + 2 : ℕ)) +
    2 * (2 * c1 * (2 * c1)) + 2 * c1 * (2 * c1) with hKt
  refine ⟨K * Kt + 1, fun X X' A A' φ φ' E E' Ψ Ψ' s₀ m h h' hs₀ hsS hm hE hdE => ?_⟩
  set d := distE0 N M S X X' A A' φ φ' with hd
  set L := ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) with hL
  set d' := ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + d with hd'
  -- Step 1: the case of an infinite distance
  have hlog := one_le_log_div hs₀ hsS
  have hL1 : 1 ≤ L := ENNReal.one_le_ofReal.2 (Real.one_le_rpow hlog (by norm_num))
  by_cases hdt : d = ⊤
  · rw [hd', hdt, add_top, ENNReal.mul_top]
    · exact le_top
    exact mul_ne_zero (by simp) (zero_lt_one.trans_le hL1).ne'
  -- Step 2: the estimate at each heat-time, and the norms in the heat-time
  obtain ⟨nG, hpt⟩ := hslice X X' A A' φ φ' E E' Ψ Ψ' s₀ m h h' hs₀ hsS hm
  have nD := scaleNorm_diffSum_le (S := S) N M X X' A A' φ φ' hs₀
  have nA := hKa X X' A A' φ φ' E E' s₀ h.ext h'.ext hs₀ hsS hdE
  have nQ := hKq X' A' φ' E' Ψ' s₀ h' hs₀ hsS hE
  have nW : scaleNorm (Ioo s₀ S) 2 (fun s => ENNReal.ofReal (√s)) ≤ 1 := by
    refine (scaleNorm_mono_set (Ioo_subset_Ioo hs₀.le le_rfl) _ _).trans ?_
    rw [scaleNorm_two_sqrt hS.le, ENNReal.ofReal_le_one, Real.sqrt_le_one]
    exact (h.ext.basic hlam).2.1.le
  -- Step 3: integration
  obtain ⟨T, hST, hf, hf'⟩ := h.ext.common_flow h'.ext
  have hA := (hf.mono hST.le).ym.smooth
  have hA' := (hf'.mono hST.le).ym.smooth
  have hφ := (hf.mono hST.le).smooth
  have hφ' := (hf'.mono hST.le).smooth
  have hLt : L ≠ ⊤ := ENNReal.ofReal_ne_top
  have hρt : 2 * L * d ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hLt) hdt
  refine (lintegral_le_of_le_fiveProducts hs₀.le
    (aemeasurable_fieldDiff N hA hA' h.smooth_E h'.smooth_E)
    ((aemeasurable_topSum N hA hφ).add (aemeasurable_topSum N hA' hφ'))
    (aemeasurable_fieldTop N hA' h'.smooth_E) (aemeasurable_diffSum N hA hA' hφ hφ')
    (w := fun s => ENNReal.ofReal (√s)) (by fun_prop)
    (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top ENNReal.coe_ne_top hLt)) hρt
    (ENNReal.mul_ne_top hρt ENNReal.coe_ne_top) K hpt).trans ?_
  -- Step 4: insert the norms and collect the constants
  have hdd : d ≤ d' := le_add_self
  have nD' := nD.trans (mul_le_mul' le_rfl hdd)
  have hρ' : 2 * L * d ≤ 2 * L * d' := mul_le_mul' le_rfl hdd
  refine (mul_le_mul' le_rfl (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul' nA nG)
    (mul_le_mul' nQ nD')) (mul_le_mul' le_rfl (mul_le_mul' nG nD')))
    (mul_le_mul' hρ' (mul_le_mul' nG nG)))
    (mul_le_mul' (mul_le_mul' hρ' le_rfl) (mul_le_mul' nG nW)))).trans ?_
  have hfin : (Ka * L * d') * (2 * c1) + (Kq * L) * ((N + 2 : ℕ) * d') +
        3 * (P * L) * (2 * c1 * ((N + 2 : ℕ) * d')) +
        (2 * L * d') * (2 * c1 * (2 * c1)) + (2 * L * d') * c1 * (2 * c1 * 1) =
      (Kt : ℝ≥0∞) * (L * d') := by
    rw [hKt]
    push_cast
    ring
  rw [hfin, ← mul_assoc, ← ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul' (ENNReal.coe_le_coe.2 le_self_add) le_rfl

end Magnetic
