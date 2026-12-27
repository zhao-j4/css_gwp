module

public import css_gwp.Difference.Source.Gauge
public import css_gwp.Tension.Electric.Basic
import css_gwp.Tension.Main.Differences
import css_gwp.Tension.Main.Transfer
import css_gwp.Tension.Main.FieldBounds
import css_gwp.Tension.HeatTools.Uniqueness
import css_gwp.Tension.SchrodingerDiff.Fields
import css_gwp.Caloric.MagneticDiff
import css_gwp.Caloric.TraceMap.Basic
import css_gwp.Caloric.LowHigh
import css_gwp.Caloric.GradientSmoothing.Tools

/-!
# Section 10: the norms in `ds/s` used for the difference of the sources
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- A finite constant can be taken out of a norm in `ds/s`, without measurability. -/
theorem scaleNorm_two_const_mul_le {I : Set ℝ} {c : ℝ≥0∞} (hc : c ≠ ⊤) (g : ℝ → ℝ≥0∞) :
    scaleNorm I 2 (fun s => c * g s) ≤ c * scaleNorm I 2 g := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp [scaleNorm]
  by_cases hg : AEStronglyMeasurable g (heatMeasure I)
  · obtain ⟨c', rfl⟩ : ∃ c' : ℝ≥0, (c' : ℝ≥0∞) = c := ⟨c.toNNReal, ENNReal.coe_toNNReal hc⟩
    exact eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (f := fun s => (c' : ℝ≥0∞) * g s)
      (g := g) (c := c') (hg.aemeasurable.const_mul _).aestronglyMeasurable
      (Eventually.of_forall fun s => le_rfl) 2
  · have : scaleNorm I 2 g = ⊤ := by
      rw [scaleNorm, eLpNorm_of_not_aestronglyMeasurable hg]
    rw [this, ENNReal.mul_top hc0]
    exact le_top

/-- The low heat-times: `‖s^{1/2} (1 + log(S/s))‖_{L²_{ds/s}(0, s₀)} ≤ 24 s₀^{1/2} log(S/s₀)`. -/
theorem scaleNorm_two_sqrt_log_le {S s₀ : ℝ} (hs₀ : 0 < s₀) (hS : s₀ < S)
    (hL : 1 ≤ Real.log (S / s₀)) :
    scaleNorm (Ioo 0 s₀) 2 (fun s => ENNReal.ofReal (√s * (1 + Real.log (S / s)))) ≤
      24 * ENNReal.ofReal (Real.log (S / s₀)) * ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) := by
  set L := Real.log (S / s₀) with hLd
  have hS0 : 0 < S := hs₀.trans hS
  set c : ℝ := 6 * L * s₀ ^ (1 / 4 : ℝ) with hc
  have hc0 : 0 ≤ c := mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hL))
    (Real.rpow_nonneg hs₀.le _)
  have hpt : ∀ s ∈ Ioo 0 s₀, ENNReal.ofReal (√s * (1 + Real.log (S / s))) ≤
      ENNReal.ofReal c * ENNReal.ofReal (s ^ (1 / 4 : ℝ)) := by
    intro s hs
    have hs0 : 0 < s := hs.1
    rw [← ENNReal.ofReal_mul hc0]
    refine ENNReal.ofReal_le_ofReal ?_
    have hq : 1 ≤ s₀ / s := (one_le_div hs0).2 hs.2.le
    have hsplit : Real.log (S / s) = L + Real.log (s₀ / s) := by
      rw [hLd, ← Real.log_mul (div_pos hS0 hs₀).ne' (div_pos hs₀ hs0).ne']
      congr 1
      field_simp
    have h1 : Real.log (s₀ / s) ≤ 4 * (s₀ / s) ^ (1 / 4 : ℝ) := by
      have h := Real.log_le_rpow_div (div_pos hs₀ hs0).le (ε := 1 / 4) (by norm_num)
      linarith
    have h2 : 1 ≤ (s₀ / s) ^ (1 / 4 : ℝ) := Real.one_le_rpow hq (by norm_num)
    have h3 : 1 + Real.log (S / s) ≤ 6 * L * (s₀ / s) ^ (1 / 4 : ℝ) := by
      rw [hsplit]
      have h4 := mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hL)
      have h5 := mul_le_mul_of_nonneg_right hL (zero_le_one.trans h2)
      linarith
    have h6 : √s * (s₀ / s) ^ (1 / 4 : ℝ) = s₀ ^ (1 / 4 : ℝ) * s ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.div_rpow hs₀.le hs0.le,
        show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num, Real.rpow_add hs0]
      field_simp
    calc √s * (1 + Real.log (S / s)) ≤ √s * (6 * L * (s₀ / s) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
      _ = 6 * L * (√s * (s₀ / s) ^ (1 / 4 : ℝ)) := by ring
      _ = c * s ^ (1 / 4 : ℝ) := by rw [h6, hc]; ring
  have hm : AEMeasurable (fun s => ENNReal.ofReal (√s * (1 + Real.log (S / s))))
      (volume.restrict (Ioo 0 s₀)) := by
    have : Measurable fun s => ENNReal.ofReal (√s * (1 + Real.log (S / s))) := by fun_prop
    exact this.aemeasurable
  refine (scaleNorm_mono measurableSet_Ioo hm hpt).trans ?_
  refine (scaleNorm_two_const_mul_le ENNReal.ofReal_ne_top _).trans ?_
  refine (mul_le_mul' le_rfl (scaleNorm_rpow_le (γ := 1 / 4) (by norm_num) hs₀
    one_le_two)).trans (le_of_eq ?_)
  have e1 : max (1 : ℝ) (1 / 4)⁻¹ = 4 := by
    rw [max_eq_right] <;> norm_num
  have e2 : ENNReal.ofReal c * ENNReal.ofReal (s₀ ^ (1 / 4 : ℝ)) =
      6 * ENNReal.ofReal L * ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) := by
    rw [hc, ENNReal.ofReal_mul (mul_nonneg (by norm_num) (zero_le_one.trans hL)),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hs₀.le _), ← Real.rpow_add hs₀]
    norm_num
  rw [e1, ENNReal.ofReal_ofNat, mul_left_comm, e2]
  ring

/-- `ℓ(s) ≤ 2 log^{1/2}(S/s₀)` for `s ≥ s₀`. -/
theorem logWeight_le_two_mul {S s₀ s : ℝ} (hS : 0 < S) (hs₀ : 0 < s₀)
    (hL : 1 ≤ Real.log (S / s₀)) (h : s₀ ≤ s) (hsS : s ≤ S) :
    logWeight S s ≤ 2 * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) := by
  have hs : 0 < s := hs₀.trans_le h
  have h1 : Real.log (S / s) ^ (1 / 2 : ℝ) ≤ Real.log (S / s₀) ^ (1 / 2 : ℝ) := by
    refine Real.rpow_le_rpow (Real.log_nonneg ?_) ?_ (by norm_num)
    · rw [le_div_iff₀ hs, one_mul]
      exact hsS
    · exact Real.log_le_log (div_pos hS hs) (div_le_div_of_nonneg_left hS.le hs₀ h)
  have h2 : 1 ≤ Real.log (S / s₀) ^ (1 / 2 : ℝ) := Real.one_le_rpow hL (by norm_num)
  rw [logWeight, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private theorem scaleNorm_two_add_le {S s₀ : ℝ} {a b : ℝ → ℝ≥0∞} :
    scaleNorm (Ioo s₀ S) 2 (fun s => a s + b s) ≤
      scaleNorm (Ioo s₀ S) 2 a + scaleNorm (Ioo s₀ S) 2 b :=
  scaleNorm_add_le one_le_two _ _

/-- The norm of a combination of five functions of the heat-time with constant coefficients. -/
theorem scaleNorm_two_five_le {S s₀ : ℝ} {A1 A2 A3 A4 A5 B1 B2 B3 B4 : ℝ≥0∞} (h1 : A1 ≠ ⊤)
    (h2 : A2 ≠ ⊤) (h3 : A3 ≠ ⊤) (h4 : A4 ≠ ⊤) (h5 : A5 ≠ ⊤) {a d q g w : ℝ → ℝ≥0∞}
    (ha : scaleNorm (Ioo s₀ S) 2 a ≤ B1) (hd : scaleNorm (Ioo s₀ S) 2 d ≤ B2)
    (hq : scaleNorm (Ioo s₀ S) 2 q ≤ B3) (hg : scaleNorm (Ioo s₀ S) 2 g ≤ B4)
    (hw : scaleNorm (Ioo s₀ S) 2 w ≤ 1) :
    scaleNorm (Ioo s₀ S) 2
        (fun s => A1 * a s + A2 * d s + A3 * q s + A4 * g s + A5 * w s) ≤
      A1 * B1 + A2 * B2 + A3 * B3 + A4 * B4 + A5 := by
  refine scaleNorm_two_add_le.trans (add_le_add ?_ ?_)
  swap
  · refine (scaleNorm_two_const_mul_le h5 _).trans ?_
    exact (mul_le_mul' le_rfl hw).trans_eq (mul_one _)
  refine scaleNorm_two_add_le.trans (add_le_add ?_ ((scaleNorm_two_const_mul_le h4 _).trans
    (mul_le_mul' le_rfl hg)))
  refine scaleNorm_two_add_le.trans (add_le_add ?_ ((scaleNorm_two_const_mul_le h3 _).trans
    (mul_le_mul' le_rfl hq)))
  exact scaleNorm_two_add_le.trans (add_le_add
    ((scaleNorm_two_const_mul_le h1 _).trans (mul_le_mul' le_rfl ha))
    ((scaleNorm_two_const_mul_le h2 _).trans (mul_le_mul' le_rfl hd)))

/-! ### The parts of the weak distance -/

section Dist

variable {N M : ℕ} {S : ℝ} {X X' : FEConfig} {a a' : ℝ → Plane → Plane →L[ℝ] ℝ}
  {u u' : ℝ → Plane → ℂ}

/-- The `L²_{ds/s}` parts of the weak distance. -/
theorem scaleNorm_pathNormDiff_le_distPathE0 {m : ℕ} (hm : m < N + 2) :
    scaleNorm (Ioo 0 S) 2 (pathNormDiff a a' 0 (m + 1) 2 u u') ≤
      distPathE0 N M S X X' a a' u u' := by
  unfold distPathE0
  refine le_add_right (le_add_right (le_add_right (le_add_right ?_)))
  exact Finset.single_le_sum
    (f := fun m => scaleNorm (Ioo 0 S) 2 (pathNormDiff a a' 0 (m + 1) 2 u u'))
    (fun _ _ => zero_le) (Finset.mem_range.2 hm)

/-- The parts of the weak distance at `s = S`. -/
theorem planeNormDiff_le_distPathE0 {m : ℕ} (hm : m < M + 1) :
    planeNormDiff (a S) (a' S) (m + 1) 2 (u S) (u' S) ≤ distPathE0 N M S X X' a a' u u' := by
  unfold distPathE0
  refine le_add_right (le_add_right (le_add_left ?_))
  exact Finset.single_le_sum
    (f := fun m => planeNormDiff (a S) (a' S) (m + 1) 2 (u S) (u' S))
    (fun _ _ => zero_le) (Finset.mem_range.2 hm)

/-- The difference of `φ(S)` in `L^∞_x` is part of the weak distance. -/
theorem eLpNorm_top_sub_le_distPathE0 :
    eLpNorm (fun x => u S x - u' S x) ⊤ volume ≤ distPathE0 N M S X X' a a' u u' := by
  unfold distPathE0
  exact le_add_self

end Dist

/-! ### The differences of the fields -/

private theorem gauge_distE0 {lam T S t : ℝ} {A A' : DConn} {φ φ' : DSpace → ℂ} {Y Y' : FEConfig}
    {B B' : HConn} {ψ ψ' Ψ Ψ' : HPlane → ℂ} {E E' : Fin 2 → HPlane → ℝ} (_ : 0 < T) (hS : 0 < S)
    (g : IsSourceGauge lam S t A φ Y B ψ E Ψ) (g' : IsSourceGauge lam S t A' φ' Y' B' ψ' E' Ψ')
    (N M : ℕ) : distE0 N M S Y Y' B B' ψ ψ' =
      distPathE0 N M S Y Y' (A.slice t) (A'.slice t) (dslice φ t) (dslice φ' t) :=
  g.slice.distE0_eq g'.slice hS N M Y Y'

/-- The derivatives of `δF₁₂` at any heat-time, in `L²_x`. -/
theorem exists_mag_diff_le {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (N M m : ℕ) : ∃ C : ℝ≥0,
    ∀ (T : ℝ) (A A' : DConn) (φ φ' : DSpace → ℂ) (X X' : ℝ → ℝ → FEConfig) (t s₀ s : ℝ),
    IsSmoothDP lam T S A φ X → IsSmoothDP lam T S A' φ' X' →
    IsCaloricTemporal T S A → IsCaloricTemporal T S A' →
    t ∈ Ioo 0 T → 0 < s₀ → s₀ < S / 1000 → s ∈ Ioc 0 S →
    ENNReal.ofReal (s ^ ((m : ℝ) / 2)) * gradNorm m 2 (fun x => A.mag t s x - A'.mag t s x) ≤
      C * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) * (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) +
        distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t) (dslice φ' t)) := by
  obtain ⟨C, hC⟩ := magField_diff (S := S) hlam m N M
  refine ⟨C, fun T A A' φ φ' X X' t s₀ s h h' hA hA' ht hs₀ hs₀S hs => ?_⟩
  have hT : 0 < T := ht.1.trans ht.2
  obtain ⟨B, ψ, E, Ψ, g⟩ := h.exists_sourceGauge hlam hS ht hA.caloric
  obtain ⟨B', ψ', E', Ψ', g'⟩ := h'.exists_sourceGauge hlam hS ht hA'.caloric
  have key := hC (X t 0) (X' t 0) B B' ψ ψ' s₀ g.tension.ext g'.tension.ext hs₀ hs₀S
  rw [gauge_distE0 hT hS g g'] at key
  obtain ⟨T1, hT1, hf, hf'⟩ := g.tension.ext.common_flow g'.tension.ext
  have hmag : ContDiffOn ℝ ∞ (fun z => magField B z - magField B' z) (slab T1) :=
    (contDiffOn_magField (isOpen_slab T1) hf.ym.smooth).sub
      (contDiffOn_magField (isOpen_slab T1) hf'.ym.smooth)
  have hsT : s ∈ Ioo 0 T1 := ⟨hs.1, hs.2.trans_lt hT1⟩
  have e1 : (fun x : Plane => magField B (s, x) - magField B' (s, x)) =
      fun x => A.mag t s x - A'.mag t s x := by
    funext x
    rw [congrFun (g.magField_eq hs) x, congrFun (g'.magField_eq hs) x]
  have e2 := parNorm_zero_ofReal hmag hsT 0 m 2
  rw [e1, zero_add] at e2
  rw [← e2]
  exact (le_supNorm (g := parNorm 0 0 m 2 (fun z => ((magField B z - magField B' z : ℝ) : ℂ)))
    hs).trans (le_self_add.trans key)

/-- The derivatives of `δF₁₂` of order `a + 1` in `L²_{ds/s} L²_x`. -/
theorem exists_mag_diff_scaleNorm_le {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (N M a : ℕ) :
    ∃ C : ℝ≥0, ∀ (T : ℝ) (A A' : DConn) (φ φ' : DSpace → ℂ) (X X' : ℝ → ℝ → FEConfig)
    (t s₀ : ℝ), IsSmoothDP lam T S A φ X → IsSmoothDP lam T S A' φ' X' →
    IsCaloricTemporal T S A → IsCaloricTemporal T S A' → t ∈ Ioo 0 T → 0 < s₀ → s₀ < S / 1000 →
    scaleNorm (Ioo 0 S) 2 (fun s => ENNReal.ofReal (s ^ (((a : ℝ) + 1) / 2)) *
        gradNorm (a + 1) 2 (fun x => A.mag t s x - A'.mag t s x)) ≤
      C * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) * (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) +
        distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t) (dslice φ' t)) := by
  obtain ⟨C, hC⟩ := magField_diff (S := S) hlam a N M
  refine ⟨C, fun T A A' φ φ' X X' t s₀ h h' hA hA' ht hs₀ hs₀S => ?_⟩
  have hT : 0 < T := ht.1.trans ht.2
  obtain ⟨B, ψ, E, Ψ, g⟩ := h.exists_sourceGauge hlam hS ht hA.caloric
  obtain ⟨B', ψ', E', Ψ', g'⟩ := h'.exists_sourceGauge hlam hS ht hA'.caloric
  have key := hC (X t 0) (X' t 0) B B' ψ ψ' s₀ g.tension.ext g'.tension.ext hs₀ hs₀S
  rw [gauge_distE0 hT hS g g'] at key
  have hmag : ContDiffOn ℝ ∞ (fun z => magField B z - magField B' z) (slab S) :=
    (contDiffOn_magField (isOpen_slab S) g.smooth_B).sub
      (contDiffOn_magField (isOpen_slab S) g'.smooth_B)
  refine le_trans (le_of_eq (scaleNorm_Ioo_congr fun s hs => ?_)) (le_add_self.trans key)
  have hs' := Ioo_subset_Ioc_self hs
  have e1 : (fun x : Plane => magField B (s, x) - magField B' (s, x)) =
      fun x => A.mag t s x - A'.mag t s x := by
    funext x
    rw [congrFun (g.magField_eq hs') x, congrFun (g'.magField_eq hs') x]
  have e2 := parNorm_zero_ofReal hmag hs 0 (a + 1) 2
  rw [e1, zero_add, Nat.cast_add, Nat.cast_one] at e2
  exact e2.symm

/-! ### The electric field of one solution from the heat-time `s₀/2` -/

end Magnetic
