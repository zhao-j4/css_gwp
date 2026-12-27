module

public import css_gwp.Difference.Source.Norms
public import css_gwp.Difference.Source.Algebra
import css_gwp.Tension.Main.Differences
import css_gwp.Tension.SchrodingerDiff.Words
import css_gwp.Tension.SchrodingerDiff.Fields
import css_gwp.Caloric.MagneticDiff.Energy
import css_gwp.Caloric.TraceMap.Basic
import css_gwp.Caloric.GradientSmoothing.Tools
import css_gwp.Magnetic.Covariant.Iterated

/-!
# Section 10: the norms in the heat-time of the two gauged solutions

The sums of norms which appear in the source difference above `s₀`, and their estimates in
`L²_{ds/s} (s₀, S)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public noncomputable section

namespace Magnetic

/-! ### The norms of the two gauged solutions -/

/-- The sum of the `L^∞` norms of the covariant derivatives of `ψ` of orders `1, …, N + 2`. -/
@[expose] def srcJetSum (N : ℕ) (B : HConn) (ψ : HPlane → ℂ) (s : ℝ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (N + 2), parNorm B 0 (k + 1) ⊤ ψ s

/-- The sum of the `L²` norms of the differences of the covariant derivatives of `ψ`, `ψ'`. -/
@[expose] def srcJetDiffSum (N : ℕ) (B B' : HConn) (ψ ψ' : HPlane → ℂ) (s : ℝ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (N + 2), parNormDiff B B' 0 (k + 1) 2 ψ ψ' s

/-- The `L²` norms of the derivatives of the differences of the electric and magnetic
fields. -/
@[expose] def srcFieldDiffSum (N : ℕ) (B B' : HConn) (E E' : Fin 2 → HPlane → ℝ)
    (s : ℝ) : ℝ≥0∞ :=
  ∑ a ∈ Finset.range (N + 2),
    ((∑ j, parNorm 0 (1 / 2) a 2 (fun z => (E j z : ℂ) - (E' j z : ℂ)) s) +
      parNorm 0 0 (a + 1) 2 (fun z => ((magField B z - magField B' z : ℝ) : ℂ)) s)

/-- The `L^∞` norms of the derivatives of the second solution's electric field and `∂ F`. -/
@[expose] def srcFieldSum (N : ℕ) (B' : HConn) (E' : Fin 2 → HPlane → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ∑ a ∈ Finset.range (N + 2), ∑ j : Fin 2,
    (parNorm 0 (1 / 2) a ⊤ (fun w => (E' j w : ℂ)) s + parNorm 0 (1 / 2) a ⊤ (dMag B' j) s)

/-! ### The norms in `L²_{ds/s} (s₀, S)` -/

/-- The differences of the derivatives of `ψ` are controlled by the distance of the solutions. -/
lemma scaleNorm_srcJetDiffSum_le {lam S t s₀ : ℝ} (N M : ℕ) {A A' : DConn}
    {φ φ' : DSpace → ℂ} {Y Y' : FEConfig} {B B' : HConn} {ψ ψ' Ψ Ψ' : HPlane → ℂ}
    {E E' : Fin 2 → HPlane → ℝ} (g : IsSourceGauge lam S t A φ Y B ψ E Ψ)
    (g' : IsSourceGauge lam S t A' φ' Y' B' ψ' E' Ψ') (hs₀ : 0 < s₀) :
    scaleNorm (Ioo s₀ S) 2 (srcJetDiffSum N B B' ψ ψ') ≤ (N + 2 : ℕ) * (ENNReal.ofReal
      (s₀ ^ (1 / 2 : ℝ)) + distPathE0 N M S Y Y' (A.slice t) (A'.slice t) (dslice φ t)
        (dslice φ' t)) := by
  set d' := ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + distPathE0 N M S Y Y' (A.slice t) (A'.slice t)
    (dslice φ t) (dslice φ' t) with hd'
  refine (scaleNorm_mono_set (Ioo_subset_Ioo hs₀.le le_rfl) _ _).trans
    ((scaleNorm_sum_le one_le_two _ _).trans ?_)
  refine (Finset.sum_le_sum (g := fun _ => d') fun k hk => ?_).trans_eq (by simp)
  have h1 : scaleNorm (Ioo 0 S) 2 (parNormDiff B B' 0 (k + 1) 2 ψ ψ') ≤
      scaleNorm (Ioo 0 S) 2 (pathNormDiff (A.slice t) (A'.slice t) 0 (k + 1) 2 (dslice φ t)
        (dslice φ' t)) :=
    le_of_eq (scaleNorm_Ioo_congr fun s hs =>
      g.slice.parNormDiff_eq g'.slice (Ioo_subset_Ioc_self hs) _ _ _)
  exact h1.trans ((scaleNorm_pathNormDiff_le_distPathE0 (Finset.mem_range.1 hk)).trans
    le_add_self)

/-- The norm of the differences of the electric and magnetic fields. -/
lemma exists_scaleNorm_srcFieldDiffSum_le {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S)
    (N M : ℕ) : ∃ Ka : ℝ≥0, ∀ (T : ℝ) (A A' : DConn) (φ φ' : DSpace → ℂ)
    (X X' : ℝ → ℝ → FEConfig) (t s₀ : ℝ), IsSmoothDP lam T S A φ X →
    IsSmoothDP lam T S A' φ' X' → IsCaloricTemporal T S A → IsCaloricTemporal T S A' →
    t ∈ Ioo 0 T → 0 < s₀ → s₀ < S / 1000 →
    ∀ (B B' : HConn) (ψ ψ' Ψ Ψ' : HPlane → ℂ) (E E' : Fin 2 → HPlane → ℝ),
    IsSourceGauge lam S t A φ (X t 0) B ψ E Ψ →
    IsSourceGauge lam S t A' φ' (X' t 0) B' ψ' E' Ψ' →
    scaleNorm (Ioo s₀ S) 2 (srcFieldDiffSum N B B' E E') ≤
      Ka * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) * (ENNReal.ofReal
        (s₀ ^ (1 / 2 : ℝ)) + distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t)
          (dslice φ t) (dslice φ' t)) := by
  choose ce hce using fun a => elec_diff hlam hS a N M
  choose cf hcf using fun a => exists_mag_diff_scaleNorm_le hlam hS N M a
  refine ⟨∑ a ∈ Finset.range (N + 2), (ce a + cf a),
    fun T A A' φ φ' X X' t s₀ h h' hA hA' ht hs₀ hsS B B' ψ ψ' Ψ Ψ' E E' g g' => ?_⟩
  have hsub : Ioo s₀ S ⊆ Ioo 0 S := Ioo_subset_Ioo hs₀.le le_rfl
  have hBs := g.smooth_B
  have hBs' := g'.smooth_B
  refine (scaleNorm_mono_set hsub _ _).trans ((scaleNorm_sum_le one_le_two _ _).trans ?_)
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  refine (scaleNorm_add_le one_le_two _ _).trans ?_
  rw [ENNReal.coe_add, add_mul, add_mul]
  refine add_le_add ?_ ?_
  · have key := hce a T A A' φ φ' X X' t s₀ h h' hA.caloric hA'.caloric ht hs₀ hsS
    refine le_trans (le_of_eq (scaleNorm_Ioo_congr fun s hs => ?_)) key
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hm : ContDiffOn ℝ ∞ (fun z => E j z - E' j z) (slab S) :=
      (g.tension.smooth_E j).sub (g'.tension.smooth_E j)
    have e0 : (fun z => (E j z : ℂ) - (E' j z : ℂ)) =
        fun z => ((E j z - E' j z : ℝ) : ℂ) := by
      funext z
      rw [Complex.ofReal_sub]
    have e1 : (fun x : Plane => E j (s, x) - E' j (s, x)) =
        fun x => A.elec t s j x - A'.elec t s j x := by
      funext x
      rw [congrFun (g.elec s hs j) x, congrFun (g'.elec s hs j) x]
    have e2 := parNorm_zero_ofReal hm hs (1 / 2) a 2
    have e3 : (1 : ℝ) / 2 + (a : ℝ) / 2 = (1 + (a : ℝ)) / 2 := by ring
    rw [e1, e3] at e2
    rw [e0]
    exact e2
  · have key := hcf a T A A' φ φ' X X' t s₀ h h' hA hA' ht hs₀ hsS
    refine le_trans (le_of_eq (scaleNorm_Ioo_congr fun s hs => ?_)) key
    have hm : ContDiffOn ℝ ∞ (fun z => magField B z - magField B' z) (slab S) :=
      (contDiffOn_magField (isOpen_slab S) hBs).sub (contDiffOn_magField (isOpen_slab S) hBs')
    have e1 : (fun x : Plane => magField B (s, x) - magField B' (s, x)) =
        fun x => A.mag t s x - A'.mag t s x := by
      funext x
      rw [congrFun (g.magField_eq (Ioo_subset_Ioc_self hs)) x,
        congrFun (g'.magField_eq (Ioo_subset_Ioc_self hs)) x]
    have e2 := parNorm_zero_ofReal hm hs 0 (a + 1) 2
    rw [e1, zero_add, Nat.cast_add, Nat.cast_one] at e2
    exact e2

/-- The logarithmic weight at `s₀ / 2` is at most `3 log (S / s₀) ^ (1/2)`. -/
lemma logWeight_half_le {S s₀ : ℝ} (hS : 0 < S) (hs₀ : 0 < s₀)
    (hlog : 1 ≤ Real.log (S / s₀)) :
    logWeight S (s₀ / 2) ≤ 3 * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) := by
  set l : ℝ := Real.log (S / s₀) ^ (1 / 2 : ℝ) with hl
  have hl1 : 1 ≤ l := Real.one_le_rpow hlog (by norm_num)
  rw [logWeight, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : Real.log (S / (s₀ / 2)) ≤ 2 ^ 2 * Real.log (S / s₀) := by
    have e : S / (s₀ / 2) = 2 * (S / s₀) := by ring
    rw [e, Real.log_mul two_ne_zero (div_pos hS hs₀).ne']
    have := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) two_pos
    linarith
  have h5 : Real.log (S / (s₀ / 2)) ^ (1 / 2 : ℝ) ≤ 2 * l := by
    rw [hl, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    refine (Real.sqrt_le_sqrt h4).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  linarith

/-- The `L²` norm of the electric field at heat-time `s₀ / 2` is bounded up to the logarithm. -/
lemma exists_elec_half_le {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (N : ℕ) :
    ∃ C : ℝ≥0, ∀ (T : ℝ) (A' : DConn) (φ' : DSpace → ℂ) (X' : ℝ → ℝ → FEConfig) (t s₀ : ℝ),
    IsSmoothDP lam T S A' φ' X' → t ∈ Ioo 0 T → 0 < s₀ → s₀ < S / 1000 →
    ∀ (B' : HConn) (ψ' Ψ' : HPlane → ℂ) (E' : Fin 2 → HPlane → ℝ),
    IsSourceGauge lam S t A' φ' (X' t 0) B' ψ' E' Ψ' → ∀ j,
    eLpNorm (fun x : Plane => E' j (s₀ / 2, x)) 2 volume ≤
      (C : ℝ≥0∞) * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) := by
  obtain ⟨Cf, hCf⟩ := exists_field_jet_bounds hlam hS (N + 2)
  refine ⟨3 * Cf, fun T A' φ' X' t s₀ h' ht hs₀ hsS B' ψ' Ψ' E' g' j => ?_⟩
  have hr : s₀ / 2 ∈ Ioo 0 S := ⟨by positivity, by linarith⟩
  have key := ((hCf T A' φ' X' t (s₀ / 2) h' ht (Ioo_subset_Ioc_self hr)).1 j []
    (Nat.zero_le _)).1
  have hw : ENNReal.ofReal (√(s₀ / 2)) ≠ 0 := by
    simp only [Ne, ENNReal.ofReal_eq_zero, not_le, Real.sqrt_pos]
    exact hr.1
  have e1 : eLpNorm (eJet A' t (s₀ / 2) j []) 2 volume =
      ENNReal.ofReal (√(s₀ / 2)) * eLpNorm (fun x : Plane => E' j (s₀ / 2, x)) 2 volume := by
    have hc : Continuous fun x : Plane => E' j (s₀ / 2, x) :=
      (contDiff_slice (g'.tension.smooth_E j) hr).continuous
    have e2 : eJet A' t (s₀ / 2) j [] =
        fun x => ((√(s₀ / 2) : ℝ) : ℂ) * (E' j (s₀ / 2, x) : ℂ) := by
      funext x
      rw [congrFun (g'.elec _ hr j) x]
      simp [eJet, iterD, Real.sqrt_eq_rpow]
    rw [e2, eLpNorm_ofReal_mul_left (Real.sqrt_nonneg _)]
    exact congrArg _ (eLpNorm_congr_norm_ae
      (Complex.continuous_ofReal.comp hc).aestronglyMeasurable hc.aestronglyMeasurable
      (Eventually.of_forall fun x => Complex.norm_real _))
  rw [e1, ENNReal.mul_le_mul_iff_right hw ENNReal.ofReal_ne_top] at key
  refine key.trans ((mul_le_mul' le_rfl
    (logWeight_half_le hS hs₀ (one_le_log_div hs₀ hsS))).trans_eq ?_)
  rw [ENNReal.coe_mul, ENNReal.coe_ofNat]
  ring

/-- The norm of the `L^∞` norms of the fields of the second solution. -/
lemma exists_scaleNorm_srcFieldSum_le {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (N : ℕ) :
    ∃ Kq : ℝ≥0, ∀ (T : ℝ) (A' : DConn) (φ' : DSpace → ℂ) (X' : ℝ → ℝ → FEConfig)
    (t s₀ : ℝ), IsSmoothDP lam T S A' φ' X' → t ∈ Ioo 0 T → 0 < s₀ → s₀ < S / 1000 →
    ∀ (B' : HConn) (ψ' Ψ' : HPlane → ℂ) (E' : Fin 2 → HPlane → ℝ),
    IsSourceGauge lam S t A' φ' (X' t 0) B' ψ' E' Ψ' →
    scaleNorm (Ioo s₀ S) 2 (srcFieldSum N B' E') ≤
      Kq * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) := by
  choose cq hcq using exists_scaleNorm_top_le_of_heat
  choose cm hcm using exists_scaleNorm_dMag_top_le lam S hlam hS
  obtain ⟨Ce, hCe⟩ := exists_elec_half_le hlam hS N
  refine ⟨∑ a ∈ Finset.range (N + 2), ∑ _j : Fin 2, (cq a * Ce + cm a),
    fun T A' φ' X' t s₀ h' ht hs₀ hsS B' ψ' Ψ' E' g' => ?_⟩
  have hs₀S : s₀ < S := by linarith
  refine (scaleNorm_sum_le one_le_two _ _).trans ?_
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  refine (scaleNorm_sum_le one_le_two _ _).trans ?_
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (scaleNorm_add_le one_le_two _ _).trans ?_
  rw [ENNReal.coe_add, ENNReal.coe_mul, add_mul, mul_assoc]
  refine add_le_add ?_ (hcm a _ _ _ s₀ j g'.tension.ext hs₀ hsS)
  refine (hcq a S s₀ (E' j) hs₀ hs₀S (g'.tension.smooth_E j)
    (g'.tension.heat_E j) (by
      obtain ⟨Mb, hMb, hb⟩ := g'.tension.bound_E
      exact ⟨Mb, hMb, fun s hs => hb s hs j⟩)).trans (mul_le_mul' le_rfl ?_)
  exact hCe T A' φ' X' t s₀ h' ht hs₀ hsS B' ψ' Ψ' E' g' j

end Magnetic
