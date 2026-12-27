module

public import css_gwp.Tension.Defs
public import css_gwp.Tension.Electric
public import css_gwp.Caloric.MetricDefs
import css_gwp.Tension.MagneticField
import css_gwp.Tension.Schrodinger.Source
import css_gwp.Tension.Schrodinger.ZeroOrder
import css_gwp.Magnetic.ParabolicSmoothing
import css_gwp.Magnetic.HeatEquation.Slices
import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Caloric.SmoothExt
import css_gwp.Caloric.ScalarBounds.Charge
import css_gwp.Caloric.DyadicSmoothing
import css_gwp.Caloric.DyadicSmoothing.Envelope
import css_gwp.Caloric.GradientSmoothing.Tools

/-!
# Section 6: the Schrödinger tension field

The bound (6.9) for the right side of the equation for the Schrödinger tension field `Ψ`, and the
resulting envelope bounds for `Ψ`.

* `core_schrSource_envelope`: `‖s^{1/2}(s^{1/2}𝐃)^{(n)} schrSource(s)‖₂ ≤ C B(s) c(s)`, where
  `B(s) = ‖φ(s)‖_∞ ‖𝐃φ̄‖₂ + S⁻¹`.
* `core_schr_envelope`: `‖s^{-1/2}(s^{1/2}𝐃)^{(n)} Ψ(s)‖₂ ≤ C B(s) c(s)`.

The bilinear estimates for the source are in `css_gwp.Tension.Schrodinger.Source`, the Leibniz
rule in `css_gwp.Tension.Schrodinger.Leibniz`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace Magnetic

private theorem eLpNorm_le_of_parNorm_le {A : HPlane → HPlane →L[ℝ] ℝ} {U : HPlane → ℂ}
    {α s e : ℝ} {n : ℕ} {p : ℝ≥0∞} {Y : ℝ≥0∞} (hs : 0 < s) (h : parNorm A α n p U s ≤ Y)
    (w : List (Fin 2)) (hw : w.length = n) (he : α + n / 2 = e) :
    eLpNorm (fun x : Plane => iterCovD A ex w U (s, x)) p volume ≤
      ENNReal.ofReal (s ^ (-e)) * Y := by
  have h1 := (eLpNorm_iterCovD_le_parNorm A α p U s w).trans (hw ▸ h)
  rw [hw, he] at h1
  have h2 : ENNReal.ofReal (s ^ (-e)) * ENNReal.ofReal (s ^ e) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← Real.rpow_add hs, neg_add_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl h1)
  rw [← mul_assoc, h2, one_mul]

private theorem ofReal_rpow_half_pow {s : ℝ} (hs : 0 < s) (k : ℕ) :
    ENNReal.ofReal (s ^ (-(1 / 2) : ℝ)) ^ k = ENNReal.ofReal (s ^ (-((k : ℝ) / 2))) := by
  rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hs.le _), ← Real.rpow_natCast,
    ← Real.rpow_mul hs.le]
  congr 2
  ring

/-- The curvature of two spatial directions is `0` or `± F₁₂`. -/
private theorem exists_curv_eq_mul_magField (A : HPlane → HPlane →L[ℝ] ℝ) (a b : Fin 2) :
    ∃ t : ℂ, ‖t‖ ≤ 1 ∧ (fun z => (curv A (ex a) (ex b) z : ℂ)) =
      fun z => t * (magField A z : ℂ) := by
  fin_cases a <;> fin_cases b
  · exact ⟨0, by simp, by simp⟩
  · exact ⟨1, by simp, by simp only [one_mul]; rfl⟩
  · refine ⟨-1, by simp, funext fun z => ?_⟩
    change (curv A (ex 1) (ex 0) z : ℂ) = -1 * (curv A (ex 0) (ex 1) z : ℂ)
    rw [curv_antisymm]
    simp
  · exact ⟨0, by simp, by simp⟩

private theorem eLpNorm_iterD_curv_le {S s : ℝ} {A : HPlane → HPlane →L[ℝ] ℝ}
    (hA : ContDiffOn ℝ ∞ A (slab S)) (hs : s ∈ Ioo 0 S) (w : List (Fin 2)) (a b : Fin 2) :
    eLpNorm (fun x : Plane => iterD ex w (fun z => (curv A (ex a) (ex b) z : ℂ)) (s, x)) 2
        volume ≤
      eLpNorm (fun x : Plane => iterCovD 0 ex w (fun z => (magField A z : ℂ)) (s, x)) 2
        volume := by
  obtain ⟨t, ht, he⟩ := exists_curv_eq_mul_magField A a b
  have hΩ := isOpen_slab S
  have h0 : ContDiffOn ℝ ∞ (0 : HPlane → HPlane →L[ℝ] ℝ) (slab S) := contDiffOn_const
  have hF : ContDiffOn ℝ ∞ (fun z => (magField A z : ℂ)) (slab S) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_magField hΩ hA)
  have e1 : (fun x : Plane => iterD ex w (fun z => (curv A (ex a) (ex b) z : ℂ)) (s, x)) =
      fun x => t * iterCovD 0 ex w (fun z => (magField A z : ℂ)) (s, x) := by
    funext x
    have h := iterCovD_const_mul_sum (κ := Unit) (d := ex) hΩ h0 t
      (g := fun _ z => (magField A z : ℂ)) (fun _ => hF) w (x := (s, x)) ⟨hs, mem_univ x⟩
    simp only [Finset.univ_unique, Finset.sum_singleton] at h
    rw [he, ← iterCovD_zero]
    exact h
  rw [e1]
  refine (eLpNorm_const_smul t (fun x : Plane =>
    iterCovD 0 ex w (fun z => (magField A z : ℂ)) (s, x)) 2 volume).le.trans ?_
  refine mul_le_of_le_one_left' ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 ht

/-- **The bound (6.9)** (`eq:css-rhs`) for the right side of the equation for the Schrödinger
tension field: `‖s^{1/2}(s^{1/2}𝐃)^{(n)} N(s)‖₂ ≤ C (‖φ(s)‖_∞ ‖𝐃φ̄‖₂ + S⁻¹) c(s)`. -/
theorem core_schrSource_envelope {lam : ℝ} (hlam : 0 < lam) (K : ℝ≥0) (n : ℕ) : ∃ C : ℝ≥0,
    ∀ (S : ℝ) (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) (E : Fin 2 → HPlane → ℝ) (Ψ : HPlane → ℂ)
    (c : ℝ → ℝ≥0∞) (s : ℝ), 0 < S → IsTensionSlice lam S X A φ E Ψ →
    IsFreqEnvelope K lam S X A φ c → s ∈ Ioo 0 S →
    parNorm A (1 / 2) n 2 (schrSource lam A φ E) s ≤
      C * (eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume * ∑ j, eLpNorm (X.Dφ j) 2 volume +
        ENNReal.ofReal S⁻¹) * c s := by
  choose C2 hC2 using fun k => IsSmoothExt.parNorm_scalar_le k
  choose Cd hCd using fun k => dyadic_smoothing hlam k
  choose Ce hCe using fun a => core_elec_Lp hlam a
  choose Cf hCf using fun a => core_elec_envelope hlam K a
  choose Cm hCm using fun a => core_magField_Lp a
  choose Cg hCg using fun a => magField_envelope a
  obtain ⟨Cs, hCs⟩ := eLpNorm_iterCovD_schrSource_le lam n
  set Kt : ℝ≥0 := 1 + ∑ a ∈ Finset.range (n + 1), (C2 a + Cd a + Ce a + Cf a + Cm a + Cg a)
    with hKt
  have hle : ∀ a ≤ n, C2 a ≤ Kt ∧ Cd a ≤ Kt ∧ Ce a ≤ Kt ∧ Cf a ≤ Kt ∧ Cm a ≤ Kt ∧
      Cg a ≤ Kt := by
    intro a ha
    have h : C2 a + Cd a + Ce a + Cf a + Cm a + Cg a ≤ Kt :=
      (Finset.single_le_sum (f := fun a => C2 a + Cd a + Ce a + Cf a + Cm a + Cg a)
        (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le ha))).trans le_add_self
    simp only [add_assoc] at h
    exact ⟨le_self_add.trans h, le_self_add.trans (le_add_self.trans h),
      le_self_add.trans (le_add_self.trans (le_add_self.trans h)),
      le_self_add.trans (le_add_self.trans (le_add_self.trans (le_add_self.trans h))),
      le_self_add.trans (le_add_self.trans (le_add_self.trans (le_add_self.trans
        (le_add_self.trans h)))),
      le_add_self.trans (le_add_self.trans (le_add_self.trans (le_add_self.trans
        (le_add_self.trans h))))⟩
  have hKt1 : 1 ≤ Kt := le_self_add
  refine ⟨2 ^ n * (Cs * Kt ^ 3), fun S X A φ E Ψ c s hS0 h hc hs => ?_⟩
  obtain ⟨hS, hS1, -, hD, -⟩ := h.ext.basic hlam
  have hf := h.ext.toFlow
  have hs0 : 0 < s := hs.1
  have hsI : s ∈ Ioc 0 S := ⟨hs0, hs.2.le⟩
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hDdef
  set m := eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume with hm
  set W := ENNReal.ofReal S⁻¹ with hW
  set H := ENNReal.ofReal (s ^ (-(1 / 2) : ℝ)) with hH
  set B := m * D + W with hB
  set M := 1 + m + D with hM
  have hDt : D ≠ ⊤ := X.dNorm_ne_top
  have hmt : m ≠ ⊤ := h.ext.eLpNorm_scalar_top_ne_top hlam hsI
  have hct : c s ≠ ⊤ := hc.finite s hsI
  have hMt : M ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hmt⟩, hDt⟩
  have hBt : B ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hmt hDt, ENNReal.ofReal_ne_top⟩
  have hD2 : D * D ≤ 4 * W := by
    rw [← sq]
    exact h.ext.dNorm_sq_le hlam
  have hDW : D ≤ 2 * W := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] at hD
    refine hD.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_))
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hS hS1.le (by norm_num)
  have hMD : M * D ≤ 8 * B := by
    have e1 : M * D = D + m * D + D * D := by rw [hM]; ring
    rw [e1, hB, mul_add]
    calc D + m * D + D * D ≤ 2 * W + m * D + 4 * W := add_le_add (add_le_add hDW le_rfl) hD2
      _ = m * D + 6 * W := by ring
      _ ≤ 8 * (m * D) + 8 * W :=
        add_le_add (le_mul_of_one_le_left' (by norm_num)) (mul_le_mul' (by norm_num) le_rfl)
  have hmD : (m + D) * D ≤ 8 * B := by
    rw [add_mul, hB, mul_add]
    exact add_le_add (le_mul_of_one_le_left' (by norm_num))
      (hD2.trans (mul_le_mul' (by norm_num) le_rfl))
  have hHk : ∀ k : ℕ, H ^ k = ENNReal.ofReal (s ^ (-((k : ℝ) / 2))) := fun k =>
    ofReal_rpow_half_pow hs0 k
  have hK' : ∀ a : ℝ≥0, a ≤ Kt → ∀ Y : ℝ≥0∞, (a : ℝ≥0∞) * Y ≤ Kt * Y := fun a ha Y =>
    mul_le_mul' (ENNReal.coe_le_coe.2 ha) le_rfl
  have hA := hf.ym.smooth
  -- the derivatives of `φ`
  have h2 : ∀ (w : List (Fin 2)) (k : ℕ), w.length = k + 1 → k ≤ n →
      eLpNorm (fun x : Plane => iterCovD A ex w φ (s, x)) 2 volume ≤ Kt * D * H ^ k := by
    intro w k hw hk
    have h1 := hC2 k lam S X A φ 2 s hlam h.ext le_rfl hsI
    refine (eLpNorm_le_of_parNorm_le (e := (k : ℝ) / 2) hs0 h1 w hw ?_).trans ?_
    · rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; push_cast; ring
    rw [← hHk, mul_comm]
    exact mul_le_mul' (hK' _ (hle k hk).1 D) le_rfl
  have hi : ∀ (w : List (Fin 2)), w.length ≤ n →
      eLpNorm (fun x : Plane => iterCovD A ex w φ (s, x)) ⊤ volume ≤
        Kt * (m + D) * H ^ w.length := by
    intro w hw
    rcases w with _ | ⟨j, v⟩
    · simp only [List.length_nil, pow_zero, mul_one, iterCovD_nil]
      exact le_self_add.trans (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2 hKt1))
    have hlen : (j :: v).length = v.length + 1 := rfl
    have hv : v.length ≤ n := by rw [hlen] at hw; omega
    have h1 := hC2 v.length lam S X A φ ⊤ s hlam h.ext le_top hsI
    refine (eLpNorm_le_of_parNorm_le (e := ((j :: v).length : ℝ) / 2) hs0 h1 _ hlen ?_).trans ?_
    · rw [ENNReal.inv_top, ENNReal.toReal_zero, hlen]; push_cast; ring
    rw [← hHk, mul_comm]
    exact mul_le_mul' ((hK' _ (hle _ hv).1 D).trans (mul_le_mul' le_rfl le_add_self)) le_rfl
  have hcc : ∀ (w : List (Fin 2)) (k : ℕ), w.length = k + 2 → k ≤ n →
      eLpNorm (fun x : Plane => iterCovD A ex w φ (s, x)) 2 volume ≤ Kt * c s * H ^ (k + 1) := by
    intro w k hw hk
    have h1 := le_add_self.trans (hCd k S X A φ c s h.ext hc.toIsEnvelope hsI)
    refine (eLpNorm_le_of_parNorm_le (e := ((k + 1 : ℕ) : ℝ) / 2) hs0 h1 w hw ?_).trans ?_
    · push_cast; ring
    rw [← hHk, mul_comm]
    exact mul_le_mul' (hK' _ (hle k hk).2.1 _) le_rfl
  -- the electric field
  have h00 : ∀ (a : List (Fin 2)) (l : Fin 2), iterD ex a (fun z => (E l z : ℂ)) =
      iterCovD 0 ex a (fun z => (E l z : ℂ)) := fun a l => (iterCovD_zero _ _ _).symm
  have hE0 : ∀ (w : List (Fin 2)) (l : Fin 2), w.length ≤ n →
      eLpNorm (fun x : Plane => iterD ex w (fun z => (E l z : ℂ)) (s, x)) 2 volume ≤
        Kt * B * H ^ w.length := by
    intro w l hw
    have h1 := hCe w.length S X A φ E Ψ s 2 hS0 h hs le_rfl
    have h3 := (Finset.single_le_sum (f := fun j => parNorm 0 (1 / 2 - ((2 : ℝ≥0∞)⁻¹).toReal)
      w.length 2 (fun z => (E j z : ℂ)) s) (fun _ _ => zero_le) (Finset.mem_univ l)).trans h1
    rw [h00]
    refine (eLpNorm_le_of_parNorm_le (e := (w.length : ℝ) / 2) hs0 h3 w rfl ?_).trans ?_
    · rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; ring
    rw [← hHk, mul_comm]
    exact mul_le_mul' (hK' _ (hle _ hw).2.2.1 _) le_rfl
  have hE1 : ∀ (w : List (Fin 2)) (j l : Fin 2), w.length ≤ n →
      eLpNorm (fun x : Plane => iterD ex (j :: w) (fun z => (E l z : ℂ)) (s, x)) 2 volume ≤
        Kt * M * c s * H ^ (w.length + 1) := by
    intro w j l hw
    have h1 := hCf w.length S X A φ E Ψ c s hS0 h hc hs
    have h3 := (Finset.single_le_sum (f := fun i => parNorm 0 0 (w.length + 1) 2
      (fun z => (E i z : ℂ)) s) (fun _ _ => zero_le) (Finset.mem_univ l)).trans h1
    rw [h00]
    refine (eLpNorm_le_of_parNorm_le (e := ((w.length + 1 : ℕ) : ℝ) / 2) hs0 h3 (j :: w) rfl
      (zero_add _)).trans ?_
    rw [← hHk, mul_comm]
    refine mul_le_mul' ?_ le_rfl
    exact mul_le_mul' (mul_le_mul' (ENNReal.coe_le_coe.2 (hle _ hw).2.2.2.1) le_rfl) le_rfl
  -- the magnetic field
  have hF0 : ∀ (w : List (Fin 2)) (a b : Fin 2), w.length ≤ n →
      eLpNorm (fun x : Plane =>
          iterD ex (w ++ [a]) (fun z => (curv A (ex a) (ex b) z : ℂ)) (s, x)) 2 volume ≤
        Kt * B * H ^ w.length := by
    intro w a b hw
    have h1 := hCm w.length lam S X A φ s 2 hlam hS0 h.ext hsI le_rfl
    refine (eLpNorm_iterD_curv_le hA hs _ a b).trans ?_
    refine (eLpNorm_le_of_parNorm_le (e := (w.length : ℝ) / 2) hs0 h1 (w ++ [a]) (by simp)
      ?_).trans ?_
    · rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; push_cast; ring
    rw [← hHk, mul_comm]
    exact mul_le_mul' (hK' _ (hle _ hw).2.2.2.2.1 _) le_rfl
  have hF1 : ∀ (w : List (Fin 2)) (j a b : Fin 2), w.length ≤ n →
      eLpNorm (fun x : Plane =>
          iterD ex (j :: (w ++ [a])) (fun z => (curv A (ex a) (ex b) z : ℂ)) (s, x)) 2 volume ≤
        Kt * M * c s * H ^ (w.length + 1) := by
    intro w j a b hw
    have h1 := hCg w.length lam S X A φ c s hlam h.ext hc.toIsEnvelope hsI
    refine (eLpNorm_iterD_curv_le hA hs _ a b).trans ?_
    refine (eLpNorm_le_of_parNorm_le (e := ((w.length + 1 : ℕ) : ℝ) / 2) hs0 h1
      (j :: (w ++ [a])) (by simp) ?_).trans ?_
    · push_cast; ring
    rw [← hHk, mul_comm]
    refine mul_le_mul' ?_ le_rfl
    exact mul_le_mul' (mul_le_mul' (ENNReal.coe_le_coe.2 (hle _ hw).2.2.2.2.2) le_rfl) le_rfl
  have key := hCs S s A φ E Kt D m (c s) M B H hA hf.smooth h.smooth_E hs
    (ENNReal.one_le_coe_iff.2 hKt1) ENNReal.coe_ne_top hDt hct hMt hBt ENNReal.ofReal_ne_top
    hMD hmD h2 hi hcc hE0 hE1 hF0 hF1
  have hsum : ∑ J : Fin n → Fin 2, eLpNorm (fun x : Plane =>
        iterCovD A ex (List.ofFn J) (schrSource lam A φ E) (s, x)) 2 volume ≤
      (2 ^ n : ℕ) * (Cs * ((Kt : ℝ≥0∞) ^ 3 * (B * c s * H ^ (n + 1)))) := by
    refine (Finset.sum_le_sum fun J _ => key (List.ofFn J) (List.length_ofFn ..)).trans_eq ?_
    simp
  have hP : ENNReal.ofReal (s ^ ((1 / 2 : ℝ) + n / 2)) * H ^ (n + 1) = 1 := by
    rw [hHk, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _), ← Real.rpow_add hs0,
      show (1 / 2 : ℝ) + n / 2 + -(((n + 1 : ℕ) : ℝ) / 2) = 0 by push_cast; ring,
      Real.rpow_zero, ENNReal.ofReal_one]
  rw [parNorm]
  refine (mul_le_mul' le_rfl hsum).trans_eq ?_
  calc _ = (ENNReal.ofReal (s ^ ((1 / 2 : ℝ) + n / 2)) * H ^ (n + 1)) *
        (((2 ^ n : ℕ) : ℝ≥0∞) * (Cs * (Kt : ℝ≥0∞) ^ 3) * B * c s) := by ring
    _ = _ := by
      rw [hP, one_mul]
      push_cast
      ring

/-- The factor lost when `‖φ(·)‖_∞ ‖𝐃φ̄‖₂ + S⁻¹` is compared between the heat-times `r ≤ s`. -/
private theorem exists_scalarWeight_le {lam : ℝ} (hlam : 0 < lam) : ∃ C : ℝ≥0, ∀ (S : ℝ)
    (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) (r s : ℝ), IsSmoothExt lam S X A φ → 0 < r →
    r ≤ s → s ≤ S →
    eLpNorm (fun x : Plane => φ (r, x)) ⊤ volume * ∑ j, eLpNorm (X.Dφ j) 2 volume +
        ENNReal.ofReal S⁻¹ ≤
      C * ENNReal.ofReal ((s / r) ^ (1 / 100 : ℝ)) *
        (eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume * ∑ j, eLpNorm (X.Dφ j) 2 volume +
          ENNReal.ofReal S⁻¹) := by
  obtain ⟨Cb, hCb⟩ := IsSmoothExt.eLpNorm_scalar_top_le
  refine ⟨1 + 32 * Cb, fun S X A φ r s h hr hrs hsS => ?_⟩
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hDdef
  set m := eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume with hm
  set W := ENNReal.ofReal S⁻¹ with hW
  set x := s / r with hx
  have hx1 : 1 ≤ x := (one_le_div hr).2 hrs
  set L := ENNReal.ofReal (Real.log x ^ (1 / 2 : ℝ)) with hL
  set P := ENNReal.ofReal (x ^ (1 / 100 : ℝ)) with hP
  have hP1 : 1 ≤ P := ENNReal.one_le_ofReal.2 (Real.one_le_rpow hx1 (by norm_num))
  have hLP : L ≤ 8 * P := by
    rw [hL, hP, show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by simp,
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := Real.log_le_rpow_div (zero_le_one.trans hx1) (ε := 1 / 50) (by norm_num)
    have h2 : Real.log x ≤ (8 * x ^ (1 / 100 : ℝ)) ^ 2 := by
      have e : (x ^ (1 / 100 : ℝ)) ^ 2 = x ^ (1 / 50 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hx1)]
        norm_num
      rw [mul_pow, e]
      have : 0 ≤ x ^ (1 / 50 : ℝ) := Real.rpow_nonneg (zero_le_one.trans hx1) _
      rw [div_div_eq_mul_div, div_one] at h1
      linarith
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_left (by positivity)).2 h2
  have hmr : eLpNorm (fun x : Plane => φ (r, x)) ⊤ volume ≤ m + Cb * L * D :=
    hCb lam S X A φ r s hlam h hr hrs hsS
  have hD2 : D * D ≤ 4 * W := by
    rw [← sq]
    exact h.dNorm_sq_le hlam
  calc _ ≤ (m + Cb * L * D) * D + W := add_le_add (mul_le_mul' hmr le_rfl) le_rfl
    _ = m * D + Cb * L * (D * D) + W := by ring
    _ ≤ m * D + Cb * (8 * P) * (4 * W) + W :=
      add_le_add (add_le_add le_rfl (mul_le_mul' (mul_le_mul' le_rfl hLP) hD2)) le_rfl
    _ = m * D + (32 * Cb * P + 1) * W := by ring
    _ ≤ (32 * Cb * P + P) * (m * D) + (32 * Cb * P + P) * W :=
      add_le_add (le_mul_of_one_le_left' (hP1.trans le_add_self))
        (mul_le_mul' (add_le_add le_rfl hP1) le_rfl)
    _ = ((1 + 32 * Cb : ℝ≥0) : ℝ≥0∞) * P * (m * D + W) := by
      push_cast
      ring

/-- The time integral which gives the zeroth order bound. -/
private theorem lintegral_weight_le {s : ℝ} (hs : 0 < s) :
    ∫⁻ r in Ioo 0 s, ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) *
        ENNReal.ofReal ((s / r) ^ (1 / 100 : ℝ)) * ENNReal.ofReal ((s / r) ^ (1 / 1000 : ℝ)) ≤
      3 * ENNReal.ofReal (s ^ (1 / 2 : ℝ)) := by
  have e1 : ∀ r ∈ Ioo 0 s, ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) *
        ENNReal.ofReal ((s / r) ^ (1 / 100 : ℝ)) * ENNReal.ofReal ((s / r) ^ (1 / 1000 : ℝ)) =
      ENNReal.ofReal (s ^ (11 / 1000 : ℝ)) * ENNReal.ofReal (r ^ (-(511 / 1000) : ℝ)) := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hx : 0 < s / r := div_pos hs hr0
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _), ← ENNReal.ofReal_mul
      (mul_nonneg (Real.rpow_nonneg hr0.le _) (Real.rpow_nonneg hx.le _)),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
    congr 1
    rw [mul_assoc, ← Real.rpow_add hx, Real.div_rpow hs.le hr0.le,
      show (1 / 100 + 1 / 1000 : ℝ) = 11 / 1000 by norm_num, div_eq_mul_inv (s ^ (11 / 1000 : ℝ)),
      ← Real.rpow_neg hr0.le, mul_left_comm, ← Real.rpow_add hr0]
    norm_num
  rw [setLIntegral_congr_fun measurableSet_Ioo e1,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_Ioo_rpow_neg hs.le (by norm_num : (511 / 1000 : ℝ) < 1),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp,
    ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e2 : s ^ (11 / 1000 : ℝ) * s ^ (1 - 511 / 1000 : ℝ) = s ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hs]
    norm_num
  rw [← mul_div_assoc, e2, div_le_iff₀ (by norm_num)]
  have : 0 ≤ s ^ (1 / 2 : ℝ) := Real.rpow_nonneg hs.le _
  linarith

/-- A function on `(s/2, s)` bounded by `K` has `L²_{ds/s}` norm at most `K`. -/
private theorem scaleNorm_two_Icc_half_le {s : ℝ} (hs : 0 < s) {g : ℝ → ℝ≥0∞} {K : ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict (Icc (s / 2) s))) (h : ∀ r ∈ Icc (s / 2) s, g r ≤ K) :
    scaleNorm (Icc (s / 2) s) 2 g ≤ K := by
  rw [scaleNorm_two_eq hg]
  have h1 : ∫⁻ r in Icc (s / 2) s, g r ^ 2 * ENNReal.ofReal r⁻¹ ≤ K ^ 2 := by
    refine (setLIntegral_mono' measurableSet_Icc (g := fun _ => K ^ 2 * ENNReal.ofReal (2 / s))
      fun r hr => ?_).trans ?_
    · refine mul_le_mul' (pow_le_pow_left' (h r hr) 2) (ENNReal.ofReal_le_ofReal ?_)
      rw [inv_eq_one_div, div_le_div_iff₀ (lt_of_lt_of_le (half_pos hs) hr.1) hs]
      linarith [hr.1]
    · rw [setLIntegral_const, Real.volume_Icc, mul_assoc,
        ← ENNReal.ofReal_mul (div_nonneg zero_le_two hs.le),
        show 2 / s * (s - s / 2) = 1 by field_simp; ring, ENNReal.ofReal_one, mul_one]
  refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans_eq ?_
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- **The envelope bound for the Schrödinger tension field**:
`‖s^{-1/2}(s^{1/2}𝐃)^{(n)} Ψ(s)‖₂ ≤ C (‖φ(s)‖_∞ ‖𝐃φ̄‖₂ + S⁻¹) c(s)`. -/
theorem core_schr_envelope {lam : ℝ} (hlam : 0 < lam) (K : ℝ≥0) (n : ℕ) : ∃ C : ℝ≥0,
    ∀ (S : ℝ) (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) (E : Fin 2 → HPlane → ℝ) (Ψ : HPlane → ℂ)
    (c : ℝ → ℝ≥0∞) (s : ℝ), 0 < S → IsTensionSlice lam S X A φ E Ψ →
    IsFreqEnvelope K lam S X A φ c → s ∈ Ioo 0 S →
    parNorm A (-(1 / 2)) n 2 Ψ s ≤
      C * (eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume * ∑ j, eLpNorm (X.Dφ j) 2 volume +
        ENNReal.ofReal S⁻¹) * c s := by
  choose Cs hCs using fun m => core_schrSource_envelope hlam K m
  obtain ⟨Cw, hCw⟩ := exists_scalarWeight_le hlam
  obtain ⟨Cp, hCp⟩ := parabolic_dyadic_smoothing n (-(1 / 2))
  -- the constants in the zeroth order bound and at the scales comparable to `s`
  set K0 : ℝ≥0 := 3 * (Cs 0 * Cw) with hK0
  set Kb : ℝ≥0 := Cw * ((2 : ℝ) ^ (1 / 100 : ℝ)).toNNReal * 2 with hKb
  refine ⟨Cp * (K0 * Kb + ∑ m ∈ Finset.range (n + 1), Cs m * Kb),
    fun S X A φ E Ψ c s hS0 h hc hs => ?_⟩
  have hf := h.ext.toFlow
  have hA := hf.ym.smooth
  have hs0 : 0 < s := hs.1
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hDdef
  set W := ENNReal.ofReal S⁻¹ with hW
  set B : ℝ → ℝ≥0∞ := fun r => eLpNorm (fun x : Plane => φ (r, x)) ⊤ volume * D + W with hB
  change _ ≤ ((Cp * (K0 * Kb + ∑ m ∈ Finset.range (n + 1), Cs m * Kb) : ℝ≥0) : ℝ≥0∞) *
    B s * c s
  have hN : ContDiffOn ℝ ∞ (schrSource lam A φ E) (slab S) :=
    (contDiffOn_parOp (isOpen_slab S) hA h.smooth_Ψ).congr fun z hz => (h.eq_Ψ z hz).symm
  -- zeroth order
  have h0 : ∀ t ∈ Ioo 0 S, eLpNorm (fun x : Plane => Ψ (t, x)) 2 volume ≤
      ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * (K0 * B t * c t) := by
    intro t ht
    obtain ⟨M, hM⟩ := h.bound_Ψ
    refine (eLpNorm_two_le_lintegral_parOp hA h.smooth_Ψ hM h.trace_Ψ ht).trans ?_
    have hNr : ∀ r ∈ Ioo 0 t, eLpNorm (fun x : Plane => parOp A Ψ (r, x)) 2 volume ≤
        (ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal ((t / r) ^ (1 / 100 : ℝ)) *
          ENNReal.ofReal ((t / r) ^ (1 / 1000 : ℝ))) * (Cs 0 * Cw * B t * c t) := by
      intro r hr
      have hr0 : 0 < r := hr.1
      have hrS : r ∈ Ioo 0 S := ⟨hr0, hr.2.trans ht.2⟩
      have e1 : (fun x : Plane => parOp A Ψ (r, x)) =
          fun x => iterCovD A ex [] (schrSource lam A φ E) (r, x) :=
        funext fun x => h.eq_Ψ (r, x) ⟨hrS, mem_univ x⟩
      rw [e1]
      have h1 := hCs 0 S X A φ E Ψ c r hS0 h hc hrS
      refine (eLpNorm_le_of_parNorm_le (e := 1 / 2) hr0 h1 [] rfl (by simp)).trans ?_
      have hBr : B r ≤ Cw * ENNReal.ofReal ((t / r) ^ (1 / 100 : ℝ)) * B t :=
        hCw S X A φ r t h.ext hr0 hr.2.le ht.2.le
      have hcr : c r ≤ ENNReal.ofReal ((t / r) ^ (1 / 1000 : ℝ)) * c t := by
        refine (hc.slow r ⟨hr0, hrS.2.le⟩ t ⟨ht.1, ht.2.le⟩).trans
          (mul_le_mul' (le_of_eq (congrArg _ (max_eq_left ?_))) le_rfl)
        exact Real.rpow_le_rpow (div_pos hr0 ht.1).le
          (((div_le_one ht.1).2 hr.2.le).trans ((one_le_div hr0).2 hr.2.le)) (by norm_num)
      refine (mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl hBr) hcr)).trans_eq ?_
      ring
    refine (setLIntegral_mono' measurableSet_Ioo hNr).trans ?_
    have hm : Measurable fun r : ℝ => ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) *
        ENNReal.ofReal ((t / r) ^ (1 / 100 : ℝ)) *
          ENNReal.ofReal ((t / r) ^ (1 / 1000 : ℝ)) := by
      fun_prop
    rw [lintegral_mul_const _ hm]
    refine (mul_le_mul' (lintegral_weight_le ht.1) le_rfl).trans_eq ?_
    rw [hK0]
    push_cast
    ring
  -- the scales comparable to `s`
  have hcmp : ∀ r ∈ Icc (s / 2) s, B r * c r ≤ Kb * (B s * c s) := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le (half_pos hs0) hr.1
    have h1 : B r ≤ Cw * ENNReal.ofReal ((s / r) ^ (1 / 100 : ℝ)) * B s :=
      hCw S X A φ r s h.ext hr0 hr.2 hs.2.le
    have h2 : ENNReal.ofReal ((s / r) ^ (1 / 100 : ℝ)) ≤
        (((2 : ℝ) ^ (1 / 100 : ℝ)).toNNReal : ℝ≥0∞) := by
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (div_pos hs0 hr0).le ?_ (by norm_num))
      rw [div_le_iff₀ hr0]
      linarith [hr.1]
    have h3 : c r ≤ 2 * c s :=
      hc.le_two_mul hs0 (le_trans (by linarith) hr.1) hr.2 hs.2.le
    refine (mul_le_mul' (h1.trans (mul_le_mul' (mul_le_mul' le_rfl h2) le_rfl)) h3).trans_eq ?_
    rw [hKb]
    push_cast
    ring
  have hIcc : Icc (s / 2) s ⊆ Ioo 0 S := fun r hr =>
    ⟨lt_of_lt_of_le (half_pos hs0) hr.1, hr.2.trans_lt hs.2⟩
  -- the source terms
  have hsrc : ∀ m ∈ Finset.range (n + 1),
      scaleNorm (Icc (s / 2) s) 2 (parNorm A (1 + -(1 / 2)) m 2 (schrSource lam A φ E)) ≤
        (Cs m * Kb : ℝ≥0) * (B s * c s) := by
    intro m _
    rw [show (1 : ℝ) + -(1 / 2) = 1 / 2 by norm_num]
    refine scaleNorm_two_Icc_half_le hs0 ((aemeasurable_parNorm hA hN _ _ _).mono_measure
      (Measure.restrict_mono hIcc le_rfl)) fun r hr => ?_
    refine (hCs m S X A φ E Ψ c r hS0 h hc (hIcc hr)).trans ?_
    change (Cs m : ℝ≥0∞) * B r * c r ≤ _
    rw [mul_assoc, ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul' le_rfl (hcmp r hr)
  -- square integrability on the dyadic slab
  have hsub : Ioo (s / 2) s ⊆ Ioo 0 S := fun r hr =>
    hIcc (Ioo_subset_Icc_self hr)
  have hmem : MemLp Ψ 2 (volume.restrict (Ioo (s / 2) s ×ˢ univ)) := by
    have hsub' : Ioo (s / 2) s ×ˢ (univ : Set Plane) ⊆ slab S := prod_mono hsub Subset.rfl
    have hm : AEStronglyMeasurable Ψ (volume.restrict (Ioo (s / 2) s ×ˢ univ)) :=
      (h.smooth_Ψ.continuousOn.mono hsub').aestronglyMeasurable
        (measurableSet_Ioo.prod MeasurableSet.univ)
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    rw [volume_restrict_prod_univ] at hm ⊢
    rw [lintegral_prod _ (hm.eNorm.pow_const 2)]
    set Y : ℝ≥0∞ := ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * (K0 * (Kb * (B s * c s))) with hY
    have hYt : Y ≠ ⊤ := by
      have hDt : D ≠ ⊤ := X.dNorm_ne_top
      have hsI : s ∈ Ioc 0 S := ⟨hs0, hs.2.le⟩
      have hBt : B s ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top
        (h.ext.eLpNorm_scalar_top_ne_top hlam hsI) hDt, ENNReal.ofReal_ne_top⟩
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top hBt (hc.finite s hsI))))
    refine (setLIntegral_mono' (μ := volume) measurableSet_Ioo (g := fun _ => Y ^ 2)
      fun r hr => ?_).trans_lt ?_
    · have hsl : AEStronglyMeasurable (fun x : Plane => Ψ (r, x)) volume :=
        (contDiff_slice h.smooth_Ψ (hsub hr)).continuous.aestronglyMeasurable
      have h1 : eLpNorm (fun x : Plane => Ψ (r, x)) 2 volume ≤ Y := by
        refine (h0 r (hsub hr)).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow (hsub hr).1.le hr.2.le (by norm_num))) ?_)
        rw [mul_assoc]
        exact mul_le_mul' le_rfl (hcmp r (Ioo_subset_Icc_self hr))
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hsl] at h1
      simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at h1
      have h2 := pow_le_pow_left' h1 2
      rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one] at h2
    · rw [setLIntegral_const, Real.volume_Ioo]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top hYt.lt_top) ENNReal.ofReal_lt_top
  -- smoothing on the dyadic interval
  have hF : eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) := (h.ext.basic hlam).2.2.1
  refine (hCp S A X.F Ψ (schrSource lam A φ E) s hf.ym hf.mag hF h.smooth_Ψ h.eq_Ψ hs
    hmem).trans ?_
  have hinit : ENNReal.ofReal (s ^ (-(1 / 2) : ℝ)) *
      eLpNorm (fun x : Plane => Ψ (s / 2, x)) 2 volume ≤ (K0 * Kb : ℝ≥0) * (B s * c s) := by
    have hhalf : s / 2 ∈ Icc (s / 2) s := ⟨le_rfl, half_le_self hs0.le⟩
    have hP : ENNReal.ofReal (s ^ (-(1 / 2) : ℝ)) *
        ENNReal.ofReal ((s / 2) ^ (1 / 2 : ℝ)) ≤ 1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _), ENNReal.ofReal_le_one]
      refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (half_pos hs0).le
        (half_le_self hs0.le) (by norm_num : (0 : ℝ) ≤ 1 / 2))
        (Real.rpow_nonneg hs0.le _)).trans_eq ?_
      rw [← Real.rpow_add hs0, neg_add_cancel, Real.rpow_zero]
    refine (mul_le_mul' le_rfl (h0 (s / 2) (hIcc hhalf))).trans ?_
    rw [← mul_assoc]
    refine (mul_le_mul' hP le_rfl).trans ?_
    rw [one_mul, ENNReal.coe_mul K0 Kb, mul_assoc (K0 : ℝ≥0∞), mul_assoc (K0 : ℝ≥0∞)]
    exact mul_le_mul' le_rfl (hcmp _ hhalf)
  refine (mul_le_mul' le_rfl (add_le_add hinit (Finset.sum_le_sum hsrc))).trans_eq ?_
  rw [← Finset.sum_mul]
  push_cast
  ring

end Magnetic
