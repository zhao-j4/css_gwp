module

public import css_gwp.Caloric.DyadicSmoothing.Envelope
public import css_gwp.Magnetic.ParabolicSmoothing
public import css_gwp.Magnetic.Parabolic.Translate
public import css_gwp.Magnetic.Parabolic.Commuted
public import css_gwp.Magnetic.Parabolic.Words
public import css_gwp.Magnetic.YangMillsHeatFlow
import Mathlib.Data.Set.Finite.List

/-!
# Dyadic smoothing: the sources of the commuted equation

Scale invariant bounds, in terms of a frequency envelope `c`, for the magnetic field, for the
products `∂_a F₁₂ 𝐃_b φ`, and for `(𝐃_s - 𝐃^ℓ 𝐃_ℓ) 𝐃_J φ`. No smallness is used.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

open HigherEnergyAux

namespace DyadicAux

/-- `t^α` in `[0, ∞]`. -/
noncomputable abbrev P (t α : ℝ) : ℝ≥0∞ := ENNReal.ofReal (t ^ α)

/-- The data of the dyadic smoothing estimate: an extension to `[0, S]`, which extends to a longer
interval `[0, S']`, and an envelope on `(0, S]`. -/
structure Setup (lam S S' : ℝ) (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) (c : ℝ → ℝ≥0∞) :
    Prop where
  lam_pos : 0 < lam
  ext : IsSmoothExt lam S X A φ
  ext' : IsSmoothExt lam S' X A φ
  lt : S < S'
  env : IsEnvelope S c (rootProfile X A φ)

/-- The bounds `‖𝐃^{(m)}φ(t)‖₂ ≤ C t^{-(m-1)/2} c(t)` for `2 ≤ m ≤ M`. -/
@[expose] def Low (S : ℝ) (A : HConn) (φ : HPlane → ℂ) (c : ℝ → ℝ≥0∞) (C : ℝ≥0) (M : ℕ) : Prop :=
  ∀ m : ℕ, 2 ≤ m → m ≤ M → ∀ t ∈ Ioc 0 S,
    wn A φ m t ≤ C * P t (-(((m : ℝ) - 1) / 2)) * c t

theorem P_mul {t : ℝ} (ht : 0 < t) (α β : ℝ) : P t α * P t β = P t (α + β) :=
  ofReal_rpow_mul_rpow ht α β

/-- Powers are comparable on `[t/4, t]`. -/
theorem P_window {r t α : ℝ} (ht : 0 < t) (hr : t / 4 ≤ r) (hrt : r ≤ t) :
    P r α ≤ ((4 : ℝ) ^ |α|).toNNReal * P t α := by
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  change _ ≤ ENNReal.ofReal ((4 : ℝ) ^ |α|) * P t α
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total 0 α with h | h
  · refine (Real.rpow_le_rpow hr0.le hrt h).trans (le_mul_of_one_le_left (by positivity) ?_)
    exact Real.one_le_rpow (by norm_num) (abs_nonneg _)
  · have h1 : r ^ α ≤ (t / 4) ^ α := Real.rpow_le_rpow_of_nonpos (by positivity) hr h
    refine h1.trans (le_of_eq ?_)
    rw [abs_of_nonpos h, Real.div_rpow ht.le (by norm_num), Real.rpow_neg (by norm_num),
      div_eq_inv_mul]

/-- `P r α x ≤ y` gives `x ≤ P t (-α) y` for `r ∈ [t/4, t]`. -/
theorem le_of_P_mul {r t α : ℝ} (ht : 0 < t) (hr : t / 4 ≤ r) (hrt : r ≤ t) {x y : ℝ≥0∞}
    (h : P r α * x ≤ y) : x ≤ ((4 : ℝ) ^ |(-α)|).toNNReal * P t (-α) * y := by
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  exact (le_ofReal_rpow_mul hr0 h).trans (mul_le_mul_left (P_window ht hr hrt) _)

/-- `wn` is a weighted norm with vanishing weight. -/
theorem wn_eq_parNorm (A : HConn) (φ : HPlane → ℂ) (m : ℕ) :
    wn A φ m = parNorm A (-((m : ℝ) / 2)) m 2 φ := by
  funext s
  rw [wn, parNorm, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]

theorem Low.at {S : ℝ} {X : FEConfig} {A : HConn} {φ : HPlane → ℂ} {c : ℝ → ℝ≥0∞} {C : ℝ≥0}
    {M : ℕ} (h : Low S A φ c C M) (hc : IsEnvelope S c (rootProfile X A φ)) {m : ℕ} (hm : 2 ≤ m)
    (hmM : m ≤ M) {r t : ℝ} (ht : t ∈ Ioc 0 S) (hr : t / 4 ≤ r) (hrt : r ≤ t) :
    wn A φ m r ≤ (C * ((4 : ℝ) ^ |(-(((m : ℝ) - 1) / 2))|).toNNReal * 2 : ℝ≥0) *
      P t (-(((m : ℝ) - 1) / 2)) * c t := by
  have hr0 : 0 < r := lt_of_lt_of_le (div_pos ht.1 (by norm_num)) hr
  refine (h m hm hmM r ⟨hr0, hrt.trans ht.2⟩).trans ?_
  refine (mul_le_mul' (mul_le_mul' le_rfl (P_window ht.1 hr hrt))
    (hc.le_two_mul ht.1 hr hrt ht.2)).trans_eq ?_
  push_cast
  ring

theorem Low.mono {S : ℝ} {A : HConn} {φ : HPlane → ℂ} {c : ℝ → ℝ≥0∞} {C : ℝ≥0} {M N : ℕ}
    (h : Low S A φ c C M) (hNM : N ≤ M) : Low S A φ c C N :=
  fun m hm hmN => h m hm (hmN.trans hNM)

/-! ### The magnetic field -/

/-- `‖∂_a F₁₂(r)‖_p ≤ C t^{-(1/2 - 1/p + |a|/2)} t^{-1/2}` on `[t/4, t]`. -/
theorem magField_word (m : ℕ) (p : ℝ≥0∞) (hp : 2 ≤ p) : ∃ C : ℝ≥0, ∀ (S : ℝ) (X : FEConfig)
    (A : HConn) (φ : HPlane → ℂ), IsCaloricFlow S X A φ →
    eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) → ∀ a : List (Fin 2),
    a.length = m → ∀ r t : ℝ, r ∈ Ioo 0 S → t ≤ S → t / 4 ≤ r → r ≤ t → 0 < t →
    eLpNorm (fun x => iterCovD 0 ex a (fun z => (magField A z : ℂ)) (r, x)) p volume ≤
      C * P t (-(1 / 2 - (p⁻¹).toReal + (m : ℝ) / 2) + -(1 / 2)) := by
  obtain ⟨C, hC⟩ := magField_smoothing m
  set α : ℝ := 1 / 2 - (p⁻¹).toReal + (m : ℝ) / 2 with hα
  refine ⟨((4 : ℝ) ^ |(-α)|).toNNReal * C, fun S X A φ hf hF a ha r t hr htS h4 hrt ht => ?_⟩
  have h := (le_supNorm (g := parNorm 0 (1 / 2 - (p⁻¹).toReal) m p
    (fun z => (magField A z : ℂ))) hr).trans (hC p S A X.F hp hf.ym hf.mag)
  have hw := eLpNorm_iterCovD_le_parNorm 0 (1 / 2 - (p⁻¹).toReal) p
    (fun z => (magField A z : ℂ)) r a
  rw [ha] at hw
  have hF' : eLpNorm X.F 2 volume ≤ P t (-(1 / 2)) := hF.trans
    (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos ht htS (by norm_num)))
  have h1 := le_of_P_mul ht h4 hrt (hw.trans (h.trans (mul_le_mul' le_rfl hF')))
  refine h1.trans_eq ?_
  rw [← P_mul ht, ENNReal.coe_mul]
  ring

/-- The slice norm of a derivative of the magnetic field, on the plane. -/
theorem eLpNorm_magField_word {T r : ℝ} {A : HConn} (hA : ContDiffOn ℝ ∞ A (slab T))
    (hr : r ∈ Ioo 0 T) (J : List (Fin 2)) (p : ℝ≥0∞) :
    eLpNorm (fun x => iterCovD 0 ex J (fun z => (magField A z : ℂ)) (r, x)) p volume =
      eLpNorm (iterD e J (fun x : Plane => (magField A (r, x) : ℂ))) p volume := by
  have hF : ContDiffOn ℝ ∞ (fun z => (magField A z : ℂ)) (slab T) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_magField (isOpen_slab T) hA)
  congr 1
  funext x
  rw [iterCovD_zero]
  exact iterD_slice hF hr _ x

/-- `‖∇^{(q+1)} F₁₂(r)‖₂ ≤ C t^{-(q+1)/2} c(t)` on `(t/4, t]`, for `q ≥ 1`. -/
theorem magField_high {lam : ℝ} (hlam : 0 < lam) (q : ℕ) (hq : 1 ≤ q) : ∃ C : ℝ≥0,
    ∀ (S S' : ℝ) (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) (c : ℝ → ℝ≥0∞),
    Setup lam S S' X A φ c → ∀ J : List (Fin 2), J.length = q + 1 → ∀ t ∈ Ioc 0 S,
    ∀ r : ℝ, t / 4 ≤ r → r < t →
    eLpNorm (fun x => iterCovD 0 ex J (fun z => (magField A z : ℂ)) (r, x)) 2 volume ≤
      C * P t (-(((q : ℝ) + 1) / 2)) * c t := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  obtain ⟨Cm, hCm⟩ := magField_envelope n
  obtain ⟨Cφ, hCφ⟩ := scalar_weighted_Linfty (γ := 1 / 2) hlam (by norm_num)
  set β : ℝ := -(1 / 2) + ((n + 2 : ℕ) : ℝ) / 2 with hβ
  set Kβ : ℝ≥0 := ((4 : ℝ) ^ |(-β)|).toNNReal with hKβ
  set Kh : ℝ≥0 := ((4 : ℝ) ^ |(-(1 / 2) : ℝ)|).toNNReal with hKh
  refine ⟨Kβ * (Cm * (1 + Kh * Cφ + 2)) * 2, fun S S' X A φ c h J hJ t ht r h4 hrt => ?_⟩
  have ht0 := ht.1
  have hr0 : 0 < r := lt_of_lt_of_le (div_pos ht0 (by norm_num)) h4
  have hrS : r ∈ Ioo 0 S := ⟨hr0, hrt.trans_le ht.2⟩
  have hrS' : r ∈ Ioo 0 S' := ⟨hr0, hrS.2.trans h.lt⟩
  obtain ⟨hS, hS1, -, hD, -⟩ := h.ext.basic h.lam_pos
  have ht1 : t ≤ 1 := ht.2.trans hS1.le
  have hone : (1 : ℝ≥0∞) ≤ P t (-(1 / 2)) :=
    ENNReal.one_le_ofReal.2 (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num))
  have hφ : eLpNorm (fun x : Plane => φ (r, x)) ⊤ volume ≤ (Kh * Cφ : ℝ≥0) * P t (-(1 / 2)) := by
    have h1 := (le_supNorm (g := fun s => P s (1 / 2) *
      eLpNorm (fun x : Plane => φ (s, x)) ⊤ volume) hrS).trans
      (hCφ (1 / 2) S X A φ le_rfl hS h.ext.mem h.ext.toFlow)
    rw [sub_self, Real.rpow_zero, ENNReal.ofReal_one, mul_one] at h1
    refine (le_of_P_mul ht0 h4 hrt.le h1).trans_eq ?_
    rw [← hKh, ENNReal.coe_mul]
    ring
  have hD' : ∑ j, eLpNorm (X.Dφ j) 2 volume ≤ 2 * P t (-(1 / 2)) := by
    refine hD.trans ?_
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    exact mul_le_mul' le_rfl
      (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos ht0 ht.2 (by norm_num)))
  have hm := hCm lam S X A φ c r h.lam_pos h.ext h.env ⟨hr0, hrS.2.le⟩
  have hsum : eLpNorm (fun x => iterCovD 0 ex J (fun z => (magField A z : ℂ)) (r, x)) 2 volume ≤
      ∑ K : Fin (n + 2) → Fin 2, eLpNorm (iterD e (List.ofFn K)
        (fun x : Plane => (magField A (r, x) : ℂ))) 2 volume := by
    rw [eLpNorm_magField_word h.ext'.toFlow.ym.smooth hrS']
    exact HigherEnergyAux.le_sum_word (fun K => eLpNorm (iterD e K
      (fun x : Plane => (magField A (r, x) : ℂ))) 2 volume) (by omega)
  have hpar : P r β * eLpNorm
        (fun x => iterCovD 0 ex J (fun z => (magField A z : ℂ)) (r, x)) 2 volume ≤
      (Cm * (1 + Kh * Cφ + 2) : ℝ≥0) * P t (-(1 / 2)) * (2 * c t) := by
    refine (mul_le_mul' le_rfl hsum).trans ?_
    rw [← parNorm_magField_eq_sum h.ext'.toFlow.ym.smooth hrS' (-(1 / 2)) (n + 2) 2]
    refine hm.trans (mul_le_mul' ?_ (h.env.le_two_mul ht0 h4 hrt.le ht.2))
    rw [ENNReal.coe_mul, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    refine (add_le_add (add_le_add hone hφ) hD').trans_eq ?_
    push_cast
    ring
  refine (le_of_P_mul ht0 h4 hrt.le hpar).trans_eq ?_
  have hexp : P t (-β) * P t (-(1 / 2)) = P t (-(((n + 1 : ℕ) : ℝ) + 1) / 2) := by
    rw [P_mul ht0]
    refine congrArg (P t) ?_
    rw [hβ]; push_cast; ring
  rw [neg_div] at hexp
  rw [← hKβ, ← hexp]
  push_cast
  ring

/-! ### The products `∂_a F₁₂ 𝐃_b φ` -/

/-- Hölder `L^∞ × L²`. -/
theorem eLpNorm_mul_le_top {f g : Plane → ℂ} (hf : Continuous f) :
    eLpNorm (fun x => f x * g x) 2 volume ≤ eLpNorm f ⊤ volume * eLpNorm g 2 volume := by
  by_cases hg : AEStronglyMeasurable g volume
  · exact eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm (φ := f) (f := g) 2 hf.aestronglyMeasurable
  · rw [eLpNorm_of_not_aestronglyMeasurable hg]
    by_cases h0 : eLpNorm f ⊤ volume = 0
    · have : (fun x => f x * g x) =ᵐ[volume] 0 := by
        have h1 := (eLpNorm_eq_zero_iff ENNReal.top_ne_zero).1 h0
        filter_upwards [h1] with x hx
        simp [show f x = 0 from hx]
      rw [eLpNorm_congr_ae this]
      simp
    · rw [ENNReal.mul_top h0]
      exact le_top

/-- The bound of one product `∂_a F₁₂ 𝐃_b φ` with `|a| + |b| = M` and `b` nonempty. -/
theorem term_bound {lam : ℝ} (hlam : 0 < lam) (C0 : ℝ≥0) (a b : List (Fin 2)) (M : ℕ)
    (hM : a.length + b.length = M) (hM2 : 2 ≤ M) (hb : b ≠ []) : ∃ K : ℝ≥0,
    ∀ (S S' : ℝ) (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) (c : ℝ → ℝ≥0∞),
    Setup lam S S' X A φ c → Low S A φ c C0 (max (M - 1) 2) → ∀ t ∈ Ioc 0 S, ∀ r : ℝ, t / 4 ≤ r → r < t →
    eLpNorm (fun x => iterCovD 0 ex a (fun z => (magField A z : ℂ)) (r, x) *
        iterCovD A ex b φ (r, x)) 2 volume ≤
      K * (P t (-(((M : ℝ) + 1) / 2)) * c t + P t (-1) * wn A φ M r) := by
  have hb1 : 1 ≤ b.length := List.length_pos_iff.2 hb
  obtain ⟨Ct, hCt⟩ := magField_word a.length ⊤ le_top
  obtain ⟨C2, hC2⟩ := magField_word a.length 2 le_rfl
  obtain ⟨CI, hCI⟩ := exists_eLpNorm_four_le
  obtain ⟨CD, hCD⟩ := covD_slice_le 2 le_rfl
  have hsmooth : ∀ (S' : ℝ) (X : FEConfig) (A : HConn) (φ : HPlane → ℂ), IsCaloricFlow S' X A φ →
      ContDiffOn ℝ ∞ (iterCovD 0 ex a (fun z => (magField A z : ℂ))) (slab S') := by
    intro S' X A φ hf
    exact contDiffOn_iterCovD (isOpen_slab S') contDiffOn_const
      (Complex.ofRealCLM.contDiff.comp_contDiffOn
        (contDiffOn_magField (isOpen_slab S') hf.ym.smooth)) ex a
  have hcont : ∀ (S' : ℝ) (X : FEConfig) (A : HConn) (φ : HPlane → ℂ), IsCaloricFlow S' X A φ →
      ∀ r ∈ Ioo 0 S', Continuous (fun x => iterCovD 0 ex a (fun z => (magField A z : ℂ)) (r, x)) ∧
      Continuous (fun x : Plane => iterCovD A ex b φ (r, x)) := by
    intro S' X A φ hf r hr
    exact ⟨continuous_slice_of_continuousOn_slab (hsmooth S' X A φ hf).continuousOn hr,
      continuous_slice_of_continuousOn_slab
        (contDiffOn_iterCovD (isOpen_slab S') hf.ym.smooth hf.smooth ex b).continuousOn hr⟩
  -- the three cases
  by_cases ha : a = []
  · refine ⟨Ct, fun S S' X A φ c h _ t ht r h4 hrt => ?_⟩
    have ht0 := ht.1
    have hr0 : 0 < r := lt_of_lt_of_le (div_pos ht0 (by norm_num)) h4
    have hrS' : r ∈ Ioo 0 S' := ⟨hr0, (hrt.trans_le ht.2).trans h.lt⟩
    have hf := h.ext'.toFlow
    have h1 := hCt S' X A φ hf (h.ext'.basic h.lam_pos).2.2.1 a rfl r t hrS'
      (ht.2.trans h.lt.le) h4 hrt.le ht0
    have he : (-(1 / 2 - ((⊤ : ℝ≥0∞)⁻¹).toReal + (a.length : ℝ) / 2) + -(1 / 2) : ℝ) = -1 := by
      rw [ha]; norm_num
    rw [he] at h1
    have hbM : b.length = M := by simpa [ha] using hM
    refine (eLpNorm_mul_le_top (hcont S' X A φ hf r hrS').1).trans ?_
    refine (mul_le_mul' h1 (le_wn (A := A) (φ := φ) (s := r) hbM)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul' le_rfl le_add_self
  by_cases hb2 : 2 ≤ b.length
  · have ha1 : 1 ≤ a.length := List.length_pos_iff.2 ha
    refine ⟨Ct * (C0 * ((4 : ℝ) ^ |(-(((b.length : ℝ) - 1) / 2))|).toNNReal * 2),
      fun S S' X A φ c h hlow t ht r h4 hrt => ?_⟩
    have ht0 := ht.1
    have hr0 : 0 < r := lt_of_lt_of_le (div_pos ht0 (by norm_num)) h4
    have hrS' : r ∈ Ioo 0 S' := ⟨hr0, (hrt.trans_le ht.2).trans h.lt⟩
    have hf := h.ext'.toFlow
    have h1 := hCt S' X A φ hf (h.ext'.basic h.lam_pos).2.2.1 a rfl r t hrS'
      (ht.2.trans h.lt.le) h4 hrt.le ht0
    have h2 := (le_wn (A := A) (φ := φ) (s := r) (L := b) rfl).trans
      (hlow.at h.env hb2 (le_max_of_le_left (by omega)) ht h4 hrt.le)
    refine (eLpNorm_mul_le_top (hcont S' X A φ hf r hrS').1).trans ?_
    refine (mul_le_mul' h1 h2).trans ?_
    have hexp : P t (-(1 / 2 - ((⊤ : ℝ≥0∞)⁻¹).toReal + (a.length : ℝ) / 2) + -(1 / 2)) *
        P t (-(((b.length : ℝ) - 1) / 2)) = P t (-(((M : ℝ) + 1) / 2)) := by
      rw [P_mul ht0]
      refine congrArg (P t) ?_
      rw [← hM]; push_cast; simp; ring
    refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl le_self_add)
    rw [← hexp, ENNReal.coe_mul Ct]
    ring
  -- `|b| = 1`: Gagliardo–Nirenberg
  obtain ⟨j, rfl⟩ : ∃ j, b = [j] := List.length_eq_one_iff.1 (by omega)
  have ha1 : 1 ≤ a.length := by
    simp only [List.length_singleton] at hM
    omega
  obtain ⟨Ch, hCh⟩ := magField_high hlam a.length ha1
  set Kw : ℝ≥0 := ((4 : ℝ) ^ |(-(((2 : ℕ) : ℝ) - 1) / 2 : ℝ)|).toNNReal with hKw
  set K1 : ℝ≥0 := CI * C2 * (2 * Ch) with hK1
  set K2 : ℝ≥0 := CI * (2 * CD) * (2 * (C0 * ((4 : ℝ) ^ |(-((((2 : ℕ) : ℝ) - 1) / 2))|).toNNReal
    * 2)) with hK2
  refine ⟨NNReal.sqrt K1 * NNReal.sqrt K2, fun S S' X A φ c h hlow t ht r h4 hrt => ?_⟩
  have ht0 := ht.1
  have hr0 : 0 < r := lt_of_lt_of_le (div_pos ht0 (by norm_num)) h4
  have hrS' : r ∈ Ioo 0 S' := ⟨hr0, (hrt.trans_le ht.2).trans h.lt⟩
  have hf := h.ext'.toFlow
  have hF := (h.ext'.basic h.lam_pos).2.2.1
  have hct : c t ≠ ⊤ := h.env.finite t ht
  set q := a.length with hq
  have hqM : q + 1 = M := by simpa [hq] using hM
  set u : ℝ≥0∞ := C2 * P t (-(((q : ℝ) + 1) / 2)) with hu
  set v : ℝ≥0∞ := 2 * (Ch * P t (-(((q : ℝ) + 1) / 2)) * c t) with hv
  set g : ℝ≥0∞ := 2 * CD * P t (-(1 / 2)) with hg
  set w : ℝ≥0∞ := 2 * ((C0 * ((4 : ℝ) ^ |(-((((2 : ℕ) : ℝ) - 1) / 2))|).toNNReal * 2 : ℝ≥0) *
    P t (-((((2 : ℕ) : ℝ) - 1) / 2)) * c t) with hw
  have hu' : u ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hv' : v ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hct)
  have hg' : g ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    ENNReal.coe_ne_top) ENNReal.ofReal_ne_top
  have hw' : w ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hct)
  have h2sum : ∀ {x : ℝ≥0∞} (f : Fin 2 → ℝ≥0∞), (∀ k, f k ≤ x) → ∀ k, f k ≤ 2 * x :=
    fun f hfx k => (hfx k).trans (le_mul_of_one_le_left' one_le_two)
  have hFu : eLpNorm (fun x => iterCovD 0 ex a (fun z => (magField A z : ℂ)) (r, x)) 2 volume
      ≤ u := by
    refine (hC2 S' X A φ hf hF a rfl r t hrS' (ht.2.trans h.lt.le) h4 hrt.le ht0).trans_eq ?_
    rw [hu]
    refine congrArg (fun x => (C2 : ℝ≥0∞) * P t x) ?_
    simp
    ring
  have hFv : ∀ k, eLpNorm (fun x => covD 0 (ex k)
      (iterCovD 0 ex a (fun z => (magField A z : ℂ))) (r, x)) 2 volume ≤ v :=
    h2sum _ fun k => hCh S S' X A φ c h (k :: a) (by simp [hq]) t ht r h4 hrt
  have hL4F := hCI S' 0 _ r u v contDiffOn_const (hsmooth S' X A φ hf) hrS' hu' hv' hFu hFv
  have hDg : eLpNorm (fun x : Plane => covD A (ex j) φ (r, x)) 2 volume ≤ g := by
    have h1 := hCD S' X A φ (h.ext'.basic h.lam_pos).1 hf hF r hrS' j
    rw [show (-(-((2 : ℝ≥0∞)⁻¹).toReal + 1 / 2) : ℝ) = 0 by simp, Real.rpow_zero,
      ENNReal.ofReal_one, one_mul] at h1
    refine h1.trans ?_
    have hD := (h.ext.basic h.lam_pos).2.2.2.1
    have hD' : ∑ i, eLpNorm (X.Dφ i) 2 volume ≤ 2 * P t (-(1 / 2)) := by
      refine hD.trans ?_
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      exact mul_le_mul' le_rfl
        (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos ht0 ht.2 (by norm_num)))
    refine (mul_le_mul' le_rfl hD').trans_eq ?_
    rw [hg]; ring
  have hDw : ∀ k, eLpNorm (fun x : Plane => covD A (ex k) (covD A (ex j) φ) (r, x)) 2 volume
      ≤ w :=
    h2sum _ fun k => (le_wn (A := A) (φ := φ) (s := r) (L := [k, j]) (m := 2) rfl).trans
      (hlow.at h.env le_rfl (le_max_right _ _) ht h4 hrt.le)
  have hL4D := hCI S' A _ r g w hf.ym.smooth (contDiffOn_covD_flow hf j) hrS' hg' hw' hDg hDw
  refine (eLpNorm_mul_le_four (hcont S' X A φ hf r hrS').1
    (hcont S' X A φ hf r hrS').2).trans ?_
  refine (mul_le_mul' hL4F hL4D).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl le_self_add)
  have e1 : (CI : ℝ≥0∞) * (u * v) = K1 * (P t (-((q : ℝ) + 1)) * c t) := by
    have : P t (-((q : ℝ) + 1)) = P t (-(((q : ℝ) + 1) / 2)) * P t (-(((q : ℝ) + 1) / 2)) := by
      rw [P_mul ht0]; refine congrArg (P t) ?_; ring
    rw [this, hu, hv, hK1]
    push_cast
    ring
  have e2 : (CI : ℝ≥0∞) * (g * w) = K2 * (P t (-1) * c t) := by
    have : P t (-1) = P t (-(1 / 2)) * P t (-((((2 : ℕ) : ℝ) - 1) / 2)) := by
      rw [P_mul ht0]; refine congrArg (P t) ?_; push_cast; ring
    rw [this, hg, hw, hK2]
    push_cast
    ring
  have e3 : P t (-((q : ℝ) + 1)) * P t (-1) = P t (-(((M : ℝ) + 1) / 2)) ^ 2 := by
    rw [sq, P_mul ht0, P_mul ht0]
    refine congrArg (P t) ?_
    rw [← hqM]; push_cast; ring
  have hroot : ∀ x : ℝ≥0∞, (x ^ 2) ^ (1 / 2 : ℝ) = x := by
    intro x
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hsq : ∀ x : ℝ≥0, (x : ℝ≥0∞) ^ (1 / 2 : ℝ) = (NNReal.sqrt x : ℝ≥0∞) := by
    intro x
    rw [NNReal.sqrt_eq_rpow, ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), e1, e2,
    show (K1 : ℝ≥0∞) * (P t (-((q : ℝ) + 1)) * c t) * (K2 * (P t (-1) * c t)) =
      (K1 * K2 : ℝ≥0) * (P t (-((q : ℝ) + 1)) * P t (-1) * c t ^ 2) by push_cast; ring,
    e3, ← mul_pow, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), hroot, hsq,
    NNReal.sqrt_mul]

/-! ### The commuted equation -/

/-- `‖(𝐃_s - 𝐃^ℓ𝐃_ℓ) 𝐃_J φ(r)‖₂` for `|J| = M ≥ 2`. -/
theorem source_zero {lam : ℝ} (hlam : 0 < lam) (C0 : ℝ≥0) (J : List (Fin 2)) (M : ℕ)
    (hJ : J.length = M) (hM2 : 2 ≤ M) : ∃ K : ℝ≥0,
    ∀ (S S' : ℝ) (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) (c : ℝ → ℝ≥0∞),
    Setup lam S S' X A φ c → Low S A φ c C0 (max (M - 1) 2) → ∀ t ∈ Ioc 0 S, ∀ r : ℝ, t / 4 ≤ r → r < t →
    eLpNorm (fun x => parOp A (iterCovD A ex J φ) (r, x)) 2 volume ≤
      K * (P t (-(((M : ℝ) + 1) / 2)) * c t + P t (-1) * wn A φ M r) := by
  obtain ⟨co, hco, heq⟩ := parOp_iterCovD J
  set T : Finset (List (Fin 2) × List (Fin 2)) :=
    (List.finite_length_le (Fin 2) M).toFinset ×ˢ (List.finite_length_le (Fin 2) M).toFinset
    with hTdef
  have key : ∀ ab : List (Fin 2) × List (Fin 2), ∃ K : ℝ≥0, co ab.1 ab.2 ≠ 0 →
      ∀ (S S' : ℝ) (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) (c : ℝ → ℝ≥0∞),
      Setup lam S S' X A φ c → Low S A φ c C0 (max (M - 1) 2) → ∀ t ∈ Ioc 0 S, ∀ r : ℝ, t / 4 ≤ r →
      r < t → eLpNorm (fun x => iterCovD 0 ex ab.1 (fun z => (magField A z : ℂ)) (r, x) *
          iterCovD A ex ab.2 φ (r, x)) 2 volume ≤
        K * (P t (-(((M : ℝ) + 1) / 2)) * c t + P t (-1) * wn A φ M r) := by
    intro ab
    by_cases h0 : co ab.1 ab.2 = 0
    · exact ⟨0, fun h => absurd h0 h⟩
    have h := hco ab.1 ab.2 h0
    obtain ⟨K, hK⟩ := term_bound hlam C0 ab.1 ab.2 M (h.1.trans hJ) hM2 h.2
    exact ⟨K, fun _ => hK⟩
  choose K hK using key
  refine ⟨∑ ab ∈ T, ‖co ab.1 ab.2‖₊ * K ab, fun S S' X A φ c h hlow t ht r h4 hrt => ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le (div_pos ht.1 (by norm_num)) h4
  have hrS' : r ∈ Ioo 0 S' := ⟨hr0, (hrt.trans_le ht.2).trans h.lt⟩
  have hf := h.ext'.toFlow
  set f : List (Fin 2) × List (Fin 2) → Plane → ℂ := fun ab x => co ab.1 ab.2 *
    (iterCovD 0 ex ab.1 (fun z => (magField A z : ℂ)) (r, x) * iterCovD A ex ab.2 φ (r, x))
    with hfdef
  have hFc : ContDiffOn ℝ ∞ (fun z => (magField A z : ℂ)) (slab S') :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (contDiffOn_magField (isOpen_slab S') hf.ym.smooth)
  have hsum : (fun x : Plane => parOp A (iterCovD A ex J φ) (r, x)) = ∑ ab ∈ T, f ab := by
    funext x
    have h1 := heq S' A φ (fun _ => 0) hf.ym hf.smooth hf.eq (r, x) (mem_slab.2 hrS')
    have h0 : iterCovD A ex J (fun _ => (0 : ℂ)) (r, x) = 0 := by
      have : ∀ L : List (Fin 2), iterCovD A ex L (fun _ => (0 : ℂ)) = fun _ => 0 := by
        intro L
        induction L with
        | nil => rfl
        | cons j L ih =>
          rw [iterCovD_cons, ih]
          funext z
          simp [covD_apply]
      rw [this]
    rw [h1, h0, add_zero, Finset.sum_apply, finsum_eq_sum_of_support_subset]
    · refine Finset.sum_congr rfl fun ab _ => ?_
      rw [hfdef]
      dsimp only
      rw [mul_assoc, iterCovD_zero, iterD_ofReal (isOpen_slab S')
        (contDiffOn_magField (isOpen_slab S') hf.ym.smooth) ex ab.1 (mem_slab.2 hrS')]
    · intro ab hab
      have h2 := hco ab.1 ab.2 (left_ne_zero_of_mul (left_ne_zero_of_mul hab))
      simp only [hTdef, Finset.coe_product, Set.Finite.coe_toFinset, Set.mem_prod,
        Set.mem_ofPred_eq]
      omega
  rw [hsum]
  refine (eLpNorm_sum_le one_le_two).trans ?_
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun ab _ => ?_
  by_cases h0 : co ab.1 ab.2 = 0
  · have : f ab = 0 := by
      funext x
      simp [hfdef, h0]
    simp [this]
  have he : eLpNorm (f ab) 2 volume = ‖co ab.1 ab.2‖ₑ * eLpNorm (fun x =>
      iterCovD 0 ex ab.1 (fun z => (magField A z : ℂ)) (r, x) *
        iterCovD A ex ab.2 φ (r, x)) 2 volume :=
    eLpNorm_const_smul (co ab.1 ab.2) (fun x : Plane =>
      iterCovD 0 ex ab.1 (fun z => (magField A z : ℂ)) (r, x) *
        iterCovD A ex ab.2 φ (r, x)) 2 volume
  rw [he, ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul' (le_of_eq (by rw [eNorm_eq_nnNorm]))
    (hK ab h0 S S' X A φ c h hlow t ht r h4 hrt)

/-- `‖𝐃 (𝐃_s - 𝐃^ℓ𝐃_ℓ) 𝐃_J φ(r)‖₂` for `|J| = k ≥ 2`. -/
theorem source_one {lam : ℝ} (hlam : 0 < lam) (C0 : ℝ≥0) (J : List (Fin 2)) (k : ℕ)
    (hJ : J.length = k) (hk : 2 ≤ k) : ∃ K : ℝ≥0,
    ∀ (S S' : ℝ) (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) (c : ℝ → ℝ≥0∞),
    Setup lam S S' X A φ c → Low S A φ c C0 k → ∀ t ∈ Ioc 0 S, ∀ r : ℝ, t / 4 ≤ r → r < t →
    ∑ j, eLpNorm (fun x => covD A (ex j) (parOp A (iterCovD A ex J φ)) (r, x)) 2 volume ≤
      K * (P t (-(((k : ℝ) + 2) / 2)) * c t + P t (-1) * wn A φ (k + 1) r) := by
  have h1 := fun j : Fin 2 => source_zero hlam C0 (j :: J) (k + 1) (by simp [hJ]) (by omega)
  choose K1 hK1 using h1
  obtain ⟨Ct, hCt⟩ := magField_word 0 ⊤ le_top
  refine ⟨∑ j, (K1 j + 4 * Ct), fun S S' X A φ c h hlow t ht r h4 hrt => ?_⟩
  have ht0 := ht.1
  have hr0 : 0 < r := lt_of_lt_of_le (div_pos ht0 (by norm_num)) h4
  have hrS' : r ∈ Ioo 0 S' := ⟨hr0, (hrt.trans_le ht.2).trans h.lt⟩
  have hf := h.ext'.toFlow
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  set Y : ℝ≥0∞ := P t (-(((k : ℝ) + 2) / 2)) * c t + P t (-1) * wn A φ (k + 1) r with hY
  set U := iterCovD A ex J φ with hU
  have hUs : ContDiffOn ℝ ∞ U (slab S') :=
    contDiffOn_iterCovD (isOpen_slab S') hf.ym.smooth hf.smooth ex J
  have hFt : eLpNorm (fun x => (magField A (r, x) : ℂ)) ⊤ volume ≤ Ct * P t (-1) := by
    have h2 := hCt S' X A φ hf (h.ext'.basic h.lam_pos).2.2.1 [] rfl r t hrS'
      (ht.2.trans h.lt.le) h4 hrt.le ht0
    have he : (-(1 / 2 - ((⊤ : ℝ≥0∞)⁻¹).toReal + ((0 : ℕ) : ℝ) / 2) + -(1 / 2) : ℝ) = -1 := by
      norm_num
    rw [he] at h2
    exact h2
  have hFc : Continuous fun x : Plane => (magField A (r, x) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_slice_of_continuousOn_slab
      (contDiffOn_magField (isOpen_slab S') hf.ym.smooth).continuousOn hrS')
  have hVc : ∀ l, Continuous fun x : Plane => covD A (ex l) U (r, x) := fun l =>
    continuous_slice_of_continuousOn_slab
      (contDiffOn_iterCovD (isOpen_slab S') hf.ym.smooth hf.smooth ex (l :: J)).continuousOn hrS'
  set f : Fin 2 → Plane → ℂ := fun l x =>
    (curv A (ex j) (ex l) (r, x) : ℂ) * covD A (ex l) U (r, x) with hfdef
  have hcurv : ∀ (l : Fin 2) (z : HPlane), ‖(curv A (ex j) (ex l) z : ℂ)‖ ≤
      ‖(magField A z : ℂ)‖ := by
    intro l z
    rw [Complex.norm_real, Complex.norm_real]
    fin_cases j <;> fin_cases l <;>
      simp [magField, curv, abs_sub_comm]
  have hfl : ∀ l, eLpNorm (f l) 2 volume ≤ Ct * P t (-1) * wn A φ (k + 1) r := by
    intro l
    have h2 : eLpNorm (f l) 2 volume ≤ eLpNorm (fun x => (magField A (r, x) : ℂ) *
        covD A (ex l) U (r, x)) 2 volume := by
      refine eLpNorm_mono_ae ?_ (Eventually.of_forall fun x => ?_)
      · refine (Continuous.mul (Complex.continuous_ofReal.comp
          (continuous_slice_of_continuousOn_slab ?_ hrS')) (hVc l)).aestronglyMeasurable
        exact (contDiffOn_curv (isOpen_slab S') hf.ym.smooth (ex j) (ex l)).continuousOn
      · simp only [hfdef, norm_mul]
        exact mul_le_mul_of_nonneg_right (hcurv l (r, x)) (norm_nonneg _)
    refine h2.trans ((eLpNorm_mul_le_top hFc).trans (mul_le_mul' hFt ?_))
    exact le_wn (A := A) (φ := φ) (s := r) (L := l :: J) (by simp [hJ])
  have hsum : (fun x : Plane => covD A (ex j) (parOp A U) (r, x)) =
      (fun x => parOp A (iterCovD A ex (j :: J) φ) (r, x)) + (2 * Complex.I) • ∑ l, f l := by
    funext x
    have h2 := parOp_commutator hf.ym hUs (mem_slab.2 hrS' : (r, x) ∈ slab S') j
    rw [sub_eq_iff_eq_add'] at h2
    rw [h2]
    simp [hfdef, iterCovD_cons, ← hU, mul_add]
  rw [hsum]
  refine (eLpNorm_add_le one_le_two).trans ?_
  rw [ENNReal.coe_add, add_mul]
  refine add_le_add (hK1 j S S' X A φ c h (hlow.mono (by omega)) t ht r h4 hrt |>.trans_eq ?_) ?_
  · rw [hY]
    refine congrArg (fun x => _ * (P t x * _ + _)) ?_
    push_cast
    ring
  rw [eLpNorm_const_smul]
  have h2I : ‖(2 * Complex.I : ℂ)‖ₑ = 2 := by
    rw [← ofReal_norm]
    simp
  rw [h2I]
  refine (mul_le_mul' le_rfl ((eLpNorm_sum_le one_le_two).trans
    (Finset.sum_le_sum fun l _ => hfl l))).trans ?_
  rw [Fin.sum_univ_two]
  refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl (le_add_self (a := P t (-1) *
    wn A φ (k + 1) r) (b := P t (-(((k : ℝ) + 2) / 2)) * c t)))
  push_cast
  ring

end DyadicAux

end Magnetic
