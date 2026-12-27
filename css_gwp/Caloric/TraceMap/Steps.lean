module

public import css_gwp.Caloric.TraceMap.Basic
public import css_gwp.Caloric.MetricDefs
public import css_gwp.Caloric.Orthogonality
public import css_gwp.Caloric.GradientSmoothing
public import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Caloric.TraceMap.Tools
import css_gwp.Caloric.TraceMap.Square
import css_gwp.Caloric.HigherEnergy.Slices
import css_gwp.Caloric.GradientSmoothing.Tools
import css_gwp.Caloric.SmoothExt
import css_gwp.Caloric.Energy
import css_gwp.Caloric.ScalarData
import css_gwp.Magnetic.Parabolic.DiffConnection
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.Analysis.WeakDeriv.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The steps of the uniform bound for `∫_σ^S δ(𝐃^ℓ𝐃_ℓ 𝐃_j φ) dr`

The setting is a pair of caloric flows (`FlowPair`). Notation:
`W = δ(𝐃^ℓ𝐃_ℓ 𝐃_j φ)`, `V_l = δ(𝐃_l 𝐃_j φ)`, `E_l = i δA_l 𝐃'_l 𝐃'_j φ'`,
`N = Σ_{m<3} ‖·‖_{m+2}`, `D = ‖δĀ‖`, and `d = 2 S^{-1/2}`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

@[expose] public noncomputable section

namespace Magnetic.TraceIntegral

/-! ### The setting -/

/-- The data bound `d = 2 S^{-1/2}`. -/
def dBound (S : ℝ) : ℝ≥0 := Real.toNNReal (2 * S ^ (-(1 / 2) : ℝ))

/-- Two caloric flows on `(0, T)`, `T > S`, with the data bounds at scale `S`. -/
structure FlowPair (S T : ℝ) (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ) : Prop where
  /-- `S` is positive. -/
  pos : 0 < S
  /-- `S` is less than one. -/
  lt_one : S < 1
  /-- The flows live longer than `S`. -/
  lt : S < T
  /-- The first flow. -/
  flow : IsCaloricFlow T X A φ
  /-- The second flow. -/
  flow' : IsCaloricFlow T X' A' φ'
  /-- The magnetic field of the first datum. -/
  normF : eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))
  /-- The magnetic field of the second datum. -/
  normF' : eLpNorm X'.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))
  /-- The covariant gradient of the second datum. -/
  normDφ' : ∑ j, eLpNorm (X'.Dφ j) 2 volume ≤ dBound S

/-- `δ𝐃_J φ = 𝐃_J φ - 𝐃'_J φ'`. -/
def diffWord (A A' : HConn) (φ φ' : HPlane → ℂ) (L : List (Fin 2)) (z : HPlane) : ℂ :=
  iterCovD A ex L φ z - iterCovD A' ex L φ' z

/-- `W = δ(𝐃^ℓ𝐃_ℓ 𝐃_j φ)`. -/
def diffLap (A A' : HConn) (φ φ' : HPlane → ℂ) (j : Fin 2) (z : HPlane) : ℂ :=
  covLap A ex (covD A (ex j) φ) z - covLap A' ex (covD A' (ex j) φ') z

/-- `E_l = i δA_l 𝐃'_l 𝐃'_j φ'`. -/
def connErr (A A' : HConn) (φ' : HPlane → ℂ) (j l : Fin 2) (z : HPlane) : ℂ :=
  Complex.I * ((A z (ex l) - A' z (ex l) : ℝ) : ℂ) * iterCovD A' ex [l, j] φ' z

/-- `N = Σ_{m<3} ‖δ(s^{1/2}𝐃)^{(m+2)} φ‖_{L²_{dr/r} L²}` with weight `s^{-1/2}`. -/
def normN (S : ℝ) (A A' : HConn) (φ φ' : HPlane → ℂ) : ℝ≥0∞ :=
  ∑ m ∈ Finset.range 3, scaleNorm (Ioo 0 S) 2 (parNormDiff A A' (-(1 / 2)) (m + 2) 2 φ φ')

/-- `CA` bounds `‖δA_k(s)‖₄` by `CA ‖δĀ‖`. -/
def ConnBound (CA : ℝ≥0) : Prop :=
  ∀ (S : ℝ) (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ), 0 < S → S < 1 →
    IsCaloricFlow S X A φ → IsCaloricFlow S X' A' φ' → ∀ s ∈ Ioo 0 S, ∀ k,
      eLpNorm (fun x : Plane => A (s, x) (ex k) - A' (s, x) (ex k)) 4 volume ≤ CA * distA X X'

/-- `C` is a constant in the covariant smoothing estimate of order `n`. -/
def SmoothBound (n : ℕ) (C : ℝ≥0) : Prop :=
  ∀ (S : ℝ) (X : FEConfig) (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ) (p : ℝ≥0∞),
    0 < S → IsCaloricFlow S X A φ →
    eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) → 2 ≤ p →
    supNorm (Ioo 0 S) (parNorm A (-(p⁻¹).toReal) (n + 1) p φ) +
        scaleNorm (Ioo 0 S) 2 (parNorm A (-(p⁻¹).toReal) (n + 2) p φ) ≤
      C * ∑ j, eLpNorm (X.Dφ j) 2 volume

/-- The distance of two configurations is finite. -/
theorem distA_ne_top' (X X' : FEConfig) : distA X X' ≠ ⊤ :=
  ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun k _ =>
    ((X.memLp_a k).sub (X'.memLp_a k)).eLpNorm_ne_top, ENNReal.sum_ne_top.2 fun i _ =>
    ENNReal.sum_ne_top.2 fun k _ => ((X.memLp_da i k).sub (X'.memLp_da i k)).eLpNorm_ne_top⟩

variable {S T : ℝ} {X X' : FEConfig} {A A' : HConn} {φ φ' : HPlane → ℂ}

namespace FlowPair

variable (hp : FlowPair S T X X' A A' φ φ')
include hp

/-- `(0, S) ⊆ (0, T)`. -/
theorem sub : Ioo 0 S ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl hp.lt.le

/-- The connection of the first flow is smooth. -/
theorem smoothA : ContDiffOn ℝ ∞ A (slab T) := hp.flow.ym.smooth

/-- The connection of the second flow is smooth. -/
theorem smoothA' : ContDiffOn ℝ ∞ A' (slab T) := hp.flow'.ym.smooth

/-- The words of the first flow are smooth. -/
theorem smoothWord (L : List (Fin 2)) : ContDiffOn ℝ ∞ (iterCovD A ex L φ) (slab T) :=
  contDiffOn_iterCovD (isOpen_slab T) hp.smoothA hp.flow.smooth ex L

/-- The words of the second flow are smooth. -/
theorem smoothWord' (L : List (Fin 2)) : ContDiffOn ℝ ∞ (iterCovD A' ex L φ') (slab T) :=
  contDiffOn_iterCovD (isOpen_slab T) hp.smoothA' hp.flow'.smooth ex L

/-- The differences of words are smooth. -/
theorem smoothDiffWord (L : List (Fin 2)) : ContDiffOn ℝ ∞ (diffWord A A' φ φ' L) (slab T) :=
  (hp.smoothWord L).sub (hp.smoothWord' L)

/-- `W` is smooth. -/
theorem smoothDiffLap (j : Fin 2) : ContDiffOn ℝ ∞ (diffLap A A' φ φ' j) (slab T) :=
  (contDiffOn_covLap (isOpen_slab T) hp.smoothA (hp.smoothWord [j]) ex).sub
    (contDiffOn_covLap (isOpen_slab T) hp.smoothA' (hp.smoothWord' [j]) ex)

/-- `δA_l` is continuous. -/
theorem contConnDiff (l : Fin 2) :
    ContinuousOn (fun z => A z (ex l) - A' z (ex l)) (slab T) :=
  ((hp.smoothA.clm_apply contDiffOn_const).sub
    (hp.smoothA'.clm_apply contDiffOn_const)).continuousOn

/-- Slices at times in `(0, S)` of continuous functions on the slab are continuous. -/
theorem slice {F : Type*} [NormedAddCommGroup F] {G : HPlane → F}
    (hG : ContinuousOn G (slab T)) {r : ℝ} (hr : r ∈ Ioo 0 S) :
    Continuous fun x : Plane => G (r, x) :=
  continuous_slice_of_continuousOn_slab hG (hp.sub hr)

end FlowPair

/-- Differentiability at points of the slab. -/
theorem differentiableAt_slab {G : HPlane → ℂ} (hG : ContDiffOn ℝ ∞ G (slab T)) {z : HPlane}
    (hz : z ∈ slab T) : DifferentiableAt ℝ G z :=
  (hG.contDiffAt ((isOpen_slab T).mem_nhds hz)).differentiableAt (by simp)

/-! ### Algebraic identities -/

/-- `𝐃_v U = 𝐃'_v U - i δA_v U`. -/
theorem covD_eq_covD_sub (A A' : HConn) (v : HPlane) (U : HPlane → ℂ) (z : HPlane) :
    covD A v U z = covD A' v U z - Complex.I * ((A z v - A' z v : ℝ) : ℂ) * U z := by
  simp only [covD, Complex.ofReal_sub]
  ring

/-- `W = Σ_l δ𝐃_l 𝐃_l 𝐃_j φ`. -/
theorem diffLap_eq_sum (A A' : HConn) (φ φ' : HPlane → ℂ) (j : Fin 2) (z : HPlane) :
    diffLap A A' φ φ' j z = ∑ l, diffWord A A' φ φ' [l, l, j] z := by
  simp only [diffLap, diffWord, covLap, Finset.sum_sub_distrib, iterCovD]

/-- `𝐃_l V_l = δ𝐃_l 𝐃_l 𝐃_j φ + E_l`. -/
theorem FlowPair.covD_diffWord (hp : FlowPair S T X X' A A' φ φ') (j l : Fin 2)
    {z : HPlane} (hz : z ∈ slab T) :
    covD A (ex l) (diffWord A A' φ φ' [l, j]) z =
      diffWord A A' φ φ' [l, l, j] z + connErr A A' φ' j l z := by
  rw [show diffWord A A' φ φ' [l, j] =
      fun w => iterCovD A ex [l, j] φ w - iterCovD A' ex [l, j] φ' w from rfl,
    covD_sub (differentiableAt_slab (hp.smoothWord _) hz)
      (differentiableAt_slab (hp.smoothWord' _) hz),
    covD_eq_covD_sub A A' (ex l) (iterCovD A' ex [l, j] φ')]
  simp only [diffWord, connErr, iterCovD]
  ring

/-- `W = Σ_l (𝐃_l V_l - E_l)`. -/
theorem FlowPair.diffLap_eq (hp : FlowPair S T X X' A A' φ φ') (j : Fin 2)
    {z : HPlane} (hz : z ∈ slab T) :
    diffLap A A' φ φ' j z =
      ∑ l, (covD A (ex l) (diffWord A A' φ φ' [l, j]) z - connErr A A' φ' j l z) := by
  rw [diffLap_eq_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hp.covD_diffWord j l hz]
  ring

/-! ### Bounds for one flow and for the connection difference -/

/-- The smoothing estimate read at one time:
`Σ_{|J| = m+1} ‖𝐃_J ψ(r)‖_p ≤ r^{-e} C ‖𝐃ψ̄‖₂`, `e = (m+1)/2 - 1/p`. -/
theorem sum_words_le_of_smoothBound {m k : ℕ} {p : ℝ≥0∞} {e : ℝ} (hp : 2 ≤ p) (hk : k = m + 1)
    (he : -(p⁻¹).toReal + (k : ℝ) / 2 = e) {C : ℝ≥0} (hC : SmoothBound m C)
    {Z : FEConfig} {B : HConn} {ψ : HPlane → ℂ} (hS : 0 < S) (hZ : IsCaloricFlow S Z B ψ)
    (hZF : eLpNorm Z.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) {r : ℝ}
    (hr : r ∈ Ioo 0 S) :
    ∑ J : Fin k → Fin 2, eLpNorm (fun x : Plane => iterCovD B ex (List.ofFn J) ψ (r, x))
        p volume ≤ ENNReal.ofReal (r ^ (-e)) * (C * ∑ j, eLpNorm (Z.Dφ j) 2 volume) := by
  subst hk
  have h1 := (le_supNorm (g := parNorm B (-(p⁻¹).toReal) (m + 1) p ψ) hr).trans
    (le_self_add.trans (hC S Z B ψ p hS hZ hZF hp))
  rw [parNorm, he] at h1
  have h2 : ENNReal.ofReal (r ^ (-e)) * ENNReal.ofReal (r ^ e) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.1.le _), ← Real.rpow_add hr.1,
      neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  have h3 := mul_le_mul_right h1 (ENNReal.ofReal (r ^ (-e)))
  rwa [← mul_assoc, h2, one_mul] at h3

/-- `‖𝐃_l 𝐃_l 𝐃_j ψ(t)‖₂ ≤ t^{-1} C ‖𝐃ψ̄‖₂`. -/
theorem eLpNorm_word_three_le {C2 : ℝ≥0} (hC2 : SmoothBound 2 C2) {Z : FEConfig} {B : HConn}
    {ψ : HPlane → ℂ} (hS : 0 < S) (hZ : IsCaloricFlow S Z B ψ)
    (hZF : eLpNorm Z.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) {t : ℝ}
    (ht : t ∈ Ioo 0 S) (j l : Fin 2) :
    eLpNorm (fun x : Plane => iterCovD B ex [l, l, j] ψ (t, x)) 2 volume ≤
      ENNReal.ofReal (t ^ (-1 : ℝ)) * (C2 * ∑ j, eLpNorm (Z.Dφ j) 2 volume) := by
  refine le_trans ?_ (sum_words_le_of_smoothBound (m := 2) (k := 3) (p := 2) (e := 1) le_rfl rfl
    (by norm_num) hC2 hS hZ hZF ht)
  exact HigherEnergyAux.le_sum_word (L := [l, l, j])
      (fun L => eLpNorm (fun x : Plane => iterCovD B ex L ψ (t, x)) 2 volume) rfl

/-- Hölder `4 · 4 → 2`: `‖i δA_m(t) G‖₂ ≤ CA ‖δĀ‖ ‖G‖₄`. -/
theorem FlowPair.eLpNorm_connDiff_mul_le (hp : FlowPair S T X X' A A' φ φ') {CA : ℝ≥0}
    (hCA : ConnBound CA) {t : ℝ} (ht : t ∈ Ioo 0 S) (m : Fin 2) {G : Plane → ℂ}
    (hG : Continuous G) :
    eLpNorm (fun x : Plane => Complex.I * ((A (t, x) (ex m) - A' (t, x) (ex m) : ℝ) : ℂ) * G x)
        2 volume ≤ CA * distA X X' * eLpNorm G 4 volume := by
  have hreal : Continuous fun x : Plane => A (t, x) (ex m) - A' (t, x) (ex m) :=
    hp.slice (hp.contConnDiff m) ht
  have hac : Continuous fun x : Plane =>
      Complex.I * ((A (t, x) (ex m) - A' (t, x) (ex m) : ℝ) : ℂ) :=
    continuous_const.mul (Complex.continuous_ofReal.comp hreal)
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by norm_num) (by norm_num),
      ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
      one_mul]⟩
  refine (HigherEnergyAux.holder_mul hac hG 4 4).trans (mul_le_mul_left ?_ _)
  refine le_trans (le_of_eq ?_) (hCA S X X' A A' φ φ' hp.pos hp.lt_one
    (hp.flow.mono hp.lt.le) (hp.flow'.mono hp.lt.le) t ht m)
  refine eLpNorm_congr_norm_ae hac.aestronglyMeasurable
    hreal.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]

/-- `‖E_l(r)‖₂ ≤ CA D r^{-3/4} C1 d`. -/
theorem FlowPair.eLpNorm_connErr_le (hp : FlowPair S T X X' A A' φ φ') {CA C1 : ℝ≥0}
    (hCA : ConnBound CA) (hC1 : SmoothBound 1 C1) (j l : Fin 2) {r : ℝ} (hr : r ∈ Ioo 0 S) :
    eLpNorm (fun x : Plane => connErr A A' φ' j l (r, x)) 2 volume ≤
      CA * distA X X' * (ENNReal.ofReal (r ^ (-(3 / 4) : ℝ)) * (C1 * dBound S)) := by
  refine (hp.eLpNorm_connDiff_mul_le hCA hr l
    (hp.slice (hp.smoothWord' [l, j]).continuousOn hr)).trans (mul_le_mul_right ?_ _)
  have h1 := sum_words_le_of_smoothBound (m := 1) (k := 2) (p := 4) (e := 3 / 4) (by norm_num)
    rfl (by norm_num) hC1 hp.pos (hp.flow'.mono hp.lt.le) hp.normF' hr
  refine le_trans ?_ (h1.trans (by grw [hp.normDφ']))
  exact HigherEnergyAux.le_sum_word (L := [l, j])
      (fun L => eLpNorm (fun x : Plane => iterCovD A' ex L φ' (r, x)) 4 volume) rfl

/-- `‖E_l(r)‖₂` is finite. -/
theorem FlowPair.eLpNorm_connErr_ne_top (hp : FlowPair S T X X' A A' φ φ') {CA C1 : ℝ≥0}
    (hCA : ConnBound CA) (hC1 : SmoothBound 1 C1) (j l : Fin 2) {r : ℝ} (hr : r ∈ Ioo 0 S) :
    eLpNorm (fun x : Plane => connErr A A' φ' j l (r, x)) 2 volume ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (distA_ne_top' X X'))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)))
    (hp.eLpNorm_connErr_le hCA hC1 j l hr)

/-- `‖𝐃_l V_l(r)‖₂` is finite. -/
theorem FlowPair.eLpNorm_covD_diffWord_ne_top (hp : FlowPair S T X X' A A' φ φ') {CA C1 C2 : ℝ≥0}
    (hCA : ConnBound CA) (hC1 : SmoothBound 1 C1) (hC2 : SmoothBound 2 C2) (j l : Fin 2) {r : ℝ}
    (hr : r ∈ Ioo 0 S) :
    eLpNorm (fun x : Plane => covD A (ex l) (diffWord A A' φ φ' [l, j]) (r, x)) 2 volume ≠ ⊤ := by
  have he : (fun x : Plane => covD A (ex l) (diffWord A A' φ φ' [l, j]) (r, x)) =
      ((fun x : Plane => iterCovD A ex [l, l, j] φ (r, x)) -
        fun x => iterCovD A' ex [l, l, j] φ' (r, x)) +
        fun x => connErr A A' φ' j l (r, x) := by
    funext x
    exact hp.covD_diffWord j l (mem_slab.2 (hp.sub hr))
  have hfin : ∀ (Z : FEConfig) (B : HConn) (ψ : HPlane → ℂ), IsCaloricFlow S Z B ψ →
      eLpNorm Z.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) →
      eLpNorm (fun x : Plane => iterCovD B ex [l, l, j] ψ (r, x)) 2 volume ≠ ⊤ :=
    fun Z B ψ hZ hZF => ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.sum_ne_top.2 fun i _ => (Z.memLp_Dφ i).eLpNorm_ne_top)))
      (eLpNorm_word_three_le hC2 hp.pos hZ hZF hr j l)
  rw [he]
  refine ne_top_of_le_ne_top ?_ ((eLpNorm_add_le one_le_two).trans
    (add_le_add (eLpNorm_sub_le one_le_two) le_rfl))
  exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
    ⟨hfin X A φ (hp.flow.mono hp.lt.le) hp.normF, hfin X' A' φ' (hp.flow'.mono hp.lt.le) hp.normF'⟩,
    hp.eLpNorm_connErr_ne_top hCA hC1 j l hr⟩

/-! ### Bounds for `W` -/

/-- A finite bound `M` for `‖W(t)‖₂` on `[σ, S)`. -/
theorem FlowPair.exists_bound_diffLap (hp : FlowPair S T X X' A A' φ φ') {C2 : ℝ≥0}
    (hC2 : SmoothBound 2 C2) (j : Fin 2) {σ : ℝ} (hσ0 : 0 < σ) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ t ∈ Ico σ S,
      eLpNorm (fun x : Plane => diffLap A A' φ φ' j (t, x)) 2 volume ≤ M := by
  refine ⟨∑ _l : Fin 2, ENNReal.ofReal (σ ^ (-1 : ℝ)) *
      (C2 * ∑ j, eLpNorm (X.Dφ j) 2 volume + C2 * dBound S),
    ENNReal.sum_ne_top.2 fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.sum_ne_top.2 fun i _ => (X.memLp_Dφ i).eLpNorm_ne_top),
        ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top⟩), fun t ht => ?_⟩
  have ht0 : t ∈ Ioo 0 S := ⟨hσ0.trans_le ht.1, ht.2⟩
  have he : (fun x : Plane => diffLap A A' φ φ' j (t, x)) = ∑ l : Fin 2, fun x : Plane =>
      iterCovD A ex [l, l, j] φ (t, x) - iterCovD A' ex [l, l, j] φ' (t, x) := by
    funext x
    simp only [diffLap_eq_sum, Finset.sum_apply, diffWord]
  have hmono : ENNReal.ofReal (t ^ (-1 : ℝ)) ≤ ENNReal.ofReal (σ ^ (-1 : ℝ)) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hσ0 ht.1 (by norm_num))
  rw [he]
  refine (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun l _ => ?_)
  refine (eLpNorm_sub_le one_le_two).trans ?_
  rw [mul_add]
  refine add_le_add ((eLpNorm_word_three_le hC2 hp.pos (hp.flow.mono hp.lt.le) hp.normF ht0 j
      l).trans (mul_le_mul_left hmono _))
    ((eLpNorm_word_three_le hC2 hp.pos (hp.flow'.mono hp.lt.le) hp.normF' ht0 j
      l).trans (mul_le_mul' hmono ?_))
  exact mul_le_mul_right hp.normDφ' _

/-- `‖W(t)‖₂ ≤ Σ_{|J| = 3} ‖δ𝐃_J φ(t)‖₂`. -/
theorem eLpNorm_diffLap_le (A A' : HConn) (φ φ' : HPlane → ℂ) (j : Fin 2) (t : ℝ) :
    eLpNorm (fun x : Plane => diffLap A A' φ φ' j (t, x)) 2 volume ≤
      ∑ J : Fin 3 → Fin 2,
        eLpNorm (fun x : Plane => diffWord A A' φ φ' (List.ofFn J) (t, x)) 2 volume :=
  (Finset.single_le_sum (f := fun j => eLpNorm (fun x : Plane =>
    covLap A ex (covD A (ex j) φ) (t, x) - covLap A' ex (covD A' (ex j) φ') (t, x))
      2 volume) (fun _ _ => zero_le) (Finset.mem_univ j)).trans
    (sum_eLpNorm_covLap_covD_sub_le A A' φ φ' t)

/-- `parNormDiff` with weight `s^{-1/2}`, with the exponent evaluated. -/
theorem parNormDiff_half_eq (A A' : HConn) (φ φ' : HPlane → ℂ) {k : ℕ} {e r : ℝ}
    (he : -(1 / 2 : ℝ) + (k : ℝ) / 2 = e) :
    parNormDiff A A' (-(1 / 2)) k 2 φ φ' r = ENNReal.ofReal (r ^ e) *
      ∑ J : Fin k → Fin 2,
        eLpNorm (fun x : Plane => diffWord A A' φ φ' (List.ofFn J) (r, x)) 2 volume := by
  simp only [parNormDiff, he, diffWord]

/-- The orders `2, 3, 4` are controlled by `N`. -/
theorem scaleNorm_parNormDiff_le_normN (S : ℝ) (A A' : HConn) (φ φ' : HPlane → ℂ) {k : ℕ}
    (hk : k = 2 ∨ k = 3 ∨ k = 4) :
    scaleNorm (Ioo 0 S) 2 (parNormDiff A A' (-(1 / 2)) k 2 φ φ') ≤ normN S A A' φ φ' := by
  have : ∀ m ∈ Finset.range 3,
      scaleNorm (Ioo 0 S) 2 (parNormDiff A A' (-(1 / 2)) (m + 2) 2 φ φ') ≤ normN S A A' φ φ' :=
    fun m hm => Finset.single_le_sum
      (f := fun m => scaleNorm (Ioo 0 S) 2 (parNormDiff A A' (-(1 / 2)) (m + 2) 2 φ φ'))
      (fun _ _ => zero_le) hm
  rcases hk with rfl | rfl | rfl
  · exact this 0 (by simp)
  · exact this 1 (by simp)
  · exact this 2 (by simp)

/-- The `N`-norms are measurable in heat-time. -/
theorem FlowPair.aemeasurable_parNormDiff' (hp : FlowPair S T X X' A A' φ φ') (k : ℕ) :
    AEMeasurable (parNormDiff A A' (-(1 / 2)) k 2 φ φ') (volume.restrict (Ioo 0 S)) :=
  (aemeasurable_parNormDiff hp.smoothA hp.smoothA' hp.flow.smooth hp.flow'.smooth _ _ _).mono_set
    hp.sub

/-- `‖∫_r^S W‖₂ ≤ 2 S^{1/8} r^{-1/8} N`, by Cauchy–Schwarz in `dt/t` and the order `3` norm. -/
theorem FlowPair.eLpNorm_integral_diffLap_le (hp : FlowPair S T X X' A A' φ φ') (j : Fin 2)
    {r : ℝ} (hr0 : 0 < r) (hrS : r ≤ S) :
    eLpNorm (fun x : Plane => ∫ t in r..S, diffLap A A' φ φ' j (t, x)) 2 volume ≤
      ENNReal.ofReal (2 * S ^ (1 / 8 : ℝ) * r ^ (-(1 / 8) : ℝ)) * normN S A A' φ φ' := by
  have hsubr : Ioo r S ⊆ Ioo 0 S := Ioo_subset_Ioo hr0.le le_rfl
  have hWs := (hp.smoothDiffLap j).continuousOn
  have hcs : ∫⁻ t in Ioo r S, eLpNorm (fun x : Plane => diffLap A A' φ φ' j (t, x)) 2 volume ≤
      scaleNorm (Ioo r S) 2 (fun _ => 1) *
        scaleNorm (Ioo r S) 2 (parNormDiff A A' (-(1 / 2)) 3 2 φ φ') := by
    refine lintegral_mul_inv_le measurableSet_Ioo aemeasurable_const
      ((hp.aemeasurable_parNormDiff' 3).mono_set hsubr) fun t ht => ?_
    have ht0 : 0 < t := hr0.trans ht.1
    refine (eLpNorm_diffLap_le A A' φ φ' j t).trans (le_of_eq ?_)
    rw [parNormDiff_half_eq A A' φ φ' (e := 1) (by norm_num), Real.rpow_one, one_mul,
      mul_right_comm, ← ENNReal.ofReal_mul ht0.le, mul_inv_cancel₀ ht0.ne', ENNReal.ofReal_one,
      one_mul]
  refine (eLpNorm_two_le_lintegral_slices hWs hr0.le hp.lt.le
    (continuous_intervalIntegral_slab hWs hr0 hrS hp.lt) fun x => ?_).trans ?_
  · rw [intervalIntegral.integral_of_le hrS, integral_Ioc_eq_integral_Ioo]
    exact eNorm_integral_le_lintegral_eNorm _
  · refine hcs.trans (mul_le_mul' ?_ ((scaleNorm_mono_set hsubr _ _).trans
      (scaleNorm_parNormDiff_le_normN S A A' φ φ' (Or.inr (Or.inl rfl)))))
    rw [scaleNorm_two_one hr0 hrS]
    exact ENNReal.ofReal_le_ofReal (sqrt_log_le hr0 hrS)

end Magnetic.TraceIntegral
