module

public import css_gwp.Energy.Defs
public import css_gwp.Energy.Envelope
public import css_gwp.Energy.ControlBound
public import css_gwp.Energy.Propagation
public import css_gwp.Energy.Strichartz
import css_gwp.Energy.Global.Pieces
import css_gwp.Energy.Shift
import css_gwp.Energy.Fields
import css_gwp.Tension.Main.Envelopes
import css_gwp.Tension.Main.Slices
import css_gwp.Tension.Main.Transfer
import css_gwp.Caloric.DyadicSmoothing
import css_gwp.Strichartz.Strichartz.Partition

/-!
# Section 9: the global covariant bounds (Corollary 9.2)

`[0, T]` is cut into intervals of a fixed short length. On each of them the estimates of
Theorem 9.1 apply (`control_bound`, `envelope_propagates`, `strichartz_of_envelope`), and the
envelope at most doubles from one interval to the next.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {lam T S : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}

/-- On an interval `[t₀, t₀ + h]` of length at most the time of `control_bound`, the integral of
the control parameter is small. -/
private theorem global_piece_control {ε M Ts t₀ h s : ℝ}
    (hctl : ∀ (T : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig),
      0 < T → T ≤ Ts → IsSmoothDP lam T S A φ X →
      eLpNorm (X 0 0).G ⊤ volume ≤ ENNReal.ofReal M →
      ∀ s ∈ Icc 0 S, ∫⁻ t in Ioo 0 T, cSharp S X φ t s ≤ ENNReal.ofReal ε)
    (hsol : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (hG : eLpNorm (X 0 0).G ⊤ volume ≤ ENNReal.ofReal M) (ht₀ : 0 ≤ t₀) (hh : 0 < h)
    (hhT : t₀ + h ≤ T) (hhTs : h ≤ Ts) (hs : s ∈ Icc 0 S) :
    ∫⁻ t in Ioo 0 h, cSharp S (fun t => X (t₀ + t)) (timeShift t₀ φ) t s ≤ ENNReal.ofReal ε := by
  refine hctl h _ _ _ hh hhTs (hsol.shift ht₀ hh hhT) ?_ s hs
  have hm : t₀ ∈ Icc 0 T := ⟨ht₀, (le_add_of_nonneg_right hh.le).trans hhT⟩
  rw [add_zero]
  exact (eLpNorm_congr_ae (hsol.G_ae_eq hT hS hm)).trans_le hG

/-- The integral of the control parameter over `(0, min (nτ) T)` is at most `n ε`. -/
private theorem global_control_sum {ε M Ts τ s : ℝ}
    (hctl : ∀ (T : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig),
      0 < T → T ≤ Ts → IsSmoothDP lam T S A φ X →
      eLpNorm (X 0 0).G ⊤ volume ≤ ENNReal.ofReal M →
      ∀ s ∈ Icc 0 S, ∫⁻ t in Ioo 0 T, cSharp S X φ t s ≤ ENNReal.ofReal ε)
    (hsol : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (hG : eLpNorm (X 0 0).G ⊤ volume ≤ ENNReal.ofReal M) (hτ : 0 < τ) (hτTs : τ ≤ Ts)
    (hs : s ∈ Icc 0 S) (n : ℕ) :
    ∫⁻ r in Ioo 0 (min (n * τ) T), cSharp S X φ r s ≤ n * ENNReal.ofReal ε := by
  induction n with
  | zero => simp [hT.le]
  | succ n ih =>
    have hn : (0 : ℝ) ≤ n * τ := by positivity
    have hsucc : ((n + 1 : ℕ) : ℝ) * τ = n * τ + τ := by push_cast; ring
    rw [hsucc, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    by_cases hnT : (n : ℝ) * τ < T
    · set h : ℝ := min τ (T - n * τ) with hh
      have hh0 : 0 < h := lt_min hτ (sub_pos.2 hnT)
      have he : min ((n : ℝ) * τ + τ) T = n * τ + h := by
        rw [hh, ← min_add_add_left, add_sub_cancel]
      have hsub : Ioo 0 (min ((n : ℝ) * τ + τ) T) ⊆
          Ioo 0 (min ((n : ℝ) * τ) T) ∪ Ico (n * τ) (n * τ + h) := by
        intro r hr
        rw [he] at hr
        rcases lt_or_ge r (n * τ) with hlt | hge
        · exact Or.inl ⟨hr.1, lt_min hlt (hlt.trans hnT)⟩
        · exact Or.inr ⟨hge, hr.2⟩
      refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans
        (add_le_add ih ?_))
      rw [← setLIntegral_congr Ioo_ae_eq_Ico, ← global_setLIntegral_translate]
      have hhT : (n : ℝ) * τ + h ≤ T := he ▸ min_le_right _ _
      exact global_piece_control hctl hsol hT hS hG hn hh0 hhT ((min_le_left _ _).trans hτTs) hs
    · have he : min ((n : ℝ) * τ + τ) T = min ((n : ℝ) * τ) T := by
        rw [min_eq_right (not_lt.1 hnT), min_eq_right ((not_lt.1 hnT).trans
          (le_add_of_nonneg_right hτ.le))]
      rw [he]
      exact ih.trans le_self_add

/-- The envelope at most doubles on each interval of length `τ`. -/
private theorem global_envelope {lam ε₀ M Ts τ : ℝ} {K : ℝ≥0} {ε : ℝ} {c : ℝ → ℝ≥0∞}
    (hctl : ∀ (T : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig),
      0 < T → T ≤ Ts → IsSmoothDP lam T S A φ X →
      eLpNorm (X 0 0).G ⊤ volume ≤ ENNReal.ofReal M →
      ∀ s ∈ Icc 0 S, ∫⁻ t in Ioo 0 T, cSharp S X φ t s ≤ ENNReal.ofReal ε)
    (hprop : ∀ (T S : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (c : ℝ → ℝ≥0∞),
      0 < T → 0 < S → IsSmoothDP lam T S A φ X →
      IsWeakEnvelope K lam S (X 0 0) (A.slice 0) (dslice φ 0) c →
      (∀ s ∈ Ioc 0 S, ∫⁻ t in Ioo 0 T, cSharp S X φ t s ≤ ENNReal.ofReal ε₀) →
      ∀ t ∈ Icc 0 T, IsWeakEnvelope K lam S (X t 0) (A.slice t) (dslice φ t) fun s => 2 * c s)
    (hε : ε ≤ ε₀) (hsol : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (hG : eLpNorm (X 0 0).G ⊤ volume ≤ ENNReal.ofReal M) (hτ : 0 < τ) (hτTs : τ ≤ Ts)
    (hc : IsWeakEnvelope K lam S (X 0 0) (A.slice 0) (dslice φ 0) c) (n : ℕ) :
    ∀ t ∈ Icc 0 T, t ≤ n * τ →
      IsWeakEnvelope K lam S (X t 0) (A.slice t) (dslice φ t) fun s => 2 ^ n * c s := by
  induction n with
  | zero =>
    intro t ht htn
    have h0 : t = 0 := le_antisymm (by simpa using htn) ht.1
    subst h0
    simpa only [pow_zero, one_mul] using hc
  | succ n ih =>
    intro t ht htn
    have hsucc : ((n + 1 : ℕ) : ℝ) * τ = n * τ + τ := by push_cast; ring
    rw [hsucc] at htn
    rcases le_or_gt t (n * τ) with hle | hlt
    · have h := global_isWeakEnvelope_mul (ih t ht hle) one_le_two ENNReal.ofNat_ne_top
      simpa only [pow_succ', mul_assoc] using h
    · have hn : (0 : ℝ) ≤ n * τ := by positivity
      have hnT : (n : ℝ) * τ < T := hlt.trans_le ht.2
      set h : ℝ := min τ (T - n * τ) with hh
      have hh0 : 0 < h := lt_min hτ (sub_pos.2 hnT)
      have hhT : (n : ℝ) * τ + h ≤ T := by
        have := min_le_right τ (T - n * τ)
        linarith
      have hbase := ih (n * τ) ⟨hn, hnT.le⟩ le_rfl
      have hth : t - n * τ ∈ Icc 0 h :=
        ⟨(sub_pos.2 hlt).le, le_min (by linarith) (sub_le_sub_right ht.2 _)⟩
      have hbase' : IsWeakEnvelope K lam S (X (n * τ + 0) 0) (A.slice (n * τ + 0))
          (dslice φ (n * τ + 0)) fun s => 2 ^ n * c s := by
        rw [add_zero]
        exact hbase
      have key := hprop h S _ _ _ (fun s => 2 ^ n * c s) hh0 hS (hsol.shift hn hh0 hhT)
        hbase'
        (fun s hs => (global_piece_control hctl hsol hT hS hG hn hh0 hhT
          ((min_le_left _ _).trans hτTs) (Ioc_subset_Icc_self hs)).trans
            (ENNReal.ofReal_le_ofReal hε))
        (t - n * τ) hth
      have e1 : (n : ℝ) * τ + (t - n * τ) = t := add_sub_cancel _ _
      have key' : IsWeakEnvelope K lam S (X (n * τ + (t - n * τ)) 0)
          (A.slice (n * τ + (t - n * τ))) (dslice φ (n * τ + (t - n * τ)))
          (fun s => 2 * (2 ^ n * c s)) := key
      rw [e1] at key'
      simpa only [pow_succ', mul_assoc] using key'

/-- The covariant energy estimate at one time, from a weak envelope at that time. -/
private theorem global_energy_bound {lam : ℝ} (hlam : 0 < lam) (K : ℝ≥0) : ∃ C : ℕ → ℝ≥0,
    ∀ (T S : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (t : ℝ) (c : ℝ → ℝ≥0∞),
    0 < T → 0 < S → IsSmoothDP lam T S A φ X → t ∈ Icc 0 T →
    IsWeakEnvelope K lam S (X t 0) (A.slice t) (dslice φ t) c → ∀ (n : ℕ), ∀ s ∈ Ioc 0 S,
      ∑ m ∈ Finset.range (n + 1), pathNorm (A.slice t) (-(1 / 2)) (m + 2) 2 (dslice φ t) s ≤
        C n * c s := by
  obtain ⟨K', hK'⟩ := IsWeakEnvelope.exists_isPathEnvelope K
  choose C hC using dyadic_smoothing hlam
  refine ⟨fun n => ∑ m ∈ Finset.range (n + 1), C m, ?_⟩
  intro T S A φ X t c hT hS h ht hc n s hs
  obtain ⟨c', hc', hle⟩ := hK' lam T S A φ X t c hlam hT hS h ht hc
  obtain ⟨B, ψ, hext, hg, -⟩ := h.exists_sliceGauge hlam hT hS ht
  have henv := (hg.isFreqEnvelope hc').toIsEnvelope
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [← hg.parNorm_eq hs]
  exact (le_add_self.trans (hC m S (X t 0) B ψ c' s hext henv hs)).trans
    (mul_le_mul' le_rfl (hle s hs))

/-- A mixed norm of `𝐃_J φ(s)` over `(0, T)`, from bounds on the pieces of length `T / N`. -/
private theorem global_mixed_partition (hsol : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    {s : ℝ} (hs : s ∈ Icc 0 S) {J : List (Fin 2)} (hJ : J ≠ []) {p q : ℝ≥0∞}
    (hpq : IsAdmissible p q) {N : ℕ} (hN : 0 < N) {w B : ℝ≥0∞} (hw : w ≠ 0) (hw' : w ≠ ⊤)
    (h : ∀ k : Fin N, w * mixedNorm (Ioo 0 (T / N)) p q
      (covPath (A.shift (k * (T / N))) (timeShift (k * (T / N)) φ) s J) ≤ B) :
    w * mixedNorm (Ioo 0 T) p q (covPath A φ s J) ≤ N * B := by
  have hp0 : p ≠ 0 := (zero_lt_two.trans_le hpq.two_le_left).ne'
  have hq0 : q ≠ 0 := (zero_lt_two.trans_le hpq.two_le_right).ne'
  have hm := paralin_aemeasurable_eLpNorm_slice hT.le
    ((hsol.hinfPath_covPath hT hS hs hJ).1.continuousOn) hq0
  have hpart := paralin_eLpNorm_le_of_partition hT.le hm hp0 hN (B := B / w) fun k => by
    have hk : ((k : ℝ) + 1) * (T / N) = k * (T / N) + T / N := by ring
    rw [hk, ← global_eLpNorm_translate, ENNReal.le_div_iff_mul_le (Or.inl hw) (Or.inl hw'),
      mul_comm]
    exact h k
  have hexp : (p⁻¹).toReal ≤ 1 := by
    have h1 : p⁻¹ ≤ 1 := ENNReal.inv_le_one.2 (one_le_two.trans hpq.two_le_left)
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1
  have hNp : (N : ℝ≥0∞) ^ (p⁻¹).toReal ≤ N := by
    refine (ENNReal.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hN) hexp).trans_eq ?_
    exact ENNReal.rpow_one _
  unfold mixedNorm
  refine (mul_le_mul' le_rfl (hpart.trans (mul_le_mul' hNp le_rfl))).trans_eq ?_
  rw [mul_left_comm, ENNReal.mul_div_cancel hw hw']

/-- **Corollary 9.2** (`cor:global-2`), the global covariant bounds. They hold for a solution on
`[0, T]` with constants independent of `T`. -/
theorem global_covariant_bounds {lam : ℝ} (hlam : 0 < lam) (K : ℝ≥0) {S : ℝ} (hS : 0 < S) :
    ∃ (C₀ : ℕ → ℝ≥0) (C : ℕ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0), ∀ M : ℝ, ∃ κ : ℝ, 0 < κ ∧
    ∀ (T : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (c : ℝ → ℝ≥0∞), 0 < T →
      IsSmoothDP lam T S A φ X → eLpNorm (X 0 0).G ⊤ volume ≤ ENNReal.ofReal M →
      IsPathEnvelope K lam S (X 0 0) (A.slice 0) (dslice φ 0) c →
      (∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T,
        ∫⁻ r in Ioo 0 t, cSharp S X φ r s ≤ ENNReal.ofReal (κ * (1 + t))) ∧
      (∀ (n : ℕ), ∀ t ∈ Icc 0 T, ∀ s ∈ Ioc 0 S,
        ∑ m ∈ Finset.range (n + 1), pathNorm (A.slice t) (-(1 / 2)) (m + 2) 2 (dslice φ t) s ≤
          C₀ n * c s * ENNReal.ofReal (Real.exp (κ * t))) ∧
      ∀ (n : ℕ) (p q : ℝ≥0∞), IsAdmissible p q → ∀ s ∈ Ioc 0 S,
        ∑ m ∈ Finset.range (n + 1),
            hessMixed (Ioo 0 T) p q ((p⁻¹).toReal / 2 - 1 / 2) m A φ s ≤
          C n p q * c s * ENNReal.ofReal (Real.exp (κ * T)) := by
  obtain ⟨ε₀, hε₀, hprop⟩ := envelope_propagates hlam K
  set ε : ℝ := min ε₀ 1 with hεd
  have hε : 0 < ε := lt_min hε₀ one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  obtain ⟨Ce, hCe⟩ := global_energy_bound hlam K
  have hstr : ∀ (n : ℕ) (p q : ℝ≥0∞), ∃ C : ℝ≥0, IsAdmissible p q →
      ∀ (T : ℝ) (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (c : ℝ → ℝ≥0∞),
      0 < T → T ≤ 1 → IsSmoothDP lam T S A φ X →
      (∀ t ∈ Icc 0 T, IsWeakEnvelope K lam S (X t 0) (A.slice t) (dslice φ t) fun s => 2 * c s) →
      (∀ s ∈ Ioc 0 S, ∫⁻ t in Ioo 0 T, cSharp S X φ t s ≤ 1) →
      ∀ s ∈ Ioc 0 S, ∑ m ∈ Finset.range (n + 1),
        hessMixed (Ioo 0 T) p q ((p⁻¹).toReal / 2 - 1 / 2) m A φ s ≤ C * c s := by
    intro n p q
    by_cases hpq : IsAdmissible p q
    · obtain ⟨C, hC⟩ := strichartz_of_envelope hlam hS K n hpq
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hpq⟩
  choose Cs hCs using hstr
  refine ⟨fun n => 2 * Ce n,
    fun n p q => (∑ m ∈ Finset.range (n + 1), (2 : ℝ≥0) ^ (m + 2)) * (2 * Cs n p q),
    fun M => ?_⟩
  obtain ⟨Ts, hTs, hctl⟩ := control_bound hlam hε hS M
  set τ : ℝ := min Ts 1 with hτd
  have hτ : 0 < τ := lt_min hTs one_pos
  have hτ1 : τ ≤ 1 := min_le_right _ _
  have hτTs : τ ≤ Ts := min_le_left _ _
  refine ⟨2 / τ, div_pos two_pos hτ, ?_⟩
  intro T A φ X c hT hsol hG hc
  have hcw : IsWeakEnvelope K lam S (X 0 0) (A.slice 0) (dslice φ 0) c :=
    { toIsEnvelope := hc.toIsEnvelope
      low_ge := hc.low_ge }
  have henv := global_envelope hctl hprop (min_le_left _ _) hsol hT hS hG hτ hτTs hcw
  -- the number of intervals
  have hceil : ∀ t : ℝ, 0 ≤ t → t ≤ ⌈t / τ⌉₊ * τ ∧ (⌈t / τ⌉₊ : ℝ) ≤ t / τ + 1 := fun t ht =>
    ⟨(div_le_iff₀ hτ).1 (Nat.le_ceil _), (Nat.ceil_lt_add_one (div_nonneg ht hτ.le)).le⟩
  have hexp : ∀ t : ℝ, 0 ≤ t → t / τ ≤ 2 / τ * t := fun t ht => by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) hτ.le
  refine ⟨?_, ?_, ?_⟩
  · intro s hs t ht
    obtain ⟨h1, h2⟩ := hceil t ht.1
    have hsum := global_control_sum hctl hsol hT hS hG hτ hτTs hs ⌈t / τ⌉₊
    refine (lintegral_mono_set (Ioo_subset_Ioo_right (le_min h1 ht.2))).trans (hsum.trans ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_right (Nat.cast_nonneg _) hε1).trans
      (h2.trans ?_))
    have h3 : (1 : ℝ) ≤ 1 / τ := (one_le_div hτ).2 hτ1
    have h4 : t / τ + 1 ≤ (1 + t) / τ := by
      rw [add_div, add_comm (1 / τ)]
      exact add_le_add le_rfl h3
    refine h4.trans ?_
    rw [div_mul_eq_mul_div]
    have := ht.1
    exact div_le_div_of_nonneg_right (by linarith) hτ.le
  · intro n t ht s hs
    obtain ⟨h1, h2⟩ := hceil t ht.1
    set k := ⌈t / τ⌉₊ with hk
    have h := hCe T S A φ X t _ hT hS hsol ht (henv k t ht h1) n s hs
    refine h.trans ?_
    have h2k : (2 : ℝ≥0∞) ^ k ≤ 2 * ENNReal.ofReal (Real.exp (2 / τ * t)) := by
      have h3 := (global_two_pow_le h2 (div_nonneg ht.1 hτ.le)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hexp t ht.1)) zero_le_two)
      have h4 := ENNReal.ofReal_le_ofReal h3
      rwa [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_ofNat] at h4
    refine (mul_le_mul' le_rfl (mul_le_mul' h2k le_rfl)).trans_eq ?_
    push_cast
    ring
  · intro n p q hpq s hs
    set N := ⌈T / τ⌉₊ with hNd
    obtain ⟨hN1, hN2⟩ := hceil T hT.le
    have hN : 0 < N := Nat.ceil_pos.2 (div_pos hT hτ)
    have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
    set h : ℝ := T / N with hhd
    have hh : 0 < h := div_pos hT hNr
    have hhτ : h ≤ τ := (div_le_iff₀ hNr).2 (by rw [mul_comm]; exact hN1)
    have hNh : (N : ℝ) * h = T := mul_div_cancel₀ _ hNr.ne'
    set B : ℝ≥0∞ := Cs n p q * (2 ^ N * c s) with hB
    -- the estimate on one piece
    have hpiece : ∀ k : Fin N, ∑ m ∈ Finset.range (n + 1),
        hessMixed (Ioo 0 h) p q ((p⁻¹).toReal / 2 - 1 / 2) m (A.shift (k * h))
          (timeShift (k * h) φ) s ≤ B := by
      intro k
      have hk0 : (0 : ℝ) ≤ k * h := by positivity
      have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast k.2
      have hkT : (k : ℝ) * h + h ≤ T := by
        rw [← hNh, ← add_one_mul]
        exact mul_le_mul_of_nonneg_right hkN hh.le
      have hweak : ∀ t ∈ Icc 0 h, IsWeakEnvelope K lam S (X (k * h + t) 0)
          (A.slice (k * h + t)) (dslice φ (k * h + t)) fun s => 2 * (2 ^ (k : ℕ) * c s) := by
        intro t ht
        have hmem : (k : ℝ) * h + t ∈ Icc 0 T :=
          ⟨add_nonneg hk0 ht.1, (add_le_add le_rfl ht.2).trans hkT⟩
        have hle : (k : ℝ) * h + t ≤ ((k + 1 : ℕ) : ℝ) * τ := by
          refine (add_le_add le_rfl ht.2).trans ?_
          rw [← add_one_mul, Nat.cast_add, Nat.cast_one]
          exact mul_le_mul_of_nonneg_left hhτ (by positivity)
        simpa only [pow_succ', mul_assoc] using henv (k + 1) _ hmem hle
      have hint : ∀ s ∈ Ioc 0 S,
          ∫⁻ t in Ioo 0 h, cSharp S (fun t => X (k * h + t)) (timeShift (k * h) φ) t s ≤ 1 := by
        intro s hs
        refine (global_piece_control hctl hsol hT hS hG hk0 hh hkT (hhτ.trans hτTs)
          (Ioc_subset_Icc_self hs)).trans ?_
        exact (ENNReal.ofReal_le_ofReal hε1).trans_eq ENNReal.ofReal_one
      have := hCs n p q hpq h _ _ _ (fun s => 2 ^ (k : ℕ) * c s) hh (hhτ.trans hτ1)
        (hsol.shift hk0 hh hkT) hweak hint s hs
      exact this.trans (mul_le_mul' le_rfl
        (mul_le_mul' (pow_le_pow_right₀ one_le_two k.2.le) le_rfl))
    -- one word
    have hword : ∀ m ∈ Finset.range (n + 1), ∀ J : Fin (m + 2) → Fin 2,
        ENNReal.ofReal (s ^ ((p⁻¹).toReal / 2 - 1 / 2 + m / 2 + 1)) *
          mixedNorm (Ioo 0 T) p q (covPath A φ s (List.ofFn J)) ≤ N * B := by
      intro m hm J
      have hJ : List.ofFn J ≠ [] := by simp
      refine global_mixed_partition hsol hT hS (Ioc_subset_Icc_self hs) hJ hpq hN
        (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hs.1 _)).ne' ENNReal.ofReal_ne_top fun k => ?_
      refine le_trans ?_ (hpiece k)
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) hm)
      exact mul_le_mul' le_rfl (Finset.single_le_sum (f := fun J : Fin (m + 2) → Fin 2 =>
        mixedNorm (Ioo 0 h) p q (covPath (A.shift (k * h)) (timeShift (k * h) φ) s
          (List.ofFn J))) (fun _ _ => zero_le) (Finset.mem_univ J))
    have hsum : ∑ m ∈ Finset.range (n + 1),
        hessMixed (Ioo 0 T) p q ((p⁻¹).toReal / 2 - 1 / 2) m A φ s ≤
          (∑ m ∈ Finset.range (n + 1), (2 : ℝ≥0∞) ^ (m + 2)) * (N * B) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun m hm => ?_
      unfold hessMixed
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun J _ => hword m hm J).trans_eq ?_
      simp
    -- the number of pieces
    have hcount : (N : ℝ≥0∞) * 2 ^ N ≤ 2 * ENNReal.ofReal (Real.exp (2 / τ * T)) := by
      have hx : 0 ≤ T / τ := div_nonneg hT.le hτ.le
      have h1 : (N : ℝ) ≤ Real.exp (T / τ) := hN2.trans (Real.add_one_le_exp _)
      have h2 := global_two_pow_le hN2 hx
      have h3 : (N : ℝ) * 2 ^ N ≤ 2 * Real.exp (2 / τ * T) := by
        refine (mul_le_mul h1 h2 (by positivity) (Real.exp_nonneg _)).trans_eq ?_
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
      have h4 := ENNReal.ofReal_le_ofReal h3
      rwa [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast] at h4
    refine hsum.trans ?_
    have hrw : (N : ℝ≥0∞) * B = N * 2 ^ N * (Cs n p q * c s) := by
      rw [hB]
      ring
    rw [hrw]
    refine (mul_le_mul' le_rfl (mul_le_mul' hcount le_rfl)).trans_eq ?_
    push_cast
    ring

end Magnetic
