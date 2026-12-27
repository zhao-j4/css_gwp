module

public import css_gwp.Conclusion.Defs
public import css_gwp.Magnetic.Analysis.WeakDeriv.Basic
public import css_gwp.Gauge.GaugeTransform.Regular
public import css_gwp.Picard.PathHelmholtz.Slice
import css_gwp.Conclusion.Smooth
import css_gwp.Conclusion.Strong
import css_gwp.Conclusion.GaugeDiff
import css_gwp.Conclusion.GaugeCauchy
import css_gwp.Conclusion.Approximation
import css_gwp.Introduction.WeakForm
import css_gwp.Difference.Uniqueness
import css_gwp.Picard.ConnBounds.Basic
import css_gwp.Picard.Path.Slices
import css_gwp.Caloric.Energy

/-!
# Section 11: smooth solutions in DeTurck gauge

Smooth solutions in DeTurck gauge whose data converge are Cauchy in `C_t([0, T] → 𝔈)`
(`dt_smooth_cauchy`). The solutions are transformed from caloric-temporal gauge, where the property
is `ct_energy_cauchy`, by gauge transformations which are Cauchy in `H²`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- A function in `H^∞` as a gauge function. -/
@[expose] noncomputable def hinfGauge (θ : Plane → ℝ) (h : Hinf θ) : Gauge where
  χ := θ
  dχ k x := fderiv ℝ θ x (e k)
  ddχ j k x := fderiv ℝ (fun y => fderiv ℝ θ y (e k)) x (e j)
  weak_d k := hasWeakDeriv_of_contDiffOn isOpen_univ
    (h.1.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn (e k)
  weak_dd j k := hasWeakDeriv_of_contDiffOn isOpen_univ
    (((h.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).of_le
      (WithTop.coe_le_coe.2 le_top)).contDiffOn (e j)
  memLp_d k := (h.dirD k).memLp_four_volume
  memLp_dd j k := ((h.dirD k).dirD j).2 []

/-- The norms in `gauge_diff` are bounded by the `H²` norm. -/
theorem hinfGauge_diff_le {θ θ' : Plane → ℝ} (h : Hinf θ) (h' : Hinf θ') :
    eLpNorm (fun x => (hinfGauge θ h).χ x - (hinfGauge θ' h').χ x) 2 volume +
        ∑ k, eLpNorm (fun x => (hinfGauge θ h).dχ k x - (hinfGauge θ' h').dχ k x) 2 volume +
        ∑ j, ∑ k, eLpNorm (fun x => (hinfGauge θ h).ddχ j k x - (hinfGauge θ' h').ddχ j k x)
          2 volume ≤
      4 * hNorm 2 (fun x => θ x - θ' x) := by
  have hd : ∀ {f g : Plane → ℝ}, Hinf f → Hinf g → ∀ k, (fun x => fderiv ℝ f x (e k) -
      fderiv ℝ g x (e k)) = fun x => fderiv ℝ (fun y => f y - g y) x (e k) := fun hf hg k => by
    funext x
    rw [fderiv_fun_sub (hf.1.differentiable (by simp) x) (hg.1.differentiable (by simp) x)]
    rfl
  have h0 : eLpNorm (fun x => θ x - θ' x) 2 volume ≤ hNorm 2 (fun x => θ x - θ' x) :=
    (AffineBounds.gradNorm_zero_eq 2 (fun x => θ x - θ' x)).ge.trans
      (Finset.single_le_sum (f := fun n => gradNorm n 2 fun x => θ x - θ' x)
        (fun _ _ => zero_le) (Finset.mem_range.2 (by norm_num : 0 < 3)))
  have h1 : ∑ k, eLpNorm (fun x => fderiv ℝ (fun y => θ y - θ' y) x (e k)) 2 volume ≤
      hNorm 2 (fun x => θ x - θ' x) := by
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun n => gradNorm n 2 fun x => θ x - θ' x)
        (fun _ _ => zero_le) (Finset.mem_range.2 (by norm_num : 1 < 3)))
    rw [gradNorm]
    exact (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ fun J => by
      simp [List.ofFn_succ, iterD]).symm
  have h2 : ∑ j, ∑ k, eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ (fun z => θ z - θ' z) y (e k))
      x (e j)) 2 volume ≤ hNorm 2 (fun x => θ x - θ' x) := by
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun n => gradNorm n 2 fun x => θ x - θ' x)
        (fun _ _ => zero_le) (Finset.mem_range.2 (by norm_num : 2 < 3)))
    rw [gradNorm, ← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (finTwoArrowEquiv (Fin 2)) _ _ fun J => by
      simp [List.ofFn_succ, iterD]).symm
  simp only [hinfGauge, hd h h', fun k => hd (h.dirD k) (h'.dirD k)]
  refine (add_le_add (add_le_add h0 h1) h2).trans ?_
  calc _ = 3 * hNorm 2 (fun x => θ x - θ' x) := by ring
    _ ≤ _ := by gcongr; norm_num

/-- The slices of `ctc_to_dt` are gauge transforms of the slices in caloric-temporal gauge. -/
theorem slice_gauge {lam T S : ℝ} (hS : 0 < S) {A : DConn} {φ : DSpace → ℂ}
    {X : ℝ → ℝ → FEConfig} (h : IsSmoothCT lam T S A φ X) {χ : HPlane → ℝ} {Y : ℝ → FEConfig}
    (hY : IsSmoothSolution lam T (dtConn (gaugePot A χ)) (gaugeΦ χ fun z => φ (0, z)) Y)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∀ k, (Y t).a k = fun x => (X t 0).a k x + fderiv ℝ (fun y : Plane => χ (t, y)) x (e k)) ∧
      (Y t).φ = gaugeΦ (fun x => χ (t, x)) (X t 0).φ := by
  have h0 : (0 : ℝ) ∈ Icc 0 S := left_mem_Icc.2 hS.le
  refine ⟨fun k => ?_, ?_⟩
  · rw [hY.slice_a t ht k, h.dp.slice_a t ht 0 h0 k]
    funext x
    fin_cases k <;> simp [dtConn, spConn, gaugePot, ex, e]
  · rw [hY.slice_φ t ht, h.dp.slice_φ t ht 0 h0]
    rfl

theorem dt_seq_cauchy {lam T S Γ : ℝ} (hlam : 0 < lam) (hT : 0 < T) (hS : 0 < S)
    {A : ℕ → DConn} {φ : ℕ → DSpace → ℂ} {X : ℕ → ℝ → ℝ → FEConfig} {X₀ : FEConfig}
    (h : IsSmoothCTSeq lam T S Γ A φ X X₀) {χ : ℕ → HPlane → ℝ} {Y : ℕ → ℝ → FEConfig}
    (hχ : ∀ n, IsGaugeToDT T (A n) (χ n))
    (hY : ∀ n, IsSmoothSolution lam T (dtConn (gaugePot (A n) (χ n)))
      (gaugeΦ (χ n) fun z => φ n (0, z)) (Y n)) :
    Tendsto (fun p : ℕ × ℕ => ⨆ t ∈ Icc 0 T, distE (Y p.1 t) (Y p.2 t)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := gauge_diff hlam
  set K : ℝ≥0∞ := (1 + ENNReal.ofReal (1 / 2 / S) + ENNReal.ofReal (1 / 2 / S)) ^ (1 / 2 : ℝ)
    with hK
  have hKt : K ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by finiteness)
  have hlim : Tendsto (fun p : ℕ × ℕ => (C : ℝ≥0∞) *
      ((⨆ t ∈ Icc 0 T, distE (X p.1 t 0) (X p.2 t 0)) + K * (4 * ⨆ t ∈ Icc 0 T,
        hNorm 2 (fun x : Plane => χ p.1 (t, x) - χ p.2 (t, x))))) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (a := K) (ENNReal.Tendsto.const_mul (a := 4)
      (ct_gauge_cauchy hlam hT hS h hχ) (Or.inr (by norm_num))) (Or.inr hKt)
    have h2 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞))
      ((ct_energy_cauchy hlam hT hS h).add h1) (Or.inr ENNReal.coe_ne_top)
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun p => iSup₂_le fun t ht => ?_
  have hE : ∀ n, (X n t 0).higgsEnergy lam ≤ ENNReal.ofReal (1 / 2 / S) := fun n =>
    (le_add_self.trans le_self_add).trans ((h.sol n).dp.mem t ht).le
  have hh : ∀ n, Hinf fun x : Plane => χ n (t, x) := fun n => (hχ n).path.slice hT t ht
  have hg : ∀ n, IsGaugeTransform (hinfGauge _ (hh n)) (X n t 0) (Y n t) := fun n => by
    obtain ⟨h1, h2⟩ := slice_gauge hS (h.sol n) (hY n) ht
    exact ⟨fun k => by rw [h1 k]; rfl, by rw [h2]; rfl⟩
  have h2 : ∀ n, MemLp (hinfGauge _ (hh n)).χ 2 volume := fun n => (hh n).2 []
  have h3 : ∀ n k, MemLp ((hinfGauge _ (hh n)).dχ k) 2 volume := fun n k =>
    ((hh n).dirD k).2 []
  refine (hC _ _ _ _ _ _ (hg p.1) (hg p.2) (h2 _) (h2 _) (h3 _) (h3 _)).trans ?_
  gcongr
  · exact le_iSup₂ (f := fun t _ => distE (X p.1 t 0) (X p.2 t 0)) t ht
  · rw [hK]
    gcongr
    exacts [hE _, hE _]
  · refine (hinfGauge_diff_le (hh p.1) (hh p.2)).trans ?_
    gcongr
    exact le_iSup₂ (f := fun t _ => hNorm 2 (fun x : Plane => χ p.1 (t, x) - χ p.2 (t, x))) t ht

/-- Smooth solutions in DeTurck gauge whose data converge are Cauchy in `C_t([0, T] → 𝔈)`. -/
theorem dt_smooth_cauchy {lam T Γ : ℝ} (hlam : 0 < lam) (hT : 0 < T) {a : ℕ → Pot}
    {φ : ℕ → HPlane → ℂ} {Y : ℕ → ℝ → FEConfig} {X₀ : FEConfig}
    (h : ∀ n, IsSmoothSolution lam T (dtConn (a n)) (φ n) (Y n)) (hc : ∀ n, (Y n 0).IsCoulomb)
    (hG : ∀ n, eLpNorm (Y n 0).G ⊤ volume ≤ ENNReal.ofReal Γ)
    (h0 : Tendsto (fun n => distE (Y n 0) X₀) atTop (𝓝 0)) :
    Tendsto (fun p : ℕ × ℕ => ⨆ t ∈ Icc 0 T, distE (Y p.1 t) (Y p.2 t)) atTop (𝓝 0) := by
  have h00 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  obtain ⟨S, hS, hm⟩ := X₀.exists_memE (one_half_pos (α := ℝ)) lam
  obtain ⟨m, hm⟩ := eventually_atTop.1 (eventually_memE (hm S hS le_rfl) h0)
  choose A ψ X hX hX0 using fun n : ℕ => exists_smooth_ct (T := T) hlam hT hS
    ((h (n + m)).smooth_slice 0 h00) (hc (n + m)) (hm _ (Nat.le_add_left _ _))
  choose χ Z hχ hZ hZ0 _ using fun n => ctc_to_dt hlam hT hS (hX n)
  have hu : ∀ n, ∀ t ∈ Icc 0 T, (Z n t).Equiv (Y (n + m) t) := fun n =>
    unconditional_uniqueness hT.le (hZ n).isSolutionDT (h (n + m)).isSolutionDT
      ((hZ0 n).trans (hX0 n))
  have hseq : IsSmoothCTSeq lam T S Γ A ψ X X₀ :=
    ⟨hX, fun n => by rw [eLpNorm_congr_ae (hX0 n).G_ae_eq]; exact hG _,
      ((tendsto_add_atTop_iff_nat m).2 h0).congr fun n => (distE_congr_left (hX0 n) _).symm⟩
  have key := dt_seq_cauchy hlam hT hS hseq hχ hZ
  refine tendsto_pair_of_shift (F := fun n k => ⨆ t ∈ Icc 0 T, distE (Y n t) (Y k t)) m
    (key.congr fun p => iSup_congr fun t => iSup_congr fun ht => ?_)
  rw [distE_congr_left (hu _ t ht), distE_congr_right _ (hu _ t ht)]

end Magnetic
