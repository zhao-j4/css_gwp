module

public import css_gwp.Paradifferential.HeatParam.Words
public import css_gwp.Paradifferential.HeatBox
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Estimates for the Picard iteration of `exists_heat_param`

The iteration `∂_s v^{n+1} = Δv^{n+1} + b^k ∂_k v^n + c v^n + f` with zero data, and summable bounds
for all derivatives of the increments `v^{n+1} - v^n`: the energy estimate `heat_box_energy` for the
derivatives in `t` and `x`, then the equation for the derivatives in `s`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace Magnetic.HeatParam

variable {T S : ℝ}

variable {T S : ℝ}

/-- The terms of first and zeroth order. -/
noncomputable def lower (T S : ℝ) (b : Fin 2 → DSpace → ℂ) (c g : DSpace → ℂ) (z : DSpace) : ℂ :=
  b 0 z * dBox T S (xi 0) g z + b 1 z * dBox T S (xi 1) g z + c z * g z

/-- The terms of first and zeroth order define an element of `HinfBox`. -/
theorem hinfBox_lower (hT : 0 < T) (hS : 0 < S) {b : Fin 2 → DSpace → ℂ}
    (hb : ∀ k, CbBox T S (b k)) {c g : DSpace → ℂ} (hc : CbBox T S c) (hg : HinfBox T S g) :
    HinfBox T S (lower T S b c g) :=
  ((hinfBox_mul hT hS (hb 0) (hg.dBox hT hS _)).add
    (hinfBox_mul hT hS (hb 1) (hg.dBox hT hS _))).add (hinfBox_mul hT hS hc hg)

/-- The Laplacian in terms of `bD`, on the open box. -/
theorem lap_eq_bD {h : DSpace → ℂ} {z : DSpace} (hz : z ∈ dbox T S) :
    lap dx h z = bD T S [xi 0, xi 0] h z + bD T S [xi 1, xi 1] h z := by
  have key : ∀ j : Fin 2, bD T S [xi j, xi j] h z =
      fderiv ℝ (fun y => fderiv ℝ h y (dx j)) z (dx j) := by
    intro j
    have h1 : dBox T S (xi j) h =ᶠ[𝓝 z] fun y => fderiv ℝ h y (dx j) := by
      filter_upwards [(isOpen_dbox T S).mem_nhds hz] with y hy using dBox_eq _ hy
    change dBox T S (xi j) (dBox T S (xi j) h) z = _
    rw [dBox_eq _ hz, h1.fderiv_eq]
    rfl
  unfold lap
  rw [Fin.sum_univ_two, key, key]

/-- The equation `∂_s w = Δw + g` in terms of `bD`, up to the boundary. -/
theorem eqOn_of_heat (hT : 0 < T) (hS : 0 < S) {w g : DSpace → ℂ} (hw : HinfBox T S w)
    (hg : HinfBox T S g) (h : ∀ z ∈ dbox T S, fderiv ℝ w z ds = lap dx w z + g z) :
    EqOn (bD T S [none] w)
      (fun z => bD T S [xi 0, xi 0] w z + bD T S [xi 1, xi 1] w z + g z) (dboxClosed T S) := by
  refine eqOn_closed hT hS (hinfBox_bD hT hS hw _).1.continuousOn
    ((((hinfBox_bD hT hS hw _).add (hinfBox_bD hT hS hw _)).add hg).1.continuousOn) fun z hz => ?_
  have h1 : bD T S [none] w z = fderiv ℝ w z ds := dBox_eq none hz
  rw [h1, h z hz, lap_eq_bD hz]

/-- Derivatives of the equation `∂_s w = Δw + g`. -/
theorem eqOn_bD_heat (hT : 0 < T) (hS : 0 < S) {w g : DSpace → ℂ} (hw : HinfBox T S w)
    (hg : HinfBox T S g) (heq : EqOn (bD T S [none] w)
      (fun z => bD T S [xi 0, xi 0] w z + bD T S [xi 1, xi 1] w z + g z) (dboxClosed T S))
    (J : List Idx) : EqOn (bD T S (J ++ [none]) w)
      (fun z => bD T S (J ++ [xi 0, xi 0]) w z + bD T S (J ++ [xi 1, xi 1]) w z + bD T S J g z)
      (dboxClosed T S) := by
  intro z hz
  have h0 := hinfBox_bD hT hS hw [xi 0, xi 0]
  have h1 := hinfBox_bD hT hS hw [xi 1, xi 1]
  rw [bD_append, bD_congr J heq hz, bD_add hT hS J (h0.add h1) hg hz]
  simp only
  rw [bD_add hT hS J h0 h1 hz]
  simp only [bD_append]

/-- The Leibniz estimate for all words of `W m k`. -/
theorem nm_bD_mul_le_W (hT : 0 < T) (hS : 0 < S) {a : DSpace → ℂ} (ha : CbBox T S a) (m k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ J ∈ W m k, ∀ g : DSpace → ℂ, HinfBox T S g →
      ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T,
        nm (bD T S J fun z => a z * g z) s t ≤ M * SW T S m k g s t := by
  choose M hM0 hM using fun J => nm_bD_mul_le hT hS J ha
  refine ⟨∑ J ∈ W m k, M J, Finset.sum_nonneg fun J _ => hM0 J, fun J hJ g hg s hs t ht => ?_⟩
  refine (hM J g hg s hs t ht).trans (mul_le_mul
    (Finset.single_le_sum (fun J _ => hM0 J) hJ) ?_ (SW_nonneg _ _ _ _ _)
    (Finset.sum_nonneg fun J _ => hM0 J))
  exact SW_mono (mem_W.1 hJ).1 (mem_W.1 hJ).2 g s t

/-- One more derivative in `s`, from the equation. -/
theorem SW_succ_le (hT : 0 < T) (hS : 0 < S) {b : Fin 2 → DSpace → ℂ}
    (hb : ∀ k, CbBox T S (b k)) {c : DSpace → ℂ} (hc : CbBox T S c) (m k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w g : DSpace → ℂ, HinfBox T S w → HinfBox T S g →
      EqOn (bD T S [none] w) (fun z => bD T S [xi 0, xi 0] w z + bD T S [xi 1, xi 1] w z +
        lower T S b c g z) (dboxClosed T S) → ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T,
      SW T S m (k + 1) w s t ≤
        (W m (k + 1)).card * (2 * SW T S (m + 2) k w s t + M * SW T S (m + 1) k g s t) := by
  obtain ⟨M0, h00, hM0⟩ := nm_bD_mul_le_W hT hS (hb 0) m k
  obtain ⟨M1, h10, hM1⟩ := nm_bD_mul_le_W hT hS (hb 1) m k
  obtain ⟨Mc, hc0, hMc⟩ := nm_bD_mul_le_W hT hS hc m k
  refine ⟨M0 + M1 + Mc, by positivity, fun w g hw hg heq s hs t ht => ?_⟩
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun J hJ => ?_
  rw [mem_W] at hJ
  have hw2 := SW_nonneg (T := T) (S := S) (m + 2) k w s t
  have hg1 := SW_nonneg (T := T) (S := S) (m + 1) k g s t
  have hM : 0 ≤ (M0 + M1 + Mc) * SW T S (m + 1) k g s t := mul_nonneg (by positivity) hg1
  rcases Nat.lt_or_ge (J.count none) (k + 1) with h | h
  · have := nm_le_SW (T := T) (S := S) (m := m + 2) (J := J) (by omega) (Nat.lt_succ_iff.1 h)
      w s t
    linarith
  have hmem : none ∈ J := List.count_pos_iff.1 (by omega)
  set J' := J.erase none with hJ'
  have hperm : J.Perm (J' ++ [none]) :=
    (List.perm_cons_erase hmem).trans (List.perm_append_comm (l₁ := [none]))
  have hcount : J'.count none = k := by
    rw [hJ', List.count_erase_self]
    omega
  have hlen : J'.length + 1 ≤ m := by
    rw [hJ', List.length_erase_of_mem hmem]
    have := List.length_pos_of_mem hmem
    omega
  have hJW : J' ∈ W m k := mem_W.2 ⟨by omega, hcount.le⟩
  have hG := hinfBox_lower hT hS hb hc hg
  rw [nm_congr ((bD_perm hT hS hw hperm).trans (eqOn_bD_heat hT hS hw hG heq J')) hs ht]
  have hx : ∀ j : Fin 2, nm (bD T S (J' ++ [xi j, xi j]) w) s t ≤ SW T S (m + 2) k w s t := by
    intro j
    refine nm_le_SW ?_ ?_ w s t
    · rw [List.length_append]; exact Nat.add_le_add_right (by omega) 2
    · rw [List.count_append, hcount]; simp
  have hP : ∀ j : Fin 2, HinfBox T S fun z => b j z * dBox T S (xi j) g z :=
    fun j => hinfBox_mul hT hS (hb j) (hg.dBox hT hS _)
  have hQ : HinfBox T S fun z => c z * g z := hinfBox_mul hT hS hc hg
  have hlow : nm (bD T S J' (lower T S b c g)) s t ≤ (M0 + M1 + Mc) * SW T S (m + 1) k g s t := by
    have heq' : EqOn (bD T S J' (lower T S b c g))
        (fun z => bD T S J' (fun z => b 0 z * dBox T S (xi 0) g z) z +
          bD T S J' (fun z => b 1 z * dBox T S (xi 1) g z) z +
          bD T S J' (fun z => c z * g z) z) (dboxClosed T S) := by
      intro z hz
      refine (bD_add hT hS J' ((hP 0).add (hP 1)) hQ hz).trans ?_
      simp only
      rw [bD_add hT hS J' (hP 0) (hP 1) hz]
    have hd : ∀ j : Fin 2, SW T S m k (dBox T S (xi j) g) s t ≤ SW T S (m + 1) k g s t :=
      fun j => (SW_dBox_le m k (xi j) g s t).trans (SW_mono le_rfl (by simp) g s t)
    have h0 := (hM0 J' hJW _ (hg.dBox hT hS (xi 0)) s hs t ht).trans
      (mul_le_mul_of_nonneg_left (hd 0) h00)
    have h1 := (hM1 J' hJW _ (hg.dBox hT hS (xi 1)) s hs t ht).trans
      (mul_le_mul_of_nonneg_left (hd 1) h10)
    have h2 := (hMc J' hJW g hg s hs t ht).trans
      (mul_le_mul_of_nonneg_left (SW_mono (Nat.le_succ m) le_rfl g s t) hc0)
    rw [nm_congr heq' hs ht, add_mul, add_mul]
    have e0 := hinfBox_bD hT hS (hP 0) J'
    have e1 := hinfBox_bD hT hS (hP 1) J'
    refine (nm_add_le hT hS (e0.add e1) (hinfBox_bD hT hS hQ J') hs ht).trans
      (add_le_add ((nm_add_le hT hS e0 e1 hs ht).trans (add_le_add h0 h1)) h2)
  have e0 := hinfBox_bD hT hS hw (J' ++ [xi 0, xi 0])
  have e1 := hinfBox_bD hT hS hw (J' ++ [xi 1, xi 1])
  refine (nm_add_le hT hS (e0.add e1) (hinfBox_bD hT hS hG J') hs ht).trans ?_
  have := (nm_add_le hT hS e0 e1 hs ht).trans (add_le_add (hx 0) (hx 1))
  linarith

/-- The energy estimate for the derivatives in `t` and `x`. -/
theorem SW_energy (hT : 0 < T) (hS : 0 < S) {b : Fin 2 → DSpace → ℂ}
    (hb : ∀ k, CbBox T S (b k)) {c : DSpace → ℂ} (hc : CbBox T S c) (m : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ w g : DSpace → ℂ, HinfBox T S w → HinfBox T S g →
      (∀ y ∈ Icc 0 T ×ˢ (univ : Set Plane), w (0, y) = 0) →
      EqOn (bD T S [none] w) (fun z => bD T S [xi 0, xi 0] w z + bD T S [xi 1, xi 1] w z +
        lower T S b c g z) (dboxClosed T S) → ∀ h : ℝ → ℝ, Continuous h → ∀ t ∈ Icc 0 T,
      (∀ r ∈ Icc 0 S, SW T S m 0 g r t ^ 2 ≤ h r) → ∀ s ∈ Icc 0 S,
      SW T S m 0 w s t ^ 2 ≤ L * ∫ r in (0 : ℝ)..s, h r := by
  obtain ⟨C, hC⟩ := heat_box_energy hT hS
  set q : DSpace → ℂ := fun z => c z - (dBox T S (xi 0) (b 0) z + dBox T S (xi 1) (b 1) z) with hq
  have hqb : CbBox T S q := hc.sub (((hb 0).dBox hT hS _).add ((hb 1).dBox hT hS _))
  obtain ⟨M0, h00, hM0⟩ := nm_bD_mul_le_W hT hS (hb 0) m 0
  obtain ⟨M1, h10, hM1⟩ := nm_bD_mul_le_W hT hS (hb 1) m 0
  obtain ⟨Mq, hq0, hMq⟩ := nm_bD_mul_le_W hT hS hqb m 0
  set M := M0 + M1 + Mq with hM
  set N : ℝ := ((W m 0).card : ℝ) with hN
  refine ⟨N ^ 2 * (C * (3 * M ^ 2)), by positivity, fun w g hw hg h0 heq h hh t ht hbd s hs => ?_⟩
  have hh0 : ∀ r ∈ Icc 0 S, 0 ≤ h r := fun r hr => (sq_nonneg _).trans (hbd r hr)
  have hI : 0 ≤ ∫ r in (0 : ℝ)..s, h r :=
    intervalIntegral.integral_nonneg hs.1 fun r hr => hh0 r ⟨hr.1, hr.2.trans hs.2⟩
  have hJ : ∀ J ∈ W m 0, nm (bD T S J w) s t ^ 2 ≤
      C * (3 * M ^ 2) * ∫ r in (0 : ℝ)..s, h r := by
    intro J hJW
    have hnone : none ∉ J := List.count_eq_zero.1 (Nat.le_zero.1 (mem_W.1 hJW).2)
    set P : Fin 2 → DSpace → ℂ := fun k z => b k z * g z with hPdef
    set Q : DSpace → ℂ := fun z => q z * g z with hQdef
    have hP : ∀ k, HinfBox T S (P k) := fun k => hinfBox_mul hT hS (hb k) hg
    have hQ : HinfBox T S Q := hinfBox_mul hT hS hqb hg
    have hdP : ∀ k : Fin 2, HinfBox T S (dBox T S (xi k) (P k)) := fun k => (hP k).dBox hT hS _
    have hG := hinfBox_lower hT hS hb hc hg
    have hlow : EqOn (lower T S b c g)
        (fun z => dBox T S (xi 0) (P 0) z + dBox T S (xi 1) (P 1) z + Q z) (dboxClosed T S) := by
      intro z hz
      have h0' := dBox_mul hT hS (xi 0) (hb 0).1 hg hz
      have h1' := dBox_mul hT hS (xi 1) (hb 1).1 hg hz
      simp only [lower, hPdef, hQdef, hq]
      rw [h0', h1']
      ring
    have hmain : EqOn (bD T S [none] (bD T S J w))
        (fun z => bD T S [xi 0, xi 0] (bD T S J w) z + bD T S [xi 1, xi 1] (bD T S J w) z +
          (dBox T S (xi 0) (bD T S J (P 0)) z + dBox T S (xi 1) (bD T S J (P 1)) z) +
          bD T S J Q z) (dboxClosed T S) := by
      intro z hz
      have h1 : bD T S [none] (bD T S J w) z = bD T S (J ++ [none]) w z := by
        rw [← bD_append]
        exact bD_perm hT hS hw (List.perm_append_comm (l₁ := [none])) hz
      have h2 : ∀ j : Fin 2, bD T S (J ++ [xi j, xi j]) w z =
          bD T S [xi j, xi j] (bD T S J w) z := by
        intro j
        rw [← bD_append [xi j, xi j]]
        exact bD_perm hT hS hw List.perm_append_comm hz
      have h3 : ∀ k : Fin 2, bD T S J (dBox T S (xi k) (P k)) z =
          dBox T S (xi k) (bD T S J (P k)) z := by
        intro k
        have : bD T S J (dBox T S (xi k) (P k)) = bD T S (J ++ [xi k]) (P k) := by
          rw [bD_append]; rfl
        rw [this]
        exact bD_perm hT hS (hP k) (List.perm_append_comm (l₂ := [xi k])) hz
      have h4 : bD T S J (lower T S b c g) z = dBox T S (xi 0) (bD T S J (P 0)) z +
          dBox T S (xi 1) (bD T S J (P 1)) z + bD T S J Q z := by
        rw [bD_congr J hlow hz, bD_add hT hS J ((hdP 0).add (hdP 1)) hQ hz]
        simp only
        rw [bD_add hT hS J (hdP 0) (hdP 1) hz]
        simp only [h3]
      have h5 := eqOn_bD_heat hT hS hw hG heq J hz
      simp only at h5 ⊢
      rw [h1, h5, h2, h2, h4]
      ring
    have hen := hC (bD T S J w) (bD T S J Q) (fun k => bD T S J (P k)) (hinfBox_bD hT hS hw J)
      (hinfBox_bD hT hS hQ J) (fun k => hinfBox_bD hT hS (hP k) J)
      (bD_zero_data hT hS hw h0 J hnone) (fun z hz => by
        have h1 : bD T S [none] (bD T S J w) z = fderiv ℝ (bD T S J w) z ds := dBox_eq none hz
        have h2 : ∀ k : Fin 2, dBox T S (xi k) (bD T S J (P k)) z =
            fderiv ℝ (bD T S J (P k)) z (dx k) := fun k => dBox_eq _ hz
        rw [← h1, hmain (dbox_subset_closed T S hz), lap_eq_bD hz, Fin.sum_univ_two,
          ← h2, ← h2]) s hs t ht
    have hint : ∀ r ∈ Ioo 0 s,
        (∑ k, eLpNorm (fun x : Plane => bD T S J (P k) (r, (t, x))) 2 volume ^ 2 +
          eLpNorm (fun x : Plane => bD T S J Q (r, (t, x))) 2 volume ^ 2) ≤
        ENNReal.ofReal (3 * M ^ 2 * h r) := by
      intro r hr
      have hrS : r ∈ Icc 0 S := ⟨hr.1.le, hr.2.le.trans hs.2⟩
      have hsw := SW_nonneg (T := T) (S := S) m 0 g r t
      have hle : ∀ (F : DSpace → ℂ) (M' : ℝ), HinfBox T S F → 0 ≤ M' → M' ≤ M →
          nm F r t ≤ M' * SW T S m 0 g r t → eLpNorm (fun x : Plane => F (r, (t, x))) 2 volume ^ 2
            ≤ ENNReal.ofReal (M ^ 2 * h r) := by
        intro F M' hF hM'0 hM' hFle
        rw [← ofReal_nm hT hS hF hrS ht, ← ENNReal.ofReal_pow (nm_nonneg _ _ _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : nm F r t ≤ M * SW T S m 0 g r t :=
          hFle.trans (mul_le_mul_of_nonneg_right hM' hsw)
        refine (pow_le_pow_left₀ (nm_nonneg _ _ _) h1 2).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (hbd r hrS) (sq_nonneg _)
      have e0 := hle _ M0 (hinfBox_bD hT hS (hP 0) J) h00 (by linarith)
        (hM0 J hJW g hg r hrS t ht)
      have e1 := hle _ M1 (hinfBox_bD hT hS (hP 1) J) h10 (by linarith)
        (hM1 J hJW g hg r hrS t ht)
      have e2 := hle _ Mq (hinfBox_bD hT hS hQ J) hq0 (by linarith) (hMq J hJW g hg r hrS t ht)
      rw [Fin.sum_univ_two]
      refine (add_le_add (add_le_add e0 e1) e2).trans (le_of_eq ?_)
      have hx : 0 ≤ M ^ 2 * h r := mul_nonneg (sq_nonneg _) (hh0 r hrS)
      rw [← ENNReal.ofReal_add hx hx, ← ENNReal.ofReal_add (add_nonneg hx hx) hx]
      congr 1
      ring
    have hle : ∫⁻ r in Ioo 0 s,
        (∑ k, eLpNorm (fun x : Plane => bD T S J (P k) (r, (t, x))) 2 volume ^ 2 +
          eLpNorm (fun x : Plane => bD T S J Q (r, (t, x))) 2 volume ^ 2) ≤
        ENNReal.ofReal (3 * M ^ 2 * ∫ r in (0 : ℝ)..s, h r) := by
      refine (setLIntegral_mono' measurableSet_Ioo hint).trans_eq ?_
      have hi : IntegrableOn (fun r => 3 * M ^ 2 * h r) (Ioo 0 s) :=
        ((continuous_const.mul hh).integrableOn_Icc (a := 0) (b := s)).mono_set
          Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        ((ae_restrict_mem measurableSet_Ioo).mono fun r hr =>
          mul_nonneg (by positivity) (hh0 r ⟨hr.1.le, hr.2.le.trans hs.2⟩)),
        intervalIntegral.integral_of_le hs.1, ← integral_Ioc_eq_integral_Ioo,
        integral_const_mul]
    have htot := hen.trans (mul_le_mul_right hle (C : ℝ≥0∞))
    rw [← ofReal_nm hT hS (hinfBox_bD hT hS hw J) hs ht, ← ENNReal.ofReal_pow (nm_nonneg _ _ _),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)] at htot
    have h3 : 0 ≤ (C : ℝ) * (3 * M ^ 2 * ∫ r in (0 : ℝ)..s, h r) :=
      mul_nonneg C.2 (mul_nonneg (by positivity) hI)
    rw [ENNReal.ofReal_le_ofReal_iff h3] at htot
    exact htot.trans_eq (by ring)
  set X := C * (3 * M ^ 2) * ∫ r in (0 : ℝ)..s, h r with hX
  have hX0 : 0 ≤ X := mul_nonneg (mul_nonneg C.2 (by positivity)) hI
  have hsum : SW T S m 0 w s t ≤ N * Real.sqrt X := by
    rw [hN, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun J hJW => Real.le_sqrt_of_sq_le (hJ J hJW)
  refine (pow_le_pow_left₀ (SW_nonneg _ _ _ _ _) hsum 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt hX0, hX]
  ring

/-- `∑ (xⁿ / n!)^{1/2}` converges. -/
theorem summable_sqrt_pow_div_factorial {A x : ℝ} (hA : 0 ≤ A) (hx : 0 ≤ x) :
    Summable fun n : ℕ => Real.sqrt (A * x ^ n / n.factorial) := by
  have h1 : Summable fun n : ℕ => (A * ((4 * x) ^ n / n.factorial) + (1 / 4 : ℝ) ^ n) / 2 :=
    (((Real.summable_pow_div_factorial (4 * x)).mul_left A).add
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))).div_const 2
  refine h1.of_nonneg_of_le (fun n => Real.sqrt_nonneg _) fun n => ?_
  have ha : 0 ≤ A * ((4 * x) ^ n / n.factorial) :=
    mul_nonneg hA (div_nonneg (pow_nonneg (by linarith) n) (Nat.cast_nonneg _))
  have hb : (0 : ℝ) ≤ (1 / 4) ^ n := pow_nonneg (by norm_num) n
  have hab : A * x ^ n / n.factorial = A * ((4 * x) ^ n / n.factorial) * (1 / 4) ^ n := by
    have : (4 : ℝ) ^ n * (1 / 4) ^ n = 1 := by
      rw [← mul_pow]; norm_num
    rw [mul_pow]
    linear_combination (-(A * x ^ n / n.factorial)) * this
  rw [hab, Real.sqrt_le_left (by positivity)]
  nlinarith [sq_nonneg (A * ((4 * x) ^ n / n.factorial) - (1 / 4) ^ n)]

/-- The Picard iteration. -/
theorem exists_iterates (hT : 0 < T) (hS : 0 < S) {b : Fin 2 → DSpace → ℂ}
    (hb : ∀ k, CbBox T S (b k)) {c f : DSpace → ℂ} (hc : CbBox T S c) (hf : HinfBox T S f) :
    ∃ v : ℕ → DSpace → ℂ, (∀ n, HinfBox T S (v n)) ∧
      (∀ n, ∀ y ∈ Icc 0 T ×ˢ (univ : Set Plane), v n (0, y) = 0) ∧
      ∀ n, ∀ z ∈ dbox T S, fderiv ℝ (v (n + 1)) z ds =
        lap dx (v (n + 1)) z + (lower T S b c (v n) z + f z) := by
  have hsrc : ∀ g : {g : DSpace → ℂ // HinfBox T S g},
      HinfBox T S fun z => lower T S b c g.1 z + f z :=
    fun g => (hinfBox_lower hT hS hb hc g.2).add hf
  have h00 : HinfBox T S fun _ : DSpace => (0 : ℂ) :=
    (hf.sub hf).congr fun z _ => (sub_self (f z)).symm
  choose Φ hΦ hΦ0 hΦe using fun g => exists_heat_box hT hS (hsrc g)
  let V : ℕ → {g : DSpace → ℂ // HinfBox T S g} := fun n =>
    (fun p => ⟨Φ p, hΦ p⟩)^[n] ⟨fun _ => 0, h00⟩
  have hV : ∀ n, (V (n + 1)).1 = Φ (V n) := fun n => by
    simp only [V, Function.iterate_succ_apply']
  refine ⟨fun n => (V n).1, fun n => (V n).2, fun n => ?_, fun n z hz => ?_⟩
  · cases n with
    | zero => exact fun _ _ => rfl
    | succ n =>
      simp only [hV]
      exact hΦ0 _
  · simp only [hV]
    exact hΦe _ z hz

/-- Summable bounds for all derivatives of the increments. -/
theorem exists_summable_SW (hT : 0 < T) (hS : 0 < S) {b : Fin 2 → DSpace → ℂ}
    (hb : ∀ k, CbBox T S (b k)) {c : DSpace → ℂ} (hc : CbBox T S c) (d : ℕ → DSpace → ℂ)
    (hd : ∀ n, HinfBox T S (d n))
    (hd0 : ∀ n, ∀ y ∈ Icc 0 T ×ˢ (univ : Set Plane), d n (0, y) = 0)
    (heqd : ∀ n, EqOn (bD T S [none] (d (n + 1)))
      (fun z => bD T S [xi 0, xi 0] (d (n + 1)) z + bD T S [xi 1, xi 1] (d (n + 1)) z +
        lower T S b c (d n) z) (dboxClosed T S)) (k m : ℕ) :
    ∃ a : ℕ → ℝ, Summable a ∧ ∀ n, ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T,
      SW T S m k (d n) s t ≤ a n := by
  induction k generalizing m with
    | zero =>
      obtain ⟨L, hL0, hL⟩ := SW_energy hT hS hb hc m
      obtain ⟨A, hA0, hA⟩ := SW_bound hT hS (hd 0) m 0
      have key : ∀ n : ℕ, ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T,
          SW T S m 0 (d n) s t ^ 2 ≤ A ^ 2 * (L * s) ^ n / n.factorial := by
        intro n
        induction n with
        | zero =>
          intro s hs t ht
          simpa using pow_le_pow_left₀ (SW_nonneg _ _ _ _ _) (hA s hs t ht) 2
        | succ n ih =>
          intro s hs t ht
          have hcont : Continuous fun r : ℝ => A ^ 2 * (L * r) ^ n / n.factorial := by fun_prop
          refine (hL (d (n + 1)) (d n) (hd _) (hd n) (hd0 _) (heqd n) _ hcont t ht
            (fun r hr => ih r hr t ht) s hs).trans_eq ?_
          have hint : ∫ r in (0 : ℝ)..s, A ^ 2 * (L * r) ^ n / n.factorial =
              A ^ 2 * L ^ n / n.factorial * (s ^ (n + 1) / (n + 1)) := by
            have : (fun r : ℝ => A ^ 2 * (L * r) ^ n / n.factorial) =
                fun r => A ^ 2 * L ^ n / n.factorial * r ^ n := by
              funext r
              rw [mul_pow]
              ring
            rw [this, intervalIntegral.integral_const_mul, integral_pow]
            simp
          rw [hint, Nat.factorial_succ]
          have h1 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
          have h2 : (n : ℝ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
          push_cast
          field_simp
          ring
      refine ⟨fun n => Real.sqrt (A ^ 2 * (L * S) ^ n / n.factorial),
        summable_sqrt_pow_div_factorial (sq_nonneg A) (mul_nonneg hL0 hS.le),
        fun n s hs t ht => Real.le_sqrt_of_sq_le ((key n s hs t ht).trans ?_)⟩
      have h1 : 0 ≤ L * s := mul_nonneg hL0 hs.1
      gcongr
      exact hs.2
    | succ k ih =>
      obtain ⟨a, ha, hab⟩ := ih (m + 2)
      obtain ⟨a', ha', hab'⟩ := ih (m + 1)
      obtain ⟨M, hM0, hM⟩ := SW_succ_le hT hS hb hc m k
      obtain ⟨B, -, hB⟩ := SW_bound hT hS (hd 0) m (k + 1)
      set N : ℝ := ((W m (k + 1)).card : ℝ) with hN
      let E : ℕ → ℝ := fun n => Nat.casesOn n B fun n => N * (2 * a (n + 1) + M * a' n)
      refine ⟨E, ?_, fun n s hs t ht => ?_⟩
      · refine (summable_nat_add_iff 1).1 ?_
        exact ((((summable_nat_add_iff 1).2 ha).mul_left 2).add (ha'.mul_left M)).mul_left N
      · cases n with
        | zero => exact hB s hs t ht
        | succ n =>
          refine (hM _ _ (hd _) (hd n) (heqd n) s hs t ht).trans ?_
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _)
          · exact mul_le_mul_of_nonneg_left (hab _ s hs t ht) zero_le_two
          · exact mul_le_mul_of_nonneg_left (hab' _ s hs t ht) hM0

end Magnetic.HeatParam

