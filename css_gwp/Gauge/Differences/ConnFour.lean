module

public import css_gwp.Gauge.Differences.Basic
import css_gwp.Gauge.Differences.L4
import css_gwp.Picard.PathHelmholtz
import css_gwp.Tension.TimeRegularity.Elec
import css_gwp.Paradifferential.Box.Slices
import css_gwp.Magnetic.Covariant.Iterated

/-!
# Proposition 7.6, (7.14): the time derivative of `‖δA_x(S)‖²_{L⁴}`
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

open GaugeDiff

/-- The increment of a path in `L²`, when its time derivative is bounded in `L²`. -/
theorem eLpNorm_increment_le {T : ℝ} {F G : HPlane → ℝ}
    (hF : ContinuousOn F (Icc 0 T ×ˢ univ)) (hG : ContinuousOn G (Icc 0 T ×ˢ univ))
    (hd : ∀ r ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => F (r, x)) (G (r, x)) r)
    {t t₀ : ℝ} (ht : t ∈ Icc 0 T) (ht₀ : t₀ ∈ Icc 0 T) {M : ℝ≥0∞}
    (hM : ∀ r ∈ Ioo (min t₀ t) (max t₀ t), eLpNorm (fun x => G (r, x)) 2 volume ≤ M) :
    eLpNorm (fun x => F (t, x) - F (t₀, x)) 2 volume ≤ M * ENNReal.ofReal |t - t₀| := by
  set a := min t₀ t with ha
  set b := max t₀ t with hb
  have hab : a ≤ b := min_le_max
  have ha0 : 0 ≤ a := le_min ht₀.1 ht.1
  have hbT : b ≤ T := max_le ht₀.2 ht.2
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha0 hbT
  have hc : ∀ {H : HPlane → ℝ}, ContinuousOn H (Icc 0 T ×ˢ univ) → ∀ x,
      ContinuousOn (fun r => H (r, x)) (Icc a b) := fun hH x =>
    hH.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr => ⟨hsub hr, mem_univ x⟩
  have hsl : ∀ r ∈ Icc 0 T, Continuous fun x => F (r, x) := fun r hr =>
    hF.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨hr, mem_univ x⟩
  have hkh : ∀ x, ‖F (t, x) - F (t₀, x)‖ₑ ≤ ∫⁻ r in Ioc a b, ‖G (r, x)‖ₑ := by
    intro x
    have h1 : ∫ r in a..b, G (r, x) = F (b, x) - F (a, x) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hc hF x)
        (fun r hr => hd r ⟨ha0.trans_lt hr.1, hr.2.trans_le hbT⟩ x)
        ((hc hG x).intervalIntegrable_of_Icc hab)
    have h2 : ‖F (t, x) - F (t₀, x)‖ₑ = ‖F (b, x) - F (a, x)‖ₑ := by
      rcases le_total t₀ t with h | h
      · rw [ha, hb, min_eq_left h, max_eq_right h]
      · rw [ha, hb, min_eq_right h, max_eq_left h, ← eNorm_neg, neg_sub]
    rw [h2, ← h1, intervalIntegral.integral_of_le hab]
    exact eNorm_integral_le_lintegral_eNorm _
  have h := eLpNorm_two_le_of_le_lintegral (h := G) (k := fun x => F (t, x) - F (t₀, x))
    (hG.mono (prod_mono hsub Subset.rfl))
    ((hsl t ht).sub (hsl t₀ ht₀)).aestronglyMeasurable hkh hM
  rwa [hb, ha, max_sub_min_eq_abs] at h

/-! ### The path `δA_k(t, S)` -/

/-- The properties of the path `F(t, x) = δA_k(t, x, S)`, with time derivative
`G = δF_{tk}(S)` and space derivatives `P_j = δ∂_j A_k(S)`. -/
structure TopDiffData (T : ℝ) (F G : HPlane → ℝ) (P : Fin 2 → HPlane → ℝ) : Prop where
  /-- `F` is smooth on the closed slab. -/
  smooth : ContDiffOn ℝ ∞ F (Icc 0 T ×ˢ univ)
  /-- `G` is continuous on the closed slab. -/
  cont : ContinuousOn G (Icc 0 T ×ˢ univ)
  /-- The slices of `F` are smooth. -/
  slice : ∀ r ∈ Icc 0 T, ContDiff ℝ ∞ fun x => F (r, x)
  /-- The slices of `F` belong to `L⁴`. -/
  memLp : ∀ r ∈ Icc 0 T, MemLp (fun x => F (r, x)) 4 volume
  /-- `∂_j F = P_j`. -/
  fderiv_slice : ∀ r ∈ Icc 0 T, ∀ j x, fderiv ℝ (fun y => F (r, y)) x (e j) = P j (r, x)
  /-- `∂_t F = G`. -/
  deriv : ∀ r ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => F (r, x)) (G (r, x)) r
  /-- Each `P_j` is a smooth path in `H^∞`. -/
  hinf : ∀ j, HinfPath T (P j)

/-- In the interior of the time interval, `G` is the difference of the electric fields. -/
theorem topDiff_elec {lam T S : ℝ} {A A' : DConn} {φ φ' : DSpace → ℂ} {X X' : ℝ → ℝ → FEConfig}
    (h : IsSmoothDP lam T S A φ X) (h' : IsSmoothDP lam T S A' φ' X') (hS : 0 < S)
    (k : Fin 2) {r : ℝ} (hr : r ∈ Ioo 0 T) :
    (fun x => elecBox T S A k (S, (r, x)) - elecBox T S A' k (S, (r, x))) =
      fun x => A.elec r S k x - A'.elec r S k x := by
  have hSI : S ∈ Icc 0 S := ⟨hS.le, le_rfl⟩
  funext x
  rw [h.elec_eq hSI hr, h'.elec_eq hSI hr]

/-- The data of the path `δA_k(t, S)` for two solutions in the caloric-temporal gauge. -/
theorem topDiff_data {lam T S : ℝ} {A A' : DConn} {φ φ' : DSpace → ℂ}
    {X X' : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X) (h' : IsSmoothDP lam T S A' φ' X')
    (hA : IsCaloricTemporal T S A) (hA' : IsCaloricTemporal T S A') (hS : 0 < S) (hT : 0 < T)
    (k : Fin 2) :
    TopDiffData T (fun w => topPath S A k w - topPath S A' k w)
      (fun w => elecBox T S A k (S, w) - elecBox T S A' k (S, w))
      (fun j w => topD T S A j k w - topD T S A' j k w) := by
  have hSI : S ∈ Icc 0 S := ⟨hS.le, le_rfl⟩
  have htop : ∀ {B : DConn} {ψ : DSpace → ℂ} {Y : ℝ → ℝ → FEConfig},
      IsSmoothDP lam T S B ψ Y → ∀ r ∈ Icc 0 T,
      ContDiff ℝ ∞ (fun y : Plane => topPath S B k (r, y)) ∧
        MemLp (fun y : Plane => topPath S B k (r, y)) 4 volume := by
    intro B ψ Y hB r hr
    refine ⟨contDiff_slice_closed (smooth_topPath hB hS k) hr, ?_⟩
    have h1 := (Y r S).memLp_a k
    rwa [hB.slice_a r hr S hSI k] at h1
  refine
    { smooth := (smooth_topPath h hS k).sub (smooth_topPath h' hS k)
      cont := ?_
      slice := fun r hr => (htop h r hr).1.sub (htop h' r hr).1
      memLp := fun r hr => (htop h r hr).2.sub (htop h' r hr).2
      fderiv_slice := ?_
      deriv := ?_
      hinf := fun j => (hinf_topD h hT hS j k).sub (hinf_topD h' hT hS j k) }
  · have : ∀ {B : DConn} {ψ : DSpace → ℂ} {Y : ℝ → ℝ → FEConfig}, IsSmoothDP lam T S B ψ Y →
        ContinuousOn (fun w => elecBox T S B k (S, w)) (Icc 0 T ×ˢ univ) := fun hB =>
      (hB.smooth_elecBox hT hS k).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn fun w hw => ⟨hSI, hw⟩
    exact (this h).sub (this h')
  · intro r hr j x
    rw [fderiv_fun_sub ((htop h r hr).1.differentiable (by simp) x)
      ((htop h' r hr).1.differentiable (by simp) x), sub_apply]
    rw [topD_eq h hS j k hr, topD_eq h' hS j k hr]
  · intro r hr x
    have hz : ((r, x) : HPlane) ∈ slab T := ⟨hr, mem_univ x⟩
    have hd : ∀ {B : DConn} {ψ : DSpace → ℂ} {Y : ℝ → ℝ → FEConfig},
        IsSmoothDP lam T S B ψ Y → DifferentiableAt ℝ (topPath S B k) (r, x) := fun hB =>
      ((smooth_topPath hB hS k).contDiffAt (closedSlab_mem_nhds hz)).differentiableAt (by simp)
    have h1 : HasDerivAt (fun r : ℝ => ((r, x) : HPlane)) es r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r x)
    have h2 := ((hd h).hasFDerivAt.comp_hasDerivAt r h1).sub
      ((hd h').hasFDerivAt.comp_hasDerivAt r h1)
    rw [fderiv_topPath_es hA k hz, fderiv_topPath_es hA' k hz] at h2
    have e1 := congrFun (topDiff_elec h h' hS k hr) x
    rw [e1]
    exact h2

/-- `δF_{tk}(S)` is bounded in `L²`, uniformly in time. -/
theorem topDiff_elec_le {lam T S : ℝ} {A A' : DConn} {φ φ' : DSpace → ℂ}
    {X X' : ℝ → ℝ → FEConfig} (hlam : 0 < lam) (h : IsSmoothDP lam T S A φ X)
    (h' : IsSmoothDP lam T S A' φ' X') (hS : 0 < S) (k : Fin 2) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ r ∈ Ioo 0 T,
      eLpNorm (fun x => elecBox T S A k (S, (r, x)) - elecBox T S A' k (S, (r, x))) 2
        volume ≤ M := by
  obtain ⟨M1, hM1, hb1⟩ := exists_gradNorm_elec_le hlam hS h 0 hS
  obtain ⟨M2, hM2, hb2⟩ := exists_gradNorm_elec_le hlam hS h' 0 hS
  refine ⟨M1 + M2, ENNReal.add_ne_top.2 ⟨hM1, hM2⟩, fun r hr => ?_⟩
  have h0n : ∀ f : Plane → ℝ, gradNorm 0 2 f = eLpNorm f 2 volume := by
    intro f
    simp [gradNorm]
  rw [topDiff_elec h h' hS k hr]
  refine (eLpNorm_sub_le one_le_two).trans (add_le_add ?_ ?_)
  · rw [← h0n]; exact hb1 r hr S ⟨le_rfl, le_rfl⟩ k
  · rw [← h0n]; exact hb2 r hr S ⟨le_rfl, le_rfl⟩ k

/-! ### The steps of (7.14) -/

/-- The first order Taylor remainder of an `H^∞` path is `O(|t - t₀|²)` in `L²`. -/
private lemma connFour_taylor {T : ℝ} (hT : 0 < T) {P : HPlane → ℝ} (hP : HinfPath T P) :
    ∃ Q : ℝ≥0, ∀ t₀ ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      eLpNorm (fun x => P (t, x) - P (t₀, x) - (t - t₀) * tderiv T P (t₀, x)) 2 volume ≤
        Q * ENNReal.ofReal |t - t₀| * ENNReal.ofReal |t - t₀| := by
  obtain ⟨Q, hQ⟩ := (hP.tderiv hT).eLpNorm_sub_le hT
  refine ⟨Q, fun t₀ htc t ht => ?_⟩
  set p' := tderiv T P with hp'
  have hp'h := hP.tderiv hT
  set F₂ : HPlane → ℝ := fun w => P w - w.1 * p' (t₀, w.2) with hF₂
  set G₂ : HPlane → ℝ := fun w => p' w - p' (t₀, w.2) with hG₂
  have hcst : ContinuousOn (fun w : HPlane => p' (t₀, w.2)) (Icc 0 T ×ˢ univ) :=
    (contDiff_slice_closed hp'h.1 htc).continuous.comp continuous_snd |>.continuousOn
  have e1 : (fun x => P (t, x) - P (t₀, x) - (t - t₀) * p' (t₀, x)) =
      fun x => F₂ (t, x) - F₂ (t₀, x) := by
    funext x
    simp only [hF₂]
    ring
  rw [e1]
  refine eLpNorm_increment_le (G := G₂) (hP.1.continuousOn.sub (continuousOn_fst.mul hcst))
    (hp'h.1.continuousOn.sub hcst) (fun r hr x => ?_) ht htc (fun r hr => ?_)
  · have h1 := (hP.hasDerivWithinAt_time hT (Ioo_subset_Icc_self hr) x).hasDerivAt
      (Icc_mem_nhds hr.1 hr.2)
    have h2 := h1.sub ((hasDerivAt_id r).mul_const (p' (t₀, x)))
    rw [one_mul] at h2
    exact h2
  · have hr' : r ∈ Icc 0 T := ⟨(le_min htc.1 ht.1).trans hr.1.le,
      hr.2.le.trans (max_le htc.2 ht.2)⟩
    refine (hQ t₀ htc r hr').trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
    rcases le_total t₀ t with h | h
    · rw [min_eq_left h, max_eq_right h] at hr
      rw [abs_of_pos (sub_pos.2 hr.1), abs_of_nonneg (sub_nonneg.2 h)]
      linarith [hr.2]
    · rw [min_eq_right h, max_eq_left h] at hr
      rw [abs_of_neg (sub_neg.2 hr.2), abs_of_nonpos (sub_nonpos.2 h)]
      linarith [hr.1]

/-- A function with a finite bound in `L²` belongs to `L²`. -/
private lemma connFour_memLp {f : Plane → ℝ} {B : ℝ≥0∞} (hf : eLpNorm f 2 volume ≤ B)
    (hB : B ≠ ⊤) : MemLp f 2 volume := by
  unfold MemLp
  rw [inhmgELpNorm_eq_eLpNorm one_le_two]
  exact hf.trans_lt hB.lt_top

/-- The `L⁴` bounds for the increment `w` (Sobolev) and for the Taylor remainder `r`
(Ladyzhenskaya), when `w = O(δ)` and `r = O(δ)` in `L²`, `∇w = O(δ)` and `∇r = O(δ²)`. -/
private lemma connFour_l4_increment {C4 CL : ℝ≥0}
    (h4 : ∀ f : Plane → ℝ, ContDiff ℝ ∞ f → MemLp f 2 volume →
      (∀ j, MemLp (fun x => fderiv ℝ f x (e j)) 2 volume) → MemLp f 4 volume ∧
      eLpNorm f 4 volume ≤
        C4 * (eLpNorm f 2 volume + ∑ j, eLpNorm (fun x => fderiv ℝ f x (e j)) 2 volume))
    (hL4 : ∀ f : Plane → ℝ, ContDiff ℝ ∞ f → MemLp f 2 volume →
      (∀ j, MemLp (fun x => fderiv ℝ f x (e j)) 2 volume) → eLpNorm f 4 volume ^ 2 ≤
        CL * eLpNorm f 2 volume * ∑ j, eLpNorm (fun x => fderiv ℝ f x (e j)) 2 volume)
    {w r : Plane → ℝ} (hwsm : ContDiff ℝ ∞ w) (hrsm : ContDiff ℝ ∞ r) {δ m q q' : ℝ}
    (hδ : 0 ≤ δ) (hm : 0 ≤ m) (hq : 0 ≤ q) (hq' : 0 ≤ q')
    (hw2 : eLpNorm w 2 volume ≤ ENNReal.ofReal (m * δ))
    (hwd : ∑ j, eLpNorm (fun x => fderiv ℝ w x (e j)) 2 volume ≤ ENNReal.ofReal (q * δ))
    (hr2 : eLpNorm r 2 volume ≤ ENNReal.ofReal (2 * m * δ))
    (hrd : ∑ j, eLpNorm (fun x => fderiv ℝ r x (e j)) 2 volume ≤
      ENNReal.ofReal (q' * δ * δ)) :
    l4N w ≤ C4 * (m + q) * δ ∧ l4N r ^ 2 ≤ CL * (2 * m) * q' * δ ^ 3 := by
  have mem : ∀ {f : Plane → ℝ} {B : ℝ},
      ∑ j, eLpNorm (fun x => fderiv ℝ f x (e j)) 2 volume ≤ ENNReal.ofReal B →
      ∀ j : Fin 2, MemLp (fun x => fderiv ℝ f x (e j)) 2 volume := fun hB j =>
    connFour_memLp ((Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j)).trans hB)
      ENNReal.ofReal_ne_top
  have mw2 := connFour_memLp hw2 ENNReal.ofReal_ne_top
  have mr2 := connFour_memLp hr2 ENNReal.ofReal_ne_top
  constructor
  · refine ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (mul_nonneg C4.2 (add_nonneg hm hq)) hδ) ?_
    refine (h4 w hwsm mw2 (mem hwd)).2.trans ?_
    refine (mul_le_mul_right (add_le_add hw2 hwd) _).trans_eq ?_
    rw [← ENNReal.ofReal_add (mul_nonneg hm hδ) (mul_nonneg hq hδ),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C4)]
    exact congrArg _ (by ring)
  · have h5 : eLpNorm r 4 volume ^ 2 ≤ ENNReal.ofReal (CL * (2 * m) * q' * δ ^ 3) := by
      refine (hL4 r hrsm mr2 (mem hrd)).trans
        ((mul_le_mul' (mul_le_mul_right hr2 _) hrd).trans ?_)
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg CL),
        ← ENNReal.ofReal_mul (mul_nonneg (NNReal.coe_nonneg CL) (mul_nonneg (by positivity) hδ))]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    have h6 := ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (mul_nonneg (mul_nonneg CL.2 (by positivity)) hq') (pow_nonneg hδ 3)) h5
    rwa [ENNReal.toReal_pow] at h6

/-- The squared `L⁴` norm of an `H^∞` path `F` is differentiable, with
`|d/dt ‖F‖₄²| ≤ 2 ‖F‖₄ ‖∂_t F‖₄`. -/
private lemma connFour_l4_deriv {T t₀ : ℝ} {F G : HPlane → ℝ} {P : Fin 2 → HPlane → ℝ}
    (d : TopDiffData T F G P) (ht₀ : t₀ ∈ Ioo 0 T) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hGb : ∀ r ∈ Ioo 0 T, eLpNorm (fun x => G (r, x)) 2 volume ≤ M)
    (hGsm : ContDiff ℝ ∞ fun x => G (t₀, x))
    (hGx : ∀ j x, fderiv ℝ (fun y => G (t₀, y)) x (e j) = tderiv T (P j) (t₀, x)) :
    ∃ v : ℝ, HasDerivAt (fun t => (eLpNorm (fun x => F (t, x)) 4 volume).toReal ^ 2) v t₀ ∧
      ENNReal.ofReal |v| ≤ 2 * eLpNorm (fun x => F (t₀, x)) 4 volume *
        eLpNorm (fun x => G (t₀, x)) 4 volume ∧ MemLp (fun x => G (t₀, x)) 2 volume ∧
      ∀ j, MemLp (fun x => fderiv ℝ (fun y => G (t₀, y)) x (e j)) 2 volume := by
  obtain ⟨C4, h4⟩ := sobolev_four
  obtain ⟨CL, hL4⟩ := ladyzhenskaya_real
  have hT : 0 < T := ht₀.1.trans ht₀.2
  have htc := Ioo_subset_Icc_self ht₀
  choose Q hQ using fun j => (d.hinf j).eLpNorm_sub_le hT
  choose Q' hQ' using fun j => connFour_taylor hT (d.hinf j)
  have hG2 : MemLp (fun x => G (t₀, x)) 2 volume :=
    connFour_memLp (hGb t₀ ht₀) hM
  have hGd : ∀ j, MemLp (fun x => fderiv ℝ (fun y => G (t₀, y)) x (e j)) 2 volume := by
    intro j
    simp only [hGx j]
    exact (((d.hinf j).tderiv hT).slice hT t₀ htc).2 []
  have hG4 := (h4 _ hGsm hG2 hGd).1
  set m := M.toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have eM : M = ENNReal.ofReal m := (ENNReal.ofReal_toReal hM).symm
  set q : ℝ := ∑ j, (Q j : ℝ) with hq
  set q' : ℝ := ∑ j, (Q' j : ℝ) with hq'
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun j _ => (Q j).2
  have hq'0 : 0 ≤ q' := Finset.sum_nonneg fun j _ => (Q' j).2
  have esum : ∀ R : Fin 2 → ℝ≥0, ∑ j, (R j : ℝ≥0∞) = ENNReal.ofReal (∑ j, (R j : ℝ)) := by
    intro R
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => NNReal.coe_nonneg (R j))]
    exact Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_coe_nnreal).symm
  set K1 : ℝ := C4 * (m + q) with hK1
  set K2 : ℝ := CL * (2 * m) * q' with hK2
  have hK10 : 0 ≤ K1 := mul_nonneg C4.2 (add_nonneg hm0 hq0)
  have hK20 : 0 ≤ K2 := mul_nonneg (mul_nonneg CL.2 (by positivity)) hq'0
  -- the increments of `F` and the Taylor remainder
  have hmain : ∀ᶠ t in 𝓝 t₀, MemLp (fun x => F (t, x)) 4 volume ∧
      l4N (fun x => F (t, x) - F (t₀, x)) ≤ (K1 + K2) * |t - t₀| ∧
      l4N (fun x => F (t, x) - F (t₀, x) - (t - t₀) * G (t₀, x)) ^ 2 ≤
        (K1 + K2) * |t - t₀| ^ 3 := by
    filter_upwards [Ioo_mem_nhds ht₀.1 ht₀.2] with t ht
    have ht' := Ioo_subset_Icc_self ht
    set δ := |t - t₀| with hδ
    have hδ0 : 0 ≤ δ := abs_nonneg _
    set w : Plane → ℝ := fun x => F (t, x) - F (t₀, x) with hw
    set r : Plane → ℝ := fun x => F (t, x) - F (t₀, x) - (t - t₀) * G (t₀, x) with hr
    have hwsm : ContDiff ℝ ∞ w := (d.slice t ht').sub (d.slice t₀ htc)
    have hrsm : ContDiff ℝ ∞ r := hwsm.sub (contDiff_const.mul hGsm)
    have hwx : ∀ j, (fun x => fderiv ℝ w x (e j)) = fun x => P j (t, x) - P j (t₀, x) := by
      intro j
      funext x
      rw [hw, fderiv_fun_sub ((d.slice t ht').differentiable (by simp) x)
        ((d.slice t₀ htc).differentiable (by simp) x), sub_apply, d.fderiv_slice t ht',
        d.fderiv_slice t₀ htc]
    have hrx : ∀ j, (fun x => fderiv ℝ r x (e j)) =
        fun x => P j (t, x) - P j (t₀, x) - (t - t₀) * tderiv T (P j) (t₀, x) := by
      intro j
      funext x
      have e1 : r = fun x => w x - (t - t₀) * G (t₀, x) := rfl
      rw [e1, fderiv_fun_sub (hwsm.differentiable (by simp) x)
        ((hGsm.differentiable (by simp) x).const_mul _),
        fderiv_const_mul (hGsm.differentiable (by simp) x), sub_apply, smul_apply, smul_eq_mul,
        congrFun (hwx j) x, hGx j x]
    have hw2 : eLpNorm w 2 volume ≤ ENNReal.ofReal (m * δ) := by
      rw [ENNReal.ofReal_mul hm0, ← eM]
      refine eLpNorm_increment_le d.smooth.continuousOn d.cont d.deriv ht' htc fun r hr =>
        hGb r ?_
      exact ⟨(le_min htc.1 ht'.1).trans_lt hr.1, hr.2.trans_le (max_le htc.2 ht'.2)⟩
    have hwd : ∑ j, eLpNorm (fun x => fderiv ℝ w x (e j)) 2 volume ≤
        ENNReal.ofReal (q * δ) := by
      have hj : ∀ j, eLpNorm (fun x => fderiv ℝ w x (e j)) 2 volume ≤
          Q j * ENNReal.ofReal δ := fun j => by
        rw [hwx j]; exact hQ j t₀ htc t ht'
      refine (Finset.sum_le_sum fun j _ => hj j).trans_eq ?_
      rw [← Finset.sum_mul, esum, ← ENNReal.ofReal_mul hq0]
    have hrd : ∑ j, eLpNorm (fun x => fderiv ℝ r x (e j)) 2 volume ≤
        ENNReal.ofReal (q' * δ * δ) := by
      have hj : ∀ j, eLpNorm (fun x => fderiv ℝ r x (e j)) 2 volume ≤
          Q' j * ENNReal.ofReal δ * ENNReal.ofReal δ := fun j => by
        rw [hrx j]; exact hQ' j t₀ htc t ht'
      refine (Finset.sum_le_sum fun j _ => hj j).trans_eq ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, esum, ← ENNReal.ofReal_mul hq'0,
        ← ENNReal.ofReal_mul (mul_nonneg hq'0 hδ0)]
    have hr2 : eLpNorm r 2 volume ≤ ENNReal.ofReal (2 * m * δ) := by
      have e1 : r = w - fun x => (t - t₀) • G (t₀, x) := rfl
      have e2 : eLpNorm (fun x => (t - t₀) • G (t₀, x)) 2 volume ≤ ENNReal.ofReal (m * δ) := by
        refine (eLpNorm_const_smul_le (c := t - t₀) (f := fun x => G (t₀, x)) (p := 2)
          (μ := volume)).trans ?_
        rw [mul_comm m, ENNReal.ofReal_mul hδ0, ← eM, ← ofReal_norm, Real.norm_eq_abs]
        exact mul_le_mul_right (hGb t₀ ht₀) _
      rw [e1, show 2 * m * δ = m * δ + m * δ by ring,
        ENNReal.ofReal_add (mul_nonneg hm0 hδ0) (mul_nonneg hm0 hδ0)]
      exact (eLpNorm_sub_le one_le_two).trans (add_le_add hw2 e2)
    obtain ⟨hw4, hr4⟩ := connFour_l4_increment h4 hL4 hwsm hrsm hδ0 hm0 hq0 hq'0 hw2 hwd hr2 hrd
    exact ⟨d.memLp t ht',
      hw4.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK20) hδ0),
      hr4.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK10) (pow_nonneg hδ0 3))⟩
  obtain ⟨v, hv, hvb⟩ := hasDerivAt_l4N_sq (u := fun t x => F (t, x))
    (v := fun x => G (t₀, x)) (add_nonneg hK10 hK20) hG4 hmain
  refine ⟨v, hv, (ENNReal.ofReal_le_ofReal hvb).trans_eq ?_, hG2, hGd⟩
  rw [ENNReal.ofReal_mul (mul_nonneg zero_le_two (l4N_nonneg _)),
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, l4N, l4N,
    ENNReal.ofReal_toReal (d.memLp t₀ htc).eLpNorm_ne_top,
    ENNReal.ofReal_toReal hG4.eLpNorm_ne_top]

/-- `‖∇f‖_{L²}` as the sum over the two directions. -/
private lemma connFour_gradNorm_one (f : Plane → ℝ) :
    gradNorm 1 2 f = ∑ j, eLpNorm (fun x => fderiv ℝ f x (e j)) 2 volume := by
  rw [gradNorm, ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : List.ofFn ((Equiv.funUnique (Fin 1) (Fin 2)).symm j) = [j] := by
    simp [List.ofFn_succ]
  rw [e1]
  rfl

/-- **Proposition 7.6, (7.14)** (`eq:Ax-diff-trans-2`). -/
theorem connFour_deriv {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (N M : ℕ) : ∃ K : ℝ≥0,
    ∀ (T : ℝ) (A A' : DConn) (φ φ' : DSpace → ℂ) (X X' : ℝ → ℝ → FEConfig) (t s₀ : ℝ),
    IsSmoothDP lam T S A φ X → IsSmoothDP lam T S A' φ' X' →
    IsCaloricTemporal T S A → IsCaloricTemporal T S A' → t ∈ Ioo 0 T → 0 < s₀ → s₀ < S / 1000 →
    DifferentiableAt ℝ (connFour S A A') t ∧
      ENNReal.ofReal |deriv (connFour S A A') t| ≤
        K * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) * (ENNReal.ofReal s₀ +
          distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t)
            (dslice φ' t) ^ 2) := by
  choose C hC using fun n => elec_diff_end hlam hS n N M
  obtain ⟨C4, h4⟩ := sobolev_four
  refine ⟨2 * (2 * (2 * (C4 * (C 0 + C 1)))),
    fun T A A' φ φ' X X' t₀ s₀ h h' hA hA' ht₀ hs₀ hs₀S => ?_⟩
  have hT : 0 < T := ht₀.1.trans ht₀.2
  have htc := Ioo_subset_Icc_self ht₀
  have hSI : S ∈ Icc 0 S := ⟨hS.le, le_rfl⟩
  set D := distPathE0 N M S (X t₀ 0) (X' t₀ 0) (A.slice t₀) (A'.slice t₀) (dslice φ t₀)
    (dslice φ' t₀) with hD
  set L := ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) with hL
  set E := ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + D with hE
  have key : ∀ k : Fin 2, ∃ d : ℝ, HasDerivAt
      (fun t => (eLpNorm (fun x => A.pot t S k x - A'.pot t S k x) 4 volume).toReal ^ 2) d t₀ ∧
      ENNReal.ofReal |d| ≤ (2 * (C4 * (C 0 + C 1)) : ℝ≥0) * (L * (D * E)) := by
    intro k
    -- Step 1: the path `F = δA_k(S)`, with `∂_t F = G` and `∂_j F = P_j`
    have data := topDiff_data h h' hA hA' hS hT k
    set G : HPlane → ℝ := fun w => elecBox T S A k (S, w) - elecBox T S A' k (S, w) with hG
    have hGel : ∀ r ∈ Ioo 0 T,
        (fun x => G (r, x)) = fun x => A.elec r S k x - A'.elec r S k x :=
      fun r hr => topDiff_elec h h' hS k hr
    have hGsm : ContDiff ℝ ∞ fun x => G (t₀, x) := by
      rw [hGel t₀ ht₀]
      exact (contDiff_elec h hT hS ht₀ hSI k).sub (contDiff_elec h' hT hS ht₀ hSI k)
    -- Step 2: `∂_j G = ∂_t P_j`
    have hGx : ∀ j x, fderiv ℝ (fun y => G (t₀, y)) x (e j) =
        tderiv T (fun w => topD T S A j k w - topD T S A' j k w) (t₀, x) := by
      intro j x
      have hz : ((t₀, x) : HPlane) ∈ slab T := ⟨ht₀, mem_univ x⟩
      have h1 := hinf_topD h hT hS j k
      have h2 := hinf_topD h' hT hS j k
      have hd : ∀ {q : HPlane → ℝ}, HinfPath T q → DifferentiableAt ℝ q (t₀, x) := fun hq =>
        (hq.1.contDiffAt (closedSlab_mem_nhds hz)).differentiableAt (by simp)
      rw [hGel t₀ ht₀, fderiv_fun_sub
        ((contDiff_elec h hT hS ht₀ hSI k).differentiable (by simp) x)
        ((contDiff_elec h' hT hS ht₀ hSI k).differentiable (by simp) x), sub_apply,
        ← tderiv_topD h hT hS hA j k ht₀ x, ← tderiv_topD h' hT hS hA' j k ht₀ x,
        tderiv_eq (data.hinf j).1 _ hz, tderiv_eq h1.1 _ hz, tderiv_eq h2.1 _ hz,
        fderiv_fun_sub (hd h1) (hd h2), sub_apply]
    -- Step 3: the derivative of `‖F‖₄²`
    obtain ⟨M0, hM0, hGb⟩ := topDiff_elec_le hlam h h' hS k
    obtain ⟨d, hd, hdb, hG2, hGd⟩ := connFour_l4_deriv data ht₀ hM0 hGb hGsm hGx
    refine ⟨d, hd, ?_⟩
    -- Step 4: `‖F‖₄ ≤ D` and `‖G‖₄` is bounded by the estimates for the electric field
    have hFD : eLpNorm (fun x => topPath S A k (t₀, x) - topPath S A' k (t₀, x)) 4 volume ≤ D :=
      eLpNorm_four_le_distPathE0 N M S (X t₀ 0) (X' t₀ 0) (A.slice t₀) (A'.slice t₀)
        (dslice φ t₀) (dslice φ' t₀) k
    have helec : ∀ n, gradNorm n 2 (fun x => A.elec t₀ S k x - A'.elec t₀ S k x) ≤
        C n * L * E := by
      intro n
      refine le_trans ?_ (hC n T A A' φ φ' X X' t₀ s₀ h h' hA.caloric hA'.caloric ht₀ hs₀ hs₀S)
      exact Finset.single_le_sum
        (f := fun k => gradNorm n 2 fun x => A.elec t₀ S k x - A'.elec t₀ S k x)
        (fun _ _ => zero_le) (Finset.mem_univ k)
    have hGD : eLpNorm (fun x => G (t₀, x)) 4 volume ≤ C4 * (C 0 * L * E + C 1 * L * E) := by
      refine (h4 _ hGsm hG2 hGd).2.trans (mul_le_mul_right (add_le_add ?_ ?_) _)
      · have h0 : gradNorm 0 2 (fun x => G (t₀, x)) = eLpNorm (fun x => G (t₀, x)) 2 volume := by
          simp [gradNorm]
        rw [← h0, hGel t₀ ht₀]
        exact helec 0
      · rw [← connFour_gradNorm_one, hGel t₀ ht₀]
        exact helec 1
    refine hdb.trans ((mul_le_mul' (mul_le_mul_right hFD _) hGD).trans_eq ?_)
    push_cast
    ring
  choose d hd hdb using key
  have hsum : HasDerivAt (connFour S A A') (∑ k, d k) t₀ := HasDerivAt.fun_sum fun k _ => hd k
  refine ⟨hsum.differentiableAt, ?_⟩
  rw [hsum.deriv, Fin.sum_univ_two]
  refine (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  refine (add_le_add (hdb 0) (hdb 1)).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right (mul_sqrt_add_le hs₀ D) L) _)
    _).trans_eq ?_
  push_cast
  ring

end Magnetic
