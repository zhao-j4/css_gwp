module

public import css_gwp.Strichartz.ShortTime.Expansion
public import css_gwp.Gauge.Bounds.ConnUniform
public import css_gwp.Gauge.Bounds.AtUniform
public import css_gwp.Picard.Path.Basic
public import css_gwp.Continuation.Translate
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Section 8: the short time Strichartz estimate, reduced to the free one

Lemma 8.4 of the paper (`eq:semi-classical-strichartz`), with the Strichartz estimate for the free
Schrödinger equation as a hypothesis.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

private theorem paralin_log_bound {S s : ℝ} (hs : 0 < s) (hsS : s ≤ S) :
    s ^ (1 / 2 : ℝ) * (1 + Real.log (S / s) ^ 2) ≤ 17 * S ^ (1 / 2 : ℝ) := by
  have hS : 0 < S := hs.trans_le hsS
  have hx : 1 ≤ S / s := (one_le_div hs).2 hsS
  have hx0 : 0 ≤ S / s := le_trans zero_le_one hx
  have h1 : Real.log (S / s) ≤ (S / s) ^ (1 / 4 : ℝ) / (1 / 4) :=
    Real.log_le_rpow_div hx0 (by norm_num)
  have h2 : Real.log (S / s) ^ 2 ≤ 16 * (S / s) ^ (1 / 2 : ℝ) := by
    have h3 := pow_le_pow_left₀ (Real.log_nonneg hx) h1 2
    have h4 : ((S / s) ^ (1 / 4 : ℝ)) ^ 2 = (S / s) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_mul_natCast hx0]
      norm_num
    rw [div_pow, h4] at h3
    norm_num at h3 ⊢
    linarith
  have h5 : s ^ (1 / 2 : ℝ) * (S / s) ^ (1 / 2 : ℝ) = S ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow hs.le hx0, mul_div_cancel₀ _ hs.ne']
  have h6 : s ^ (1 / 2 : ℝ) ≤ S ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hs.le hsS (by norm_num)
  have h7 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hs.le (1 / 2))
  have h8 : s ^ (1 / 2 : ℝ) * (16 * (S / s) ^ (1 / 2 : ℝ)) = 16 * S ^ (1 / 2 : ℝ) := by
    rw [mul_left_comm, h5]
  linarith

/-- The `L²` bound for the free operator on a time slice, from bounds for the potential:
`‖(i∂_t + Δ)u‖₂ ≤ ‖N‖₂ + (2M s^{-1/2} + α + M + 2M²) ‖(s^{1/2}𝐃)^{(≤1)}u‖₂`. -/
private theorem paralin_slice_bound (B : HConn) (u : HPlane → ℂ) (t s M α : ℝ) (hs : 0 < s)
    (hM : 0 ≤ M) (hα : 0 ≤ α) (hu : ∀ y, ContDiffAt ℝ ∞ u (t, y))
    (hB : ∀ y, ContDiffAt ℝ ∞ B (t, y))
    (hAt : ∀ᵐ x : Plane, |B (t, x) es| ≤ α)
    (hA : ∀ j, ∀ᵐ x : Plane, |sliceA B t x (e j)| ≤ M)
    (hdiv : ∀ᵐ x : Plane, |∑ j, fderiv ℝ (fun y => sliceA B t y (e j)) x (e j)| ≤ M) :
    eLpNorm (sl (paraOp 0 u) t) 2 volume ≤ eLpNorm (sl (paraOp B u) t) 2 volume +
      ENNReal.ofReal (2 * M * (s ^ (1 / 2 : ℝ))⁻¹ + (α + M + 2 * M ^ 2)) *
        scaledNormLe (sliceA B t) s 1 (sl u t) := by
  have hus : ContDiff ℝ ∞ (sl u t) := contDiff_iff_contDiffAt.2 fun y =>
    (hu y).comp y (contDiffAt_const.prodMk contDiffAt_id)
  have has : ContDiff ℝ ∞ (sliceA B t) := contDiff_iff_contDiffAt.2 fun y =>
    ((hB y).comp y (contDiffAt_const.prodMk contDiffAt_id)).clm_comp contDiffAt_const
  set a := sliceA B t with ha
  set v := sl u t with hv
  set c₀ : Plane → ℂ := fun x => -(B (t, x) es : ℂ) +
    Complex.I * ((∑ j, fderiv ℝ (fun y => a y (e j)) x (e j) : ℝ) : ℂ) with hc₀
  set D : Fin 2 → Plane → ℂ := fun j => covD a (e j) v with hD
  have haj : ∀ j, Continuous fun x => (a x (e j) : ℂ) := fun j =>
    Complex.continuous_ofReal.comp (has.clm_apply contDiff_const).continuous
  have hDc : ∀ j, Continuous (D j) := fun j => by
    have h1 : Continuous fun x => fderiv ℝ v x (e j) :=
      (hus.continuous_fderiv (by simp)).clm_apply continuous_const
    exact h1.sub ((continuous_const.mul (haj j)).mul hus.continuous)
  have hBc : Continuous fun x : Plane => (B (t, x) es : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_iff_continuousAt.2 fun y =>
      (((hB y).continuousAt.comp (f := fun y : Plane => ((t, y) : HPlane))
        (continuous_const.prodMk continuous_id).continuousAt).clm_apply continuousAt_const))
  have hc₀m : AEStronglyMeasurable c₀ volume := by
    refine hBc.neg.aestronglyMeasurable.add (aestronglyMeasurable_const.mul ?_)
    refine (Complex.continuous_ofReal.comp
      (continuous_finsetSum _ fun j _ => ?_)).aestronglyMeasurable
    exact ((has.clm_apply contDiff_const).continuous_fderiv (by simp)).clm_apply continuous_const
  have h0 : eLpNorm (fun x => c₀ x * v x) 2 volume ≤
      ENNReal.ofReal (α + M) * eLpNorm v 2 volume := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (hc₀m.mul hus.continuous.aestronglyMeasurable) ?_ _
    filter_upwards [hAt, hdiv] with x h1 h2
    rw [Pi.mul_apply, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rwa [norm_neg, Complex.norm_real, Real.norm_eq_abs]
    · rwa [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  set w : Fin 2 → Plane → ℂ := fun j x =>
    2 * Complex.I * (a x (e j) : ℂ) * D j x - (a x (e j) : ℂ) ^ 2 * v x with hw
  have hwm : ∀ j, Continuous (w j) := fun j =>
    ((continuous_const.mul (haj j)).mul (hDc j)).sub (((haj j).pow 2).mul hus.continuous)
  have h1 : ∀ j, eLpNorm (w j) 2 volume ≤ ENNReal.ofReal (2 * M) * eLpNorm (D j) 2 volume +
      ENNReal.ofReal (M ^ 2) * eLpNorm v 2 volume := by
    intro j
    refine (eLpNorm_sub_le one_le_two).trans (add_le_add ?_ ?_)
    · refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (((continuous_const.mul (haj j)).mul (hDc j)).aestronglyMeasurable) ?_ _
      filter_upwards [hA j] with x hx
      rw [Pi.mul_apply, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Pi.mul_apply, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_two]
      linarith
    · refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((((haj j).pow 2).mul hus.continuous).aestronglyMeasurable) ?_ _
      filter_upwards [hA j] with x hx
      rw [Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 2) (norm_nonneg _)
  set Z := scaledNormLe a s 1 v with hZ
  have hsq : 0 < s ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hs _
  have hn0 : scaledNorm a s 0 v = eLpNorm v 2 volume := by
    simp [scaledNorm, planeNorm]
  have hn1 : scaledNorm a s 1 v =
      ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * ∑ j, eLpNorm (D j) 2 volume := by
    unfold scaledNorm planeNorm
    rw [Nat.cast_one]
    congr 1
  have hZ0 : eLpNorm v 2 volume ≤ Z := by
    rw [← hn0]
    exact Finset.single_le_sum (f := fun m => scaledNorm a s m v) (fun _ _ => zero_le)
      (Finset.mem_range.2 (by norm_num : 0 < 2))
  have hZ1 : ∑ j, eLpNorm (D j) 2 volume ≤ ENNReal.ofReal (s ^ (1 / 2 : ℝ))⁻¹ * Z := by
    have h : scaledNorm a s 1 v ≤ Z :=
      Finset.single_le_sum (f := fun m => scaledNorm a s m v) (fun _ _ => zero_le)
        (Finset.mem_range.2 (by norm_num : 1 < 2))
    rw [hn1] at h
    refine le_trans (le_of_eq ?_) (mul_le_mul_right h _)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hsq.le), inv_mul_cancel₀ hsq.ne',
      ENNReal.ofReal_one, one_mul]
  have hsplit : sl (paraOp 0 u) t =
      sl (paraOp B u) t + ((fun x => c₀ x * v x) + (w 0 + w 1)) := by
    funext x
    have h := paralin_expansion B u t x hu hB
    simp only [sl, Pi.add_apply] at h ⊢
    rw [h]
    simp only [hc₀, hw, hD, ha, hv, sl, Fin.sum_univ_two]
  rw [hsplit]
  refine (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl ?_)
  refine (eLpNorm_add_le one_le_two).trans ?_
  refine (add_le_add h0 ((eLpNorm_add_le one_le_two).trans (add_le_add (h1 0) (h1 1)))).trans ?_
  have key : ENNReal.ofReal (α + M) * eLpNorm v 2 volume +
      ((ENNReal.ofReal (2 * M) * eLpNorm (D 0) 2 volume +
          ENNReal.ofReal (M ^ 2) * eLpNorm v 2 volume) +
        (ENNReal.ofReal (2 * M) * eLpNorm (D 1) 2 volume +
          ENNReal.ofReal (M ^ 2) * eLpNorm v 2 volume)) =
      ENNReal.ofReal (2 * M) * (∑ j, eLpNorm (D j) 2 volume) +
        ENNReal.ofReal (α + M + 2 * M ^ 2) * eLpNorm v 2 volume := by
    rw [Fin.sum_univ_two,
      ENNReal.ofReal_add (show 0 ≤ α + M by positivity) (show 0 ≤ 2 * M ^ 2 by positivity),
      two_mul (M ^ 2), ENNReal.ofReal_add (sq_nonneg M) (sq_nonneg M)]
    ring
  rw [key, ENNReal.ofReal_add (show 0 ≤ 2 * M * (s ^ (1 / 2 : ℝ))⁻¹ by positivity)
    (show 0 ≤ α + M + 2 * M ^ 2 by positivity),
    ENNReal.ofReal_mul (show 0 ≤ 2 * M by positivity), add_mul, mul_assoc]
  exact add_le_add (mul_le_mul_right hZ1 _) (mul_le_mul_right hZ0 _)

/-- A mixed norm on `(a, b)` is the mixed norm on `(0, b - a)` of the translated function. -/
private theorem paralin_mixedNorm_translate (a b : ℝ) (p q : ℝ≥0∞) (u : HPlane → ℂ) :
    mixedNorm (Ioo a b) p q u =
      mixedNorm (Ioo 0 (b - a)) p q (fun z => u (z.1 + a, z.2)) := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) a).restrict_preimage_emb
    (measurableEmbedding_addRight a) (Ioo a b)
  have e1 : (fun x : ℝ => x + a) ⁻¹' Ioo a b = Ioo 0 (b - a) := by
    rw [preimage_add_const_Ioo, sub_self]
  rw [e1] at h
  unfold mixedNorm
  rw [← h.map_eq, (measurableEmbedding_addRight a).eLpNorm_map_measure]
  rfl

private theorem paralin_lintegral_translate (a b : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioo 0 (b - a), g (t + a) = ∫⁻ t in Ioo a b, g t := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) a).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight a) g (Ioo a b)
  rwa [preimage_add_const_Ioo, sub_self] at h

/-- **Lemma 8.4** reduced to the Strichartz estimate for the free equation with the pair `(p, q)`
and constant `C`. -/
theorem paralin_short_time_of_free {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (T₀ : ℝ)
    {p q : ℝ≥0∞} (C : ℝ≥0)
    (hC : ∀ (T : ℝ) (u : HPlane → ℂ), 0 < T → HinfPath T u →
      mixedNorm (Ioo 0 T) p q u ≤ C * (eLpNorm (sl u 0) 2 volume +
        ∫⁻ t in Ioo 0 T, eLpNorm (sl (paraOp 0 u) t) 2 volume)) :
    ∃ K : ℝ≥0, ∀ (T : ℝ) (A : DConn) (φ : DSpace → ℂ)
    (X : ℝ → ℝ → FEConfig) (u : HPlane → ℂ) (s a b : ℝ), 0 < T → T ≤ T₀ →
    IsSmoothDP lam T S A φ X → IsCaloricTemporal T S A → (∀ x, A.divX 0 S x = 0) →
    HinfPath T u → s ∈ Ioc 0 S → 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ s ^ (1 / 2 : ℝ) →
    mixedNorm (Ioo a b) p q u ≤ K * ((⨆ t ∈ Icc a b, scaledNormLe (A.slice t s) s 1 (sl u t)) +
      ∫⁻ t in Ioo a b, eLpNorm (sl (paraOp (A.atS s) u) t) 2 volume) := by
  obtain ⟨Kc, hKc⟩ := conn_uniform hlam hS
  obtain ⟨Ka, hKa⟩ := at_uniform hlam hS
  set M : ℝ := Kc * (1 + |T₀|) with hMdef
  have hM : 0 ≤ M := by positivity
  set L : ℝ := 2 * M + S ^ (1 / 2 : ℝ) * (M + 2 * M ^ 2) + Ka * (17 * S ^ (1 / 2 : ℝ)) with hLdef
  have hL : 0 ≤ L := by
    have := Real.rpow_nonneg hS.le (1 / 2)
    positivity
  refine ⟨C * (1 + L.toNNReal), ?_⟩
  intro T A φ X u s a b hT hTT hsol hcal hdiv0 hu hs ha hab hbT hlen
  set Z : ℝ → ℝ≥0∞ := fun t => scaledNormLe (A.slice t s) s 1 (sl u t) with hZdef
  set Zs : ℝ≥0∞ := ⨆ t ∈ Icc a b, Z t with hZs
  set N : ℝ → ℝ≥0∞ := fun t => eLpNorm (sl (paraOp (A.atS s) u) t) 2 volume with hNdef
  change _ ≤ _ * (Zs + ∫⁻ t in Ioo a b, N t)
  rcases hab.eq_or_lt with rfl | hab'
  · simp [mixedNorm]
  have hs0 : 0 < s := hs.1
  set α : ℝ := Ka * (1 + Real.log (S / s) ^ 2) with hαdef
  have hα : 0 ≤ α := by positivity
  set c : ℝ := 2 * M * (s ^ (1 / 2 : ℝ))⁻¹ + (α + M + 2 * M ^ 2) with hcdef
  -- the bound on each time slice
  have hslice : ∀ t ∈ Ioo a b,
      eLpNorm (sl (paraOp 0 u) t) 2 volume ≤ N t + ENNReal.ofReal c * Zs := by
    intro t ht
    have htT : t ∈ Ioo 0 T := ⟨ha.trans_lt ht.1, ht.2.trans_le hbT⟩
    have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self htT
    have hsI : s ∈ Icc 0 S := Ioc_subset_Icc_self hs
    have hucd : ∀ y, ContDiffAt ℝ ∞ u (t, y) := fun y =>
      hu.1.contDiffAt (prod_mem_nhds (Icc_mem_nhds htT.1 htT.2) univ_mem)
    have hBcd : ∀ y, ContDiffAt ℝ ∞ (A.atS s) (t, y) := by
      intro y
      have h1 : ContDiffOn ℝ ∞ (fun w : HPlane => A (s, w)) (Icc 0 T ×ˢ univ) :=
        hsol.smooth_A.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          fun w hw => ⟨hsI, hw⟩
      exact (h1.contDiffAt (prod_mem_nhds (Icc_mem_nhds htT.1 htT.2) univ_mem)).clm_comp
        contDiffAt_const
    have hconn := hKc T A φ X t s hT hsol hcal hdiv0 htI hsI
    have hbound : (Kc : ℝ≥0∞) * ENNReal.ofReal (1 + T) ≤ ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul Kc.coe_nonneg]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ Kc.coe_nonneg)
      linarith [le_abs_self T₀]
    have hae : ∀ (f : Plane → ℝ) (R : ℝ), 0 ≤ R → eLpNorm f ⊤ volume ≤ ENNReal.ofReal R →
        AEStronglyMeasurable f volume → ∀ᵐ x, |f x| ≤ R := by
      intro f R hR hf hfm
      rw [eLpNorm_exponent_top hfm] at hf
      filter_upwards [eNorm_ae_le_eLpNormEssSup f volume] with x hx
      have h := hx.trans hf
      rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hR] at h
    have hsm : ContDiff ℝ ∞ fun x : Plane => A (s, (t, x)) := by
      rw [← contDiffOn_univ]
      exact hsol.smooth_A.comp
        (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
        fun x _ => ⟨hsI, htI, mem_univ x⟩
    have hpot : ∀ j, ContDiff ℝ ∞ (A.pot t s j) := fun j => hsm.clm_apply contDiff_const
    have hA : ∀ j, ∀ᵐ x : Plane, |sliceA (A.atS s) t x (e j)| ≤ M := by
      intro j
      refine hae (A.pot t s j) M hM ?_ (hpot j).continuous.aestronglyMeasurable
      refine le_trans ?_ (hconn.trans hbound)
      exact le_add_right (Finset.single_le_sum (f := fun k => eLpNorm (A.pot t s k) ⊤ volume)
        (fun _ _ => zero_le) (Finset.mem_univ j))
    have hdiv : ∀ᵐ x : Plane,
        |∑ j, fderiv ℝ (fun y => sliceA (A.atS s) t y (e j)) x (e j)| ≤ M := by
      refine hae (A.divX t s) M hM (le_trans le_add_self (hconn.trans hbound)) ?_
      refine (continuous_finsetSum _ fun j _ => ?_).aestronglyMeasurable
      exact ((hpot j).continuous_fderiv (by simp)).clm_apply continuous_const
    have hAt : ∀ᵐ x : Plane, |A.atS s (t, x) es| ≤ α := by
      refine hae (dslice (fun z => A z dt) t s) α hα ?_
        (hsm.clm_apply contDiff_const).continuous.aestronglyMeasurable
      refine (hKa T A φ X t s hT hsol hcal htI hs).trans_eq ?_
      rw [hαdef, ENNReal.ofReal_mul Ka.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    have h := paralin_slice_bound (A.atS s) u t s M α hs0 hM hα hucd hBcd hAt hA hdiv
    refine h.trans (add_le_add le_rfl (mul_le_mul_right ?_ _))
    exact le_iSup₂ (f := fun t (_ : t ∈ Icc a b) => Z t) t (Ioo_subset_Icc_self ht)
  -- integration in time
  have hlin : ∫⁻ t in Ioo a b, eLpNorm (sl (paraOp 0 u) t) 2 volume ≤
      (∫⁻ t in Ioo a b, N t) + ENNReal.ofReal L * Zs := by
    refine (setLIntegral_mono' measurableSet_Ioo hslice).trans ?_
    rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioo]
    refine add_le_add le_rfl ?_
    rw [mul_right_comm, ← ENNReal.ofReal_mul' (sub_nonneg.2 hab)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    set r := s ^ (1 / 2 : ℝ) with hr
    have hr0 : 0 < r := Real.rpow_pos_of_pos hs0 _
    have hrS : r ≤ S ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hs0.le hs.2 (by norm_num)
    have hc0 : 0 ≤ c := by positivity
    refine (mul_le_mul_of_nonneg_left hlen hc0).trans ?_
    have e1 : c * r = 2 * M + r * (M + 2 * M ^ 2) + Ka * (r * (1 + Real.log (S / s) ^ 2)) := by
      rw [hcdef, hαdef]
      field_simp
      ring
    rw [e1, hLdef]
    refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hrS (by positivity)))
      (mul_le_mul_of_nonneg_left (paralin_log_bound hs0 hs.2) Ka.coe_nonneg)
  -- translation in time and the free estimate
  have hua : HinfPath (b - a) fun z => u (z.1 + a, z.2) :=
    (hu.translate ha).mono (by linarith)
  have hfree := hC (b - a) _ (sub_pos.2 hab') hua
  rw [← paralin_mixedNorm_translate] at hfree
  have e2 : sl (fun z : HPlane => u (z.1 + a, z.2)) 0 = sl u a := by
    funext x
    simp [sl]
  have e3 : ∀ t, sl (paraOp 0 fun z : HPlane => u (z.1 + a, z.2)) t =
      sl (paraOp 0 u) (t + a) := fun t =>
    funext fun x => paralin_paraOp_zero_translate u a (t, x)
  simp only [e2, e3] at hfree
  rw [paralin_lintegral_translate a b fun t => eLpNorm (sl (paraOp 0 u) t) 2 volume] at hfree
  have h0 : eLpNorm (sl u a) 2 volume ≤ Zs := by
    have h1 : eLpNorm (sl u a) 2 volume ≤ Z a := by
      have h2 : scaledNorm (A.slice a s) s 0 (sl u a) = eLpNorm (sl u a) 2 volume := by
        simp [scaledNorm, planeNorm]
      rw [← h2]
      exact Finset.single_le_sum (f := fun m => scaledNorm (A.slice a s) s m (sl u a))
        (fun _ _ => zero_le) (Finset.mem_range.2 (by norm_num : 0 < 2))
    exact h1.trans (le_iSup₂ (f := fun t (_ : t ∈ Icc a b) => Z t) a (left_mem_Icc.2 hab))
  refine hfree.trans ?_
  rw [ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul_right ?_ _
  refine (add_le_add h0 hlin).trans ?_
  have e4 : ((1 + L.toNNReal : ℝ≥0) : ℝ≥0∞) = 1 + ENNReal.ofReal L := rfl
  rw [e4, add_mul, one_mul, ← add_assoc]
  exact add_le_add le_rfl (mul_le_mul_right le_self_add _)

end Magnetic
