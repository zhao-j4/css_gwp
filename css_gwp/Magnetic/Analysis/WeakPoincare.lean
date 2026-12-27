module

public import css_gwp.Magnetic.Analysis.WeakDeriv.Mollify
public import css_gwp.Magnetic.Helmholtz
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The weak Poincaré lemma on `ℝ²`

A locally integrable vector field on `ℝ²` whose curl vanishes in the sense of distributions is the
weak gradient of a locally integrable function (`exists_hasWeakDeriv_of_curl_free`). The potential
is given by an explicit average of line integrals along coordinate segments, which is bounded in
`L¹` of squares by the field; this passes to the limit along mollifications.
-/

public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Convolution

namespace Magnetic

namespace Poincare

/-! ### Coordinates -/

/-- The point `(s, t)` of the plane. -/
private def pt (s t : ℝ) : Plane := s • e 0 + t • e 1

private lemma pt_zero (s t : ℝ) : pt s t 0 = s := by simp [pt, e]

private lemma pt_one (s t : ℝ) : pt s t 1 = t := by simp [pt, e]

private lemma pt_self (x : Plane) : pt (x 0) (x 1) = x := by
  ext i
  fin_cases i <;> simp [pt, e]

private lemma continuous_pt : Continuous fun q : ℝ × ℝ => pt q.1 q.2 := by
  unfold pt
  fun_prop

/-- `(s, t) ↦ s e₀ + t e₁` as a measurable equivalence. -/
private def ptE : ℝ × ℝ ≃ᵐ Plane :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma ptE_apply (q : ℝ × ℝ) : ptE q = pt q.1 q.2 := by
  ext i
  fin_cases i <;> simp [ptE, pt, e]

private lemma measurePreserving_ptE : MeasurePreserving ptE volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

/-- The square `[-R, R]²`. -/
private def Q (R : ℝ) : Set Plane := {x | x 0 ∈ Icc (-R) R ∧ x 1 ∈ Icc (-R) R}

private lemma setLIntegral_Q (R : ℝ) (F : Plane → ℝ≥0∞) :
    ∫⁻ x in Q R, F x = ∫⁻ q in Icc (-R) R ×ˢ Icc (-R) R, F (pt q.1 q.2) := by
  have h := measurePreserving_ptE.setLIntegral_comp_preimage_emb ptE.measurableEmbedding F (Q R)
  have hpre : ptE ⁻¹' Q R = Icc (-R) R ×ˢ Icc (-R) R := by
    ext q
    simp only [Q, mem_preimage, mem_ofPred_eq, ptE_apply, pt_zero, pt_one, mem_prod]
  rw [← h, hpre]
  simp only [ptE_apply]

private lemma closedBall_subset_Q (R : ℝ) : Metric.closedBall (0 : Plane) R ⊆ Q R := by
  intro x hx
  rw [mem_closedBall_zero_iff] at hx
  have h := fun i => abs_le.1 ((PiLp.norm_apply_le x i).trans hx)
  exact ⟨h 0, h 1⟩

private lemma Q_subset_closedBall {R : ℝ} : Q R ⊆ Metric.closedBall 0 (2 * R) := by
  intro x hx
  rw [mem_closedBall_zero_iff, ← pt_self x]
  refine (norm_add_le _ _).trans ?_
  have h0 : |x 0| ≤ R := abs_le.2 hx.1
  have h1 : |x 1| ≤ R := abs_le.2 hx.2
  simp only [norm_smul, e, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
  linarith

private lemma integrableOn_Q {f : Plane → ℝ} (hf : LocallyIntegrable f) (R : ℝ) :
    IntegrableOn f (Q R) :=
  (hf.integrableOn_isCompact (isCompact_closedBall (0 : Plane) (2 * R))).mono_set
    Q_subset_closedBall

/-! ### The primitive -/

/-- The average over `a ∈ [0, 1]` of the line integrals of `c` from `(a, 0)` to `x` along
coordinate segments. -/
private def prim (c : Fin 2 → Plane → ℝ) (x : Plane) : ℝ :=
  ∫ a in (0 : ℝ)..1, ((∫ s in a..x 0, c 0 (pt s (x 1))) + ∫ s in (0 : ℝ)..x 1, c 1 (pt a s))

private lemma stronglyMeasurable_intervalIntegral {α : Type*} [MeasurableSpace α]
    {g : α × ℝ → ℝ} (hg : StronglyMeasurable g) {a b : α → ℝ} (ha : Measurable a)
    (hb : Measurable b) : StronglyMeasurable fun x => ∫ s in a x..b x, g (x, s) := by
  have key : ∀ a b : α → ℝ, Measurable a → Measurable b →
      StronglyMeasurable fun x => ∫ s in Ioc (a x) (b x), g (x, s) := by
    intro a b ha hb
    have hS : MeasurableSet {q : α × ℝ | a q.1 < q.2 ∧ q.2 ≤ b q.1} :=
      (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hb.comp measurable_fst))
    have h := (hg.indicator hS).integral_prod_right' (ν := (volume : Measure ℝ))
    have heq : (fun x => ∫ s in Ioc (a x) (b x), g (x, s)) = fun x =>
        ∫ s, {q : α × ℝ | a q.1 < q.2 ∧ q.2 ≤ b q.1}.indicator g (x, s) := by
      funext x
      rw [← integral_indicator measurableSet_Ioc]
      rfl
    rw [heq]
    exact h
  exact (key a b ha hb).sub (key b a hb ha)

private lemma stronglyMeasurable_prim {D : Fin 2 → Plane → ℝ}
    (hD : ∀ j, StronglyMeasurable (D j)) : StronglyMeasurable (prim D) := by
  have hc0 : Measurable fun x : Plane => x 0 := (PiLp.continuous_apply 2 _ 0).measurable
  have hc1 : Measurable fun x : Plane => x 1 := (PiLp.continuous_apply 2 _ 1).measurable
  have h1 : StronglyMeasurable fun q : Plane × ℝ =>
      ∫ s in q.2..q.1 0, D 0 (pt s (q.1 1)) := by
    refine stronglyMeasurable_intervalIntegral
      (g := fun r : (Plane × ℝ) × ℝ => D 0 (pt r.2 (r.1.1 1))) ?_ measurable_snd
      (hc0.comp measurable_fst)
    exact (hD 0).comp_measurable (continuous_pt.measurable.comp
      (measurable_snd.prodMk (hc1.comp (measurable_fst.comp measurable_fst))))
  have h2 : StronglyMeasurable fun q : Plane × ℝ =>
      ∫ s in (0 : ℝ)..q.1 1, D 1 (pt q.2 s) := by
    refine stronglyMeasurable_intervalIntegral
      (g := fun r : (Plane × ℝ) × ℝ => D 1 (pt r.1.2 r.2)) ?_ measurable_const
      (hc1.comp measurable_fst)
    exact (hD 1).comp_measurable (continuous_pt.measurable.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have h := (h1.add h2).integral_prod_right' (ν := (volume : Measure ℝ).restrict (Ioc 0 1))
  have heq : prim D = fun x => ∫ a in Ioc (0 : ℝ) 1,
      ((∫ s in a..x 0, D 0 (pt s (x 1))) + ∫ s in (0 : ℝ)..x 1, D 1 (pt a s)) := by
    funext x
    rw [prim, intervalIntegral.integral_of_le zero_le_one]
  rw [heq]
  exact h

private lemma eNorm_intervalIntegral_le {g : ℝ → ℝ} {a b R : ℝ} (ha : a ∈ Icc (-R) R)
    (hb : b ∈ Icc (-R) R) : ‖∫ s in a..b, g s‖ₑ ≤ ∫⁻ s in Icc (-R) R, ‖g s‖ₑ := by
  have h : ‖∫ s in a..b, g s‖ₑ = ‖∫ s in uIoc a b, g s‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm,
      intervalIntegral.norm_integral_eq_norm_integral_uIoc]
  rw [h]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_set ?_)
  exact uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)

/-- The primitive is bounded in `L¹([-R, R]²)` by the field, `R ≥ 1`. -/
private lemma setLIntegral_prim_le {d : Fin 2 → Plane → ℝ} (hd : ∀ j, StronglyMeasurable (d j))
    {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ x in Q R, ‖prim d x‖ₑ ≤ ENNReal.ofReal (2 * R + 4 * R ^ 2) *
      ((∫⁻ x in Q R, ‖d 0 x‖ₑ) + ∫⁻ x in Q R, ‖d 1 x‖ₑ) := by
  set I := Icc (-R) R with hI
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hm : ∀ j, Measurable fun q : ℝ × ℝ => ‖d j (pt q.1 q.2)‖ₑ := fun j =>
    ((hd j).comp_measurable continuous_pt.measurable).eNorm
  set G1 : ℝ → ℝ≥0∞ := fun t => ∫⁻ s in I, ‖d 0 (pt s t)‖ₑ with hG1
  set H : ℝ → ℝ≥0∞ := fun a => ∫⁻ s in I, ‖d 1 (pt a s)‖ₑ with hH
  set G2 := ∫⁻ a in I, H a with hG2
  have hG1m : Measurable G1 := (hm 0).lintegral_prod_left'
  have hbound : ∀ q ∈ I ×ˢ I, ‖prim d (pt q.1 q.2)‖ₑ ≤ G1 q.2 + G2 := by
    intro q hq
    simp only [prim, pt_zero, pt_one]
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have h01 : Ioc (0 : ℝ) 1 ⊆ I := fun a ha => ⟨by linarith [ha.1], ha.2.trans hR⟩
    have h0I : (0 : ℝ) ∈ I := ⟨by linarith, hR0⟩
    calc ∫⁻ a in Ioc (0 : ℝ) 1, ‖(∫ s in a..q.1, d 0 (pt s q.2))
            + ∫ s in (0 : ℝ)..q.2, d 1 (pt a s)‖ₑ
        ≤ ∫⁻ a in Ioc (0 : ℝ) 1, (G1 q.2 + H a) := by
          refine setLIntegral_mono' measurableSet_Ioc fun a ha => ?_
          refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
          · exact eNorm_intervalIntegral_le (h01 ha) hq.1
          · exact eNorm_intervalIntegral_le h0I hq.2
      _ ≤ G1 q.2 + G2 := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc]
          simp only [sub_zero, ENNReal.ofReal_one, mul_one]
          exact add_le_add le_rfl (lintegral_mono_set h01)
  have hvol : volume I = ENNReal.ofReal (2 * R) := by
    rw [hI, Real.volume_Icc]; ring_nf
  have hA : ∫⁻ x in Q R, ‖d 0 x‖ₑ = ∫⁻ t in I, G1 t := by
    rw [setLIntegral_Q, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_symm' _ (hm 0)]
  have hB : ∫⁻ x in Q R, ‖d 1 x‖ₑ = G2 := by
    rw [setLIntegral_Q, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ (hm 1).aemeasurable]
  have hP : ∫⁻ q in I ×ˢ I, (G1 q.2 + G2)
      = ENNReal.ofReal (2 * R) * (∫⁻ t in I, G1 t)
        + ENNReal.ofReal (2 * R) * ENNReal.ofReal (2 * R) * G2 := by
    have hm1 : Measurable fun q : ℝ × ℝ => G1 q.2 := hG1m.comp measurable_snd
    rw [lintegral_add_left hm1, setLIntegral_const, Measure.volume_eq_prod,
      ← Measure.prod_restrict, lintegral_prod_symm' _ hm1, Measure.prod_prod, hvol]
    simp only [lintegral_const, Measure.restrict_apply_univ, hvol]
    rw [lintegral_mul_const _ hG1m]
    ring
  rw [setLIntegral_Q, hA, hB]
  refine (setLIntegral_mono' (measurableSet_Icc.prod measurableSet_Icc) hbound).trans ?_
  rw [hP, mul_add]
  refine add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal (by nlinarith)) le_rfl)
    (mul_le_mul' ?_ le_rfl)
  rw [← ENNReal.ofReal_mul (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- Fubini: almost every horizontal and vertical slice of a locally integrable function on the
plane is locally integrable. -/
private lemma ae_slice {g : ℝ × ℝ → ℝ}
    (hg : ∀ m : ℕ, IntegrableOn g (Icc (-m : ℝ) m ×ˢ Icc (-m : ℝ) m)) :
    ∀ᵐ t : ℝ, ∀ n : ℕ, IntegrableOn (fun s => g (s, t)) (Icc (-n : ℝ) n) := by
  have h : ∀ᵐ t : ℝ, ∀ m : ℕ, t ∈ Icc (-m : ℝ) m →
      IntegrableOn (fun s => g (s, t)) (Icc (-m : ℝ) m) := by
    refine ae_all_iff.2 fun m => (ae_restrict_iff' measurableSet_Icc).1 ?_
    have h := hg m
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
    exact h.prod_left_ae
  filter_upwards [h] with t ht n
  obtain ⟨m, hm⟩ := exists_nat_ge (max (n : ℝ) |t|)
  have hn : (n : ℝ) ≤ m := (le_max_left _ _).trans hm
  have htm := abs_le.1 ((le_max_right _ _).trans hm)
  exact (ht m htm).mono_set (Icc_subset_Icc (neg_le_neg hn) hn)

private lemma integrableOn_pt {f : Plane → ℝ} (hf : LocallyIntegrable f) (m : ℕ) :
    IntegrableOn (fun q : ℝ × ℝ => f (pt q.1 q.2)) (Icc (-m : ℝ) m ×ˢ Icc (-m : ℝ) m) := by
  have h := (measurePreserving_ptE.integrableOn_comp_preimage ptE.measurableEmbedding
    (f := f) (s := Q m)).2 (integrableOn_Q hf m)
  have hpre : ptE ⁻¹' Q m = Icc (-m : ℝ) m ×ˢ Icc (-m : ℝ) m := by
    ext q
    simp only [Q, mem_preimage, mem_ofPred_eq, ptE_apply, pt_zero, pt_one, mem_prod]
  rw [hpre] at h
  exact h.congr_fun (fun q _ => by simp [ptE_apply])
    (measurableSet_Icc.prod measurableSet_Icc)

private lemma intervalIntegrable_of_nat {g : ℝ → ℝ}
    (hg : ∀ n : ℕ, IntegrableOn g (Icc (-n : ℝ) n)) (a b : ℝ) : IntervalIntegrable g volume a b := by
  obtain ⟨n, hn⟩ := exists_nat_ge (max |a| |b|)
  have ha := abs_le.1 ((le_max_left _ _).trans hn)
  have hb := abs_le.1 ((le_max_right _ _).trans hn)
  exact ((hg n).mono_set (uIcc_subset_Icc ha hb)).intervalIntegrable

/-- The primitive is additive, up to null sets. -/
private lemma prim_sub_ae {c D : Fin 2 → Plane → ℝ} (hc : ∀ j, Continuous (c j))
    (hD : ∀ j, LocallyIntegrable (D j)) :
    ∀ᵐ x, prim (fun j => c j - D j) x = prim c x - prim D x := by
  have h0 := ae_slice (g := fun q => D 0 (pt q.1 q.2)) (integrableOn_pt (hD 0))
  have h1 := ae_slice (g := fun q => D 1 (pt q.2 q.1)) fun m =>
    (integrableOn_pt (hD 1) m).swap
  have hx1 : ∀ᵐ x : Plane, ∀ n : ℕ,
      IntegrableOn (fun s => D 0 (pt s (x 1))) (Icc (-n : ℝ) n) := by
    have hsnd : ∀ᵐ q : ℝ × ℝ, ∀ n : ℕ,
        IntegrableOn (fun s => D 0 (pt s q.2)) (Icc (-n : ℝ) n) := by
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_snd.ae h0
    have h := (measurePreserving_ptE.symm _).quasiMeasurePreserving.ae hsnd
    filter_upwards [h] with x hx
    have : (ptE.symm x).2 = x 1 := by
      conv_rhs => rw [← ptE.apply_symm_apply x, ptE_apply, pt_one]
    rwa [this] at hx
  filter_upwards [hx1] with x hx
  have hi0 : ∀ a b, IntervalIntegrable (fun s => D 0 (pt s (x 1))) volume a b :=
    intervalIntegrable_of_nat hx
  have hc0 : Continuous fun s => c 0 (pt s (x 1)) :=
    (hc 0).comp (continuous_pt.comp (continuous_id.prodMk continuous_const))
  have hc1 : ∀ a, Continuous fun s => c 1 (pt a s) := fun a =>
    (hc 1).comp (continuous_pt.comp (continuous_const.prodMk continuous_id))
  -- the outer integrand of `D` is integrable
  have hF : IntervalIntegrable (fun a => (∫ s in a..x 0, D 0 (pt s (x 1)))
      + ∫ s in (0 : ℝ)..x 1, D 1 (pt a s)) volume 0 1 := by
    refine IntervalIntegrable.add ?_ ?_
    · refine Continuous.intervalIntegrable ?_ _ _
      have : (fun a => ∫ s in a..x 0, D 0 (pt s (x 1)))
          = fun a => -∫ s in x 0..a, D 0 (pt s (x 1)) := by
        funext a; rw [intervalIntegral.integral_symm]
      rw [this]
      exact (intervalIntegral.continuous_primitive hi0 _).neg
    · obtain ⟨m, hm⟩ := exists_nat_ge (max 1 |x 1|)
      have hm1 : (1 : ℝ) ≤ m := (le_max_left _ _).trans hm
      have hmx := abs_le.1 ((le_max_right _ _).trans hm)
      have hm0 : (0 : ℝ) ∈ Icc (-m : ℝ) m := ⟨by linarith, by linarith⟩
      have hS : uIoc 0 (x 1) ⊆ Icc (-m : ℝ) m :=
        uIoc_subset_uIcc.trans (uIcc_subset_Icc hm0 hmx)
      have hsq := (integrableOn_pt (hD 1) m).mono_set
        (prod_mono (Subset.refl (Icc (-m : ℝ) m)) hS)
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hsq
      have hin := hsq.integral_prod_left
      have h01 : uIcc (0 : ℝ) 1 ⊆ Icc (-m : ℝ) m :=
        uIcc_subset_Icc hm0 ⟨by linarith, hm1⟩
      have hint : IntegrableOn (fun a => ∫ s in (0 : ℝ)..x 1, D 1 (pt a s)) (uIcc 0 1) := by
        have hrw : (fun a => ∫ s in (0 : ℝ)..x 1, D 1 (pt a s))
            = fun a => (if (0 : ℝ) ≤ x 1 then (1 : ℝ) else -1) *
              ∫ s in uIoc 0 (x 1), D 1 (pt a s) := by
          funext a; rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, smul_eq_mul]
        rw [hrw]
        exact Integrable.const_mul (IntegrableOn.mono_set hin h01) _
      exact hint.intervalIntegrable
  have hC : IntervalIntegrable (fun a => (∫ s in a..x 0, c 0 (pt s (x 1)))
      + ∫ s in (0 : ℝ)..x 1, c 1 (pt a s)) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ _ _
    refine Continuous.add ?_ ?_
    · have : (fun a => ∫ s in a..x 0, c 0 (pt s (x 1)))
          = fun a => -∫ s in x 0..a, c 0 (pt s (x 1)) := by
        funext a; rw [intervalIntegral.integral_symm]
      rw [this]
      exact (intervalIntegral.continuous_primitive (fun a b => hc0.intervalIntegrable a b) _).neg
    · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun a s => c 1 (pt a s)) ((hc 1).comp continuous_pt) _ _
  -- the inner integrals split for almost every `a`
  have hslice : ∀ᵐ a : ℝ, ∀ b b' : ℝ, IntervalIntegrable (fun s => D 1 (pt a s)) volume b b' := by
    filter_upwards [h1] with a ha b b'
    exact intervalIntegrable_of_nat ha b b'
  unfold prim
  rw [← intervalIntegral.integral_sub hC hF]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hslice] with a ha _
  simp only [Pi.sub_apply]
  rw [intervalIntegral.integral_sub (hc0.intervalIntegrable _ _) (hi0 _ _),
    intervalIntegral.integral_sub ((hc1 a).intervalIntegrable _ _) (ha _ _)]
  ring

/-! ### The smooth case -/

/-- For a smooth curl free field the primitive is a potential. -/
private lemma hasFDerivAt_prim {c : Fin 2 → Plane → ℝ} (hc : ∀ j, ContDiff ℝ ∞ (c j))
    (hcurl : ∀ x, fderiv ℝ (c 0) x (e 1) = fderiv ℝ (c 1) x (e 0)) (x : Plane) :
    HasFDerivAt (prim c)
      (c 0 x • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + c 1 x • EuclideanSpace.proj (1 : Fin 2))
      x := by
  set W : Plane → Plane →L[ℝ] ℝ := fun y =>
    c 0 y • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + c 1 y • EuclideanSpace.proj (1 : Fin 2)
    with hW
  have hdc : ∀ j, Differentiable ℝ (c j) := fun j => (hc j).differentiable (by simp)
  set π0 : Plane →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) with hπ0
  set π1 : Plane →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) with hπ1
  have hdW : ∀ y, HasFDerivAt W
      ((fderiv ℝ (c 0) y).smulRight π0 + (fderiv ℝ (c 1) y).smulRight π1) y := fun y =>
    ((hdc 0 y).hasFDerivAt.smul_const π0).add ((hdc 1 y).hasFDerivAt.smul_const π1)
  have hdec : ∀ u : Plane, u = u 0 • e 0 + u 1 • e 1 := fun u => (pt_self u).symm
  have hsym : ∀ a ∈ (univ : Set Plane), ∀ u v, fderiv ℝ W a u v = fderiv ℝ W a v u := by
    intro a _ u v
    rw [(hdW a).fderiv]
    have hexp : ∀ (j : Fin 2) (w : Plane),
        fderiv ℝ (c j) a w = w 0 * fderiv ℝ (c j) a (e 0) + w 1 * fderiv ℝ (c j) a (e 1) := by
      intro j w
      conv_lhs => rw [hdec w]
      simp
    simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply, _root_.smul_apply,
      hπ0, hπ1, PiLp.proj_apply, smul_eq_mul]
    rw [hexp 0 u, hexp 1 u, hexp 0 v, hexp 1 v, hcurl a]
    ring
  obtain ⟨V, hV⟩ := (convex_univ (𝕜 := ℝ) (E := Plane)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ (fun y _ => (hdW y).differentiableAt.differentiableWithinAt) hsym
  replace hV : ∀ y, HasFDerivAt V (W y) y := fun y => hV y (mem_univ y)
  have hVc : Continuous V := continuous_iff_continuousAt.2 fun y => (hV y).continuousAt
  have hW0 : ∀ y, W y (e 0) = c 0 y := fun y => by simp [hW, hπ0, hπ1, e]
  have hW1 : ∀ y, W y (e 1) = c 1 y := fun y => by simp [hW, hπ0, hπ1, e]
  have d0 : ∀ t s : ℝ, HasDerivAt (fun s => V (pt s t)) (c 0 (pt s t)) s := by
    intro t s
    have h : HasDerivAt (fun s => pt s t) (e 0) s := by
      simpa [pt] using ((hasDerivAt_id s).smul_const (e 0)).add_const (t • e 1)
    rw [← hW0]
    exact (hV _).comp_hasDerivAt s h
  have d1 : ∀ a s : ℝ, HasDerivAt (fun s => V (pt a s)) (c 1 (pt a s)) s := by
    intro a s
    have h : HasDerivAt (fun s => pt a s) (e 1) s := by
      simpa [pt] using ((hasDerivAt_id s).smul_const (e 1)).const_add (a • e 0)
    rw [← hW1]
    exact (hV _).comp_hasDerivAt s h
  have hprim : prim c = fun y => V y - ∫ a in (0 : ℝ)..1, V (pt a 0) := by
    funext y
    have hin : ∀ a : ℝ, ((∫ s in a..y 0, c 0 (pt s (y 1))) + ∫ s in (0 : ℝ)..y 1, c 1 (pt a s))
        = V y - V (pt a 0) := by
      intro a
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d0 (y 1) s)
          (((hc 0).continuous.comp (continuous_pt.comp
            (continuous_id.prodMk continuous_const))).intervalIntegrable _ _),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d1 a s)
          (((hc 1).continuous.comp (continuous_pt.comp
            (continuous_const.prodMk continuous_id))).intervalIntegrable _ _), pt_self]
      ring
    have hVa : Continuous fun a => V (pt a 0) :=
      hVc.comp (continuous_pt.comp (continuous_id.prodMk continuous_const))
    simp only [prim, hin]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hVa.intervalIntegrable _ _)]
    simp
  rw [hprim]
  exact (hV x).sub_const _

/-! ### Mollification -/

lemma fderiv_moll {f : Plane → ℝ} (hf : LocallyIntegrable f) (n : ℕ) (x v : Plane) :
    fderiv ℝ (moll n f) x v = ∫ y, fderiv ℝ (mollifier n) (x - y) v * f y := by
  have h := fderiv_conv_apply (φ := mollifier n) (contDiff_mollifier n)
    (hasCompactSupport_mollifier n) hf x v
  have hm : moll n f = (mollifier n ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) := rfl
  rw [hm, h, convolution_eq_swap]
  rfl

/-- Mollification preserves the vanishing of the curl. -/
private lemma fderiv_moll_curl {C : Fin 2 → Plane → ℝ} (hC : ∀ j, LocallyIntegrable (C j))
    (hcurl : ∀ η : Plane → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ x, (fderiv ℝ η x (e 0) * C 1 x - fderiv ℝ η x (e 1) * C 0 x) = 0)
    (n : ℕ) (x : Plane) :
    fderiv ℝ (moll n (C 0)) x (e 1) = fderiv ℝ (moll n (C 1)) x (e 0) := by
  have hρ : ContDiff ℝ ∞ (mollifier n : Plane → ℝ) := contDiff_mollifier n
  set η : Plane → ℝ := fun y => mollifier n (x - y) with hηdef
  have hη : ContDiff ℝ ∞ η := hρ.comp (contDiff_const.sub contDiff_id)
  have hηc : HasCompactSupport η :=
    (hasCompactSupport_mollifier n).comp_homeomorph (Homeomorph.subLeft x)
  have hd : ∀ y v, fderiv ℝ η y v = -fderiv ℝ (mollifier n) (x - y) v := by
    intro y v
    have h := ((hρ.differentiable (by simp) (x - y)).hasFDerivAt).comp y
      ((hasFDerivAt_id y).const_sub x)
    have h' : HasFDerivAt η (fderiv ℝ (mollifier n) (x - y) ∘SL
        (-ContinuousLinearMap.id ℝ Plane)) y := h
    rw [h'.fderiv]
    simp
  have hint : ∀ (j : Fin 2) (v : Plane),
      Integrable fun y => fderiv ℝ (mollifier n) (x - y) v * C j y := by
    intro j v
    have h := integrable_dirD_mul hη hηc (hC j) v
    simp only [hd, neg_mul] at h
    exact (Integrable.neg h).congr (Eventually.of_forall fun y => by simp)
  have h := hcurl η hη hηc
  simp only [hd, neg_mul] at h
  rw [integral_sub (f := fun y => -(fderiv ℝ (mollifier n) (x - y) (e 0) * C 1 y))
    (g := fun y => -(fderiv ℝ (mollifier n) (x - y) (e 1) * C 0 y))
    (hint 1 (e 0)).neg (hint 0 (e 1)).neg, integral_neg, integral_neg] at h
  rw [fderiv_moll (hC 0), fderiv_moll (hC 1)]
  linarith

/-- Mollifications converge in `L¹` of squares. -/
private lemma tendsto_setLIntegral_moll_sub {f : Plane → ℝ} (hf : LocallyIntegrable f) (R : ℝ) :
    Tendsto (fun n => ∫⁻ x in Q R, ‖moll n f x - f x‖ₑ) atTop (𝓝 0) := by
  set B : Set Plane := Metric.closedBall 0 (2 * R + 1) with hB
  set g := B.indicator f with hg
  have hgm : MemLp g 1 volume := by
    rw [memLp_one_iff_integrable, hg, integrable_indicator_iff measurableSet_closedBall]
    exact hf.integrableOn_isCompact (isCompact_closedBall _ _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_eLpNorm_moll_sub le_rfl ENNReal.one_ne_top hgm) (fun _ => zero_le) fun n => ?_
  have hmeas : AEStronglyMeasurable (moll n g - g) volume :=
    ((contDiff_moll n (hgm.locallyIntegrable le_rfl)).continuous.aestronglyMeasurable).sub
      hgm.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hmeas]
  refine le_trans ?_ (setLIntegral_le_lintegral (Q R) _)
  have hQm : MeasurableSet (Q R) := by
    have h0 : Measurable fun x : Plane => x 0 := (PiLp.continuous_apply 2 _ 0).measurable
    have h1 : Measurable fun x : Plane => x 1 := (PiLp.continuous_apply 2 _ 1).measurable
    exact (h0 measurableSet_Icc).inter (h1 measurableSet_Icc)
  refine (setLIntegral_congr_fun hQm fun x hx => ?_).le
  have hx' : ‖x‖ ≤ 2 * R := by simpa using Q_subset_closedBall hx
  have hxB : x ∈ B := by rw [hB, mem_closedBall_zero_iff]; linarith
  have hball : Metric.ball x (mollifierBump Plane n).rOut ⊆ B := by
    intro y hy
    have h1 : (mollifierBump Plane n).rOut ≤ 1 := by
      simp only [mollifierBump]
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have h2 : dist y x < 1 := (Metric.mem_ball.1 hy).trans_le h1
    have h3 := dist_triangle y x 0
    rw [dist_zero_right x] at h3
    rw [hB, Metric.mem_closedBall]
    linarith
  have hm : moll n g x = moll n f x := by
    rw [hg, moll_indicator_eq hball, moll_apply]
  rw [Pi.sub_apply, hm, hg, indicator_of_mem hxB]

/-- Passage to the limit under an integral against a bounded weight supported in a square. -/
private lemma tendsto_integral_mul {w u : Plane → ℝ} {v : ℕ → Plane → ℝ} {R : ℝ}
    (hw : Continuous w) (hwc : HasCompactSupport w) (hsupp : Function.support w ⊆ Q R)
    (hu : LocallyIntegrable u) (hv : ∀ n, LocallyIntegrable (v n))
    (h : Tendsto (fun n => ∫⁻ x in Q R, ‖v n x - u x‖ₑ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, w x * v n x) atTop (𝓝 (∫ x, w x * u x)) := by
  obtain ⟨M, hM⟩ := hw.bounded_above_of_compact_support hwc
  have hi : ∀ g : Plane → ℝ, LocallyIntegrable g → Integrable fun x => w x * g x := by
    intro g hg
    simpa only [smul_eq_mul] using hg.integrable_smul_left_of_hasCompactSupport hw hwc
  refine tendsto_integral_of_L1 _ (hi u hu).aestronglyMeasurable (Eventually.of_forall fun n => hi _ (hv n)) ?_
  have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) h (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) fun n => ?_
  dsimp only
  have hQm : MeasurableSet (Q R) := by
    have h0 : Measurable fun x : Plane => x 0 := (PiLp.continuous_apply 2 _ 0).measurable
    have h1 : Measurable fun x : Plane => x 1 := (PiLp.continuous_apply 2 _ 1).measurable
    exact (h0 measurableSet_Icc).inter (h1 measurableSet_Icc)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hQm]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ Q R
  · rw [indicator_of_mem hx, ← mul_sub, eNorm_mul]
    refine mul_le_mul' ?_ le_rfl
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hM x)
  · have : w x = 0 := by
      by_contra h0
      exact hx (hsupp h0)
    simp [this]

/-- The weak Poincaré lemma for a strongly measurable field. -/
private lemma exists_potential {D : Fin 2 → Plane → ℝ} (hDm : ∀ j, StronglyMeasurable (D j))
    (hD : ∀ j, LocallyIntegrable (D j))
    (hcurl : ∀ η : Plane → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ x, (fderiv ℝ η x (e 0) * D 1 x - fderiv ℝ η x (e 1) * D 0 x) = 0) :
    ∃ φ : Plane → ℝ, ∀ j, HasWeakDeriv univ (e j) φ (D j) := by
  have hsm := stronglyMeasurable_prim hDm
  -- the primitive is locally integrable
  have hfin : ∀ R : ℝ, 1 ≤ R → ∫⁻ x in Q R, ‖prim D x‖ₑ < ⊤ := by
    intro R hR
    refine (setLIntegral_prim_le hDm hR).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨?_, ?_⟩))
    · exact (integrableOn_Q (hD 0) R).hasFiniteIntegral
    · exact (integrableOn_Q (hD 1) R).hasFiniteIntegral
  have hcpt : ∀ K : Set Plane, IsCompact K → ∃ R : ℝ, 1 ≤ R ∧ K ⊆ Q R := by
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    exact ⟨max R 1, le_max_right _ _,
      (hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))).trans
        (closedBall_subset_Q _)⟩
  have hu : LocallyIntegrable (prim D) := by
    rw [locallyIntegrable_iff]
    intro K hK
    obtain ⟨R, hR, hKR⟩ := hcpt K hK
    exact IntegrableOn.mono_set ⟨hsm.aestronglyMeasurable, hfin R hR⟩ hKR
  -- the mollified fields
  set c : ℕ → Fin 2 → Plane → ℝ := fun n j => moll n (D j) with hcdef
  have hc : ∀ n j, ContDiff ℝ ∞ (c n j) := fun n j => contDiff_moll n (hD j)
  have hder : ∀ n x, HasFDerivAt (prim (c n)) (c n 0 x • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
      + c n 1 x • EuclideanSpace.proj (1 : Fin 2)) x := fun n =>
    hasFDerivAt_prim (hc n) (fderiv_moll_curl hD hcurl n)
  have hpc : ∀ n, Continuous (prim (c n)) := fun n =>
    continuous_iff_continuousAt.2 fun x => (hder n x).continuousAt
  have hconv : ∀ R : ℝ, 1 ≤ R →
      Tendsto (fun n => ∫⁻ x in Q R, ‖prim (c n) x - prim D x‖ₑ) atTop (𝓝 0) := by
    intro R hR
    have h0 := tendsto_setLIntegral_moll_sub (hD 0) R
    have h1 := tendsto_setLIntegral_moll_sub (hD 1) R
    have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 * R + 4 * R ^ 2)) (h0.add h1)
      (Or.inr ENNReal.ofReal_ne_top)
    rw [add_zero, mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) fun n => ?_
    have hae := prim_sub_ae (c := c n) (fun j => (hc n j).continuous) hD
    have heq : ∫⁻ x in Q R, ‖prim (c n) x - prim D x‖ₑ
        = ∫⁻ x in Q R, ‖prim (fun j => c n j - D j) x‖ₑ :=
      lintegral_congr_ae (ae_restrict_of_ae (hae.mono fun x hx => by dsimp only; rw [hx]))
    dsimp only
    rw [heq]
    exact setLIntegral_prim_le (fun j => (hc n j).continuous.stronglyMeasurable.sub (hDm j)) hR
  refine ⟨prim D, fun j => ⟨hu.locallyIntegrableOn _, (hD j).locallyIntegrableOn _,
    fun ψ hψ hψc _ => ?_⟩⟩
  obtain ⟨R, hR, hsupp⟩ := hcpt _ hψc.isCompact
  have hd : Continuous fun x => fderiv ℝ ψ x (e j) := (contDiff_dirD hψ (e j)).continuous
  have hdc : HasCompactSupport fun x => fderiv ℝ ψ x (e j) := hψc.fderiv_apply ℝ (e j)
  have hds : Function.support (fun x => fderiv ℝ ψ x (e j)) ⊆ Q R :=
    (subset_tsupport _).trans ((tsupport_fderiv_apply_subset ℝ (e j)).trans hsupp)
  have hL := tendsto_integral_mul hd hdc hds hu (fun n => (hpc n).locallyIntegrable) (hconv R hR)
  have hRt := tendsto_integral_mul hψ.continuous hψc ((subset_tsupport ψ).trans hsupp) (hD j)
    (fun n => (hc n j).continuous.locallyIntegrable)
    (tendsto_setLIntegral_moll_sub (hD j) R)
  have hibp : ∀ n, ∫ x, fderiv ℝ ψ x (e j) * prim (c n) x = -∫ x, ψ x * c n j x := by
    intro n
    have hD1 : ∀ x, fderiv ℝ (prim (c n)) x (e j) = c n j x := by
      intro x
      rw [(hder n x).fderiv]
      fin_cases j <;> simp [e]
    have hcj : Continuous fun x => fderiv ℝ (prim (c n)) x (e j) := by
      simp only [hD1]; exact (hc n j).continuous
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Plane))
      (f := prim (c n)) (g := ψ) (v := e j)
      (by
        simp only [hD1]
        exact ((hc n j).continuous.mul hψ.continuous).integrable_of_hasCompactSupport
          hψc.mul_left)
      (((hpc n).mul hd).integrable_of_hasCompactSupport hdc.mul_left)
      (((hpc n).mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left)
      (fun x _ => (hder n x).differentiableAt)
      (fun x _ => (hψ.differentiable (by simp)).differentiableAt)
    simp only [hD1] at h
    calc ∫ x, fderiv ℝ ψ x (e j) * prim (c n) x
        = ∫ x, prim (c n) x * fderiv ℝ ψ x (e j) := by simp only [mul_comm]
      _ = -∫ x, c n j x * ψ x := h
      _ = -∫ x, ψ x * c n j x := by simp only [mul_comm]
  simp only [smul_eq_mul]
  exact tendsto_nhds_unique hL (by simp only [hibp]; exact hRt.neg)

end Poincare

/-- **Weak Poincaré lemma** on `ℝ²`: a locally integrable vector field whose curl vanishes in the
sense of distributions is the weak gradient of a (locally integrable) function. -/
theorem exists_hasWeakDeriv_of_curl_free {C : Fin 2 → Plane → ℝ}
    (hC : ∀ j, LocallyIntegrable (C j))
    (hcurl : ∀ η : Plane → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ x, (fderiv ℝ η x (e 0) * C 1 x - fderiv ℝ η x (e 1) * C 0 x) = 0) :
    ∃ φ : Plane → ℝ, ∀ j, HasWeakDeriv univ (e j) φ (C j) := by
  have hm : ∀ j, AEStronglyMeasurable (C j) volume := fun j => (hC j).aestronglyMeasurable
  set D : Fin 2 → Plane → ℝ := fun j => (hm j).mk (C j) with hDdef
  have hae : ∀ j, C j =ᵐ[volume] D j := fun j => (hm j).ae_eq_mk
  have hD : ∀ j, LocallyIntegrable (D j) := fun j => (hC j).congr (hae j)
  obtain ⟨φ, hφ⟩ := Poincare.exists_potential (D := D) (fun j => (hm j).stronglyMeasurable_mk) hD
    fun η hη hc => by
      rw [← hcurl η hη hc]
      refine integral_congr_ae ?_
      filter_upwards [hae 0, hae 1] with x h0 h1
      rw [h0, h1]
  exact ⟨φ, fun j => (hφ j).congr_ae EventuallyEq.rfl (ae_restrict_of_ae (hae j).symm)⟩

end Magnetic
