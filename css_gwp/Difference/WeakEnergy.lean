module

public import css_gwp.Difference.WeakEnergy.Mollify
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Complex.RealDeriv
import css_gwp.Magnetic.Analysis.SobolevScalar.Mollify

/-!
# The localised energy identity for weak solutions

If `∂_t u = ∂_j f_j + g` in the sense of distributions, with `u ∈ H¹_loc ∩ L⁴_loc`,
`f ∈ L²_loc` and `g ∈ L^{4/3}_loc` continuous in time at `t`, then
`d/dt ∫ η |u|² = 2 Re ∫ -∂_j(η ū) f_j + η ū g` at `t`.

The proof mollifies in space. The derivative of `∫ η |ρ_n * u|²` converges to the right side,
jointly as `n → ∞` and the time tends to `t`; the mean value inequality and `n → ∞` conclude.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff ComplexConjugate

public section

namespace Magnetic

private theorem holderTriple_four : ENNReal.HolderTriple 4 (4 / 3) 1 := ⟨by
  rw [ENNReal.inv_div (Or.inr (by norm_num)) (Or.inr (by norm_num)), inv_one, ← one_div,
    ENNReal.div_add_div_same, show (1 : ℝ≥0∞) + 3 = 4 by norm_num,
    ENNReal.div_self (by norm_num) (by norm_num)]⟩

private theorem one_le_four_thirds : (1 : ℝ≥0∞) ≤ 4 / 3 := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

private theorem four_thirds_ne_top : (4 / 3 : ℝ≥0∞) ≠ ⊤ :=
  ENNReal.div_ne_top (by norm_num) (by norm_num)

/-! ### The data on a large ball -/

/-- The closed ball of radius `R + 2`, where `R` is a radius for the support of the cut-off. -/
private noncomputable abbrev bigBall (R : ℝ) : Set Plane := closedBall (0 : Plane) (R + 2)

/-- The membership and the continuity at `t`, in the spaces of the identity, on `bigBall R`. -/
private structure LocData (a b t R : ℝ) (u : ℝ → Plane → ℂ) (du f : ℝ → Fin 2 → Plane → ℂ)
    (g : ℝ → Plane → ℂ) : Prop where
  /-- `u(r) ∈ L⁴`. -/
  mu4 : ∀ r ∈ Ioo a b, MemLp (u r) 4 (volume.restrict (bigBall R))
  /-- `u(r) ∈ L²`. -/
  mu2 : ∀ r ∈ Ioo a b, MemLp (u r) 2 (volume.restrict (bigBall R))
  /-- `∇u(r) ∈ L²`. -/
  mdu : ∀ r ∈ Ioo a b, ∀ j, MemLp (du r j) 2 (volume.restrict (bigBall R))
  /-- `f(r) ∈ L²`. -/
  mf : ∀ r ∈ Ioo a b, ∀ j, MemLp (f r j) 2 (volume.restrict (bigBall R))
  /-- `g(r) ∈ L^{4/3}`. -/
  mg : ∀ r ∈ Ioo a b, MemLp (g r) (4 / 3) (volume.restrict (bigBall R))
  /-- `u` is continuous at `t` in `L⁴`. -/
  cu4 : Tendsto (fun r => eLpNorm (fun x => u r x - u t x) 4 (volume.restrict (bigBall R)))
    (𝓝 t) (𝓝 0)
  /-- `u` is continuous at `t` in `L²`. -/
  cu2 : Tendsto (fun r => eLpNorm (fun x => u r x - u t x) 2 (volume.restrict (bigBall R)))
    (𝓝 t) (𝓝 0)
  /-- `∇u` is continuous at `t` in `L²`. -/
  cdu : ∀ j, Tendsto (fun r => eLpNorm (fun x => du r j x - du t j x) 2
    (volume.restrict (bigBall R))) (𝓝 t) (𝓝 0)
  /-- `f` is continuous at `t` in `L²`. -/
  cf : ∀ j, Tendsto (fun r => eLpNorm (fun x => f r j x - f t j x) 2
    (volume.restrict (bigBall R))) (𝓝 t) (𝓝 0)
  /-- `g` is continuous at `t` in `L^{4/3}`. -/
  cg : Tendsto (fun r => eLpNorm (fun x => g r x - g t x) (4 / 3) (volume.restrict (bigBall R)))
    (𝓝 t) (𝓝 0)

/-- The local hypotheses of the identity give `LocData`. -/
private lemma locData_of {a b t R : ℝ} (ht : t ∈ Ioo a b) {u : ℝ → Plane → ℂ}
    {du f : ℝ → Fin 2 → Plane → ℂ} {g : ℝ → Plane → ℂ}
    (hloc : ∀ r ∈ Ioo a b, ∀ R : ℝ, MemLp (u r) 4 (volume.restrict (Metric.ball 0 R)) ∧
      (∀ j, MemLp (du r j) 2 (volume.restrict (Metric.ball 0 R)) ∧
        MemLp (f r j) 2 (volume.restrict (Metric.ball 0 R))) ∧
      MemLp (g r) (4 / 3) (volume.restrict (Metric.ball 0 R)))
    (hcont : ∀ R : ℝ, Tendsto (fun r => eLpNorm (fun x => u r x - u t x) 4
          (volume.restrict (Metric.ball 0 R)) +
        ∑ j, (eLpNorm (fun x => du r j x - du t j x) 2 (volume.restrict (Metric.ball 0 R)) +
          eLpNorm (fun x => f r j x - f t j x) 2 (volume.restrict (Metric.ball 0 R))) +
        eLpNorm (fun x => g r x - g t x) (4 / 3) (volume.restrict (Metric.ball 0 R)))
      (𝓝 t) (𝓝 0)) : LocData a b t R u du f g := by
  set μ : Measure Plane := volume.restrict (bigBall R) with hμ
  have : IsFiniteMeasure μ := ⟨by
    rw [hμ]
    simpa using (measure_closedBall_lt_top (μ := volume) (x := (0 : Plane)) (r := R + 2))⟩
  have hμle : μ ≤ volume.restrict (ball 0 (R + 3)) :=
    Measure.restrict_mono (closedBall_subset_ball (by linarith)) le_rfl
  have hev : ∀ᶠ r in 𝓝 t, r ∈ Ioo a b := Ioo_mem_nhds ht.1 ht.2
  have hmu4 : ∀ r ∈ Ioo a b, MemLp (u r) 4 μ := fun r hr =>
    (hloc r hr (R + 3)).1.mono_measure hμle
  have hsq : ∀ {F : ℝ → ℝ≥0∞}, (∀ r, F r ≤ eLpNorm (fun x => u r x - u t x) 4
          (volume.restrict (Metric.ball 0 (R + 3))) +
        ∑ j, (eLpNorm (fun x => du r j x - du t j x) 2 (volume.restrict (Metric.ball 0 (R + 3))) +
          eLpNorm (fun x => f r j x - f t j x) 2 (volume.restrict (Metric.ball 0 (R + 3)))) +
        eLpNorm (fun x => g r x - g t x) (4 / 3) (volume.restrict (Metric.ball 0 (R + 3)))) →
      Tendsto F (𝓝 t) (𝓝 0) := fun h =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hcont (R + 3))
      (fun _ => zero_le) h
  -- each of the `du`, `f` terms is one summand of the sum
  have hterm : ∀ (r : ℝ) (j : Fin 2),
      eLpNorm (fun x => du r j x - du t j x) 2 (volume.restrict (Metric.ball 0 (R + 3))) +
        eLpNorm (fun x => f r j x - f t j x) 2 (volume.restrict (Metric.ball 0 (R + 3))) ≤
      ∑ j, (eLpNorm (fun x => du r j x - du t j x) 2 (volume.restrict (Metric.ball 0 (R + 3))) +
        eLpNorm (fun x => f r j x - f t j x) 2 (volume.restrict (Metric.ball 0 (R + 3)))) :=
    fun r j => Finset.single_le_sum (f := fun j =>
      eLpNorm (fun x => du r j x - du t j x) 2 (volume.restrict (Metric.ball 0 (R + 3))) +
        eLpNorm (fun x => f r j x - f t j x) 2 (volume.restrict (Metric.ball 0 (R + 3))))
      (fun _ _ => zero_le) (Finset.mem_univ j)
  have hcu4 : Tendsto (fun r => eLpNorm (fun x => u r x - u t x) 4 μ) (𝓝 t) (𝓝 0) :=
    hsq fun r => (eLpNorm_mono_measure _ hμle).trans (le_self_add.trans le_self_add)
  refine
    { mu4 := hmu4
      mu2 := fun r hr => (hmu4 r hr).mono_exponent (by norm_num)
      mdu := fun r hr j => ((hloc r hr (R + 3)).2.1 j).1.mono_measure hμle
      mf := fun r hr j => ((hloc r hr (R + 3)).2.1 j).2.mono_measure hμle
      mg := fun r hr => (hloc r hr (R + 3)).2.2.mono_measure hμle
      cu4 := hcu4
      cu2 := tendsto_eLpNorm_of_exponent_le (by norm_num) two_ne_zero
        (hev.mono fun r hr => ((hmu4 r hr).sub (hmu4 t ht)).aestronglyMeasurable) hcu4
      cdu := fun j => hsq fun r => ?_
      cf := fun j => hsq fun r => ?_
      cg := hsq fun r => (eLpNorm_mono_measure _ hμle).trans le_add_self }
  · refine (eLpNorm_mono_measure _ hμle).trans (le_trans ?_ (le_add_right le_add_self))
    exact le_self_add.trans (hterm r j)
  · refine (eLpNorm_mono_measure _ hμle).trans (le_trans ?_ (le_add_right le_add_self))
    exact le_add_self.trans (hterm r j)

/-! ### The cut-off -/

/-- The cut-off and its derivative vanish outside the ball of radius `R`. -/
private lemma cut_eq_zero {η : Plane → ℝ} {R : ℝ} (hR : tsupport η ⊆ ball (0 : Plane) R)
    {x : Plane} (hx : x ∉ ball (0 : Plane) R) : η x = 0 ∧ fderiv ℝ η x = 0 := by
  have h1 : x ∉ tsupport η := fun h => hx (hR h)
  exact ⟨image_eq_zero_of_notMem_tsupport h1,
    image_eq_zero_of_notMem_tsupport fun h => h1 (tsupport_fderiv_subset ℝ h)⟩

/-- The ball of radius `R` lies in `bigBall R`. -/
private lemma mem_bigBall {R : ℝ} {x : Plane} (hx : x ∈ ball (0 : Plane) R) : x ∈ bigBall R :=
  closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx)

/-! ### The right side of the identity -/

/-- The right side `∫ -∂_j(η v̄) h_j + η v̄ k`, with `∂_j v = dv_j`. -/
private noncomputable def rhsForm (η : Plane → ℝ) (v : Plane → ℂ) (dv h : Fin 2 → Plane → ℂ)
    (k : Plane → ℂ) : ℂ :=
  -(∑ j, ((∫ x, ((fderiv ℝ η x (e j) : ℝ) : ℂ) * conj (v x) * h j x) +
      ∫ x, (η x : ℂ) * conj (dv j x) * h j x)) + ∫ x, (η x : ℂ) * conj (v x) * k x

/-- The weights `η` and `∂_j η` are continuous and bounded. -/
private lemma weight_bounds {η : Plane → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    (Continuous (fun x => (η x : ℂ)) ∧ ∃ C, ∀ x, ‖(η x : ℂ)‖ ≤ C) ∧
    ∀ j : Fin 2, Continuous (fun x => ((fderiv ℝ η x (e j) : ℝ) : ℂ)) ∧
      ∃ C, ∀ x, ‖((fderiv ℝ η x (e j) : ℝ) : ℂ)‖ ≤ C := by
  have hwc : Continuous (fun x => (η x : ℂ)) := Complex.continuous_ofReal.comp hη.continuous
  have hdwc : ∀ j : Fin 2, Continuous (fun x => ((fderiv ℝ η x (e j) : ℝ) : ℂ)) := fun j =>
    Complex.continuous_ofReal.comp ((hη.continuous_fderiv (by simp)).clm_apply continuous_const)
  exact ⟨⟨hwc, hwc.bounded_above_of_compact_support (SobolevScalar.hasCompactSupport_ofReal hηc)⟩,
    fun j => ⟨hdwc j, (hdwc j).bounded_above_of_compact_support
      (SobolevScalar.hasCompactSupport_ofReal (hηc.fderiv_apply ℝ (e j)))⟩⟩

/-- A function of `L^p (bigBall R)`, extended by zero, is in `L^p`. -/
private lemma memLp_bigBall_indicator {R : ℝ} {p : ℝ≥0∞} {h : Plane → ℂ}
    (hh : MemLp h p (volume.restrict (bigBall R))) :
    MemLp ((bigBall R).indicator h) p volume :=
  (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).2 hh

/-- A function of `L^p (bigBall R)`, `p ≥ 1`, extended by zero, is locally integrable. -/
private lemma locInt_bigBall_indicator {R : ℝ} {p : ℝ≥0∞} {h : Plane → ℂ} (hp : 1 ≤ p)
    (hh : MemLp h p (volume.restrict (bigBall R))) :
    LocallyIntegrable ((bigBall R).indicator h) volume :=
  (integrable_indicator_of_memLp measurableSet_closedBall measure_closedBall_lt_top.ne hp
    hh).locallyIntegrable

/-- The right side of the mollified data converges to the right side of the data, jointly as
`n → ∞` and the time tends to `t`. -/
private lemma tendsto_rhsForm_moll {a b t R : ℝ} (ht : t ∈ Ioo a b) {u : ℝ → Plane → ℂ}
    {du f : ℝ → Fin 2 → Plane → ℂ} {g : ℝ → Plane → ℂ} (L : LocData a b t R u du f g)
    {η : Plane → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    Tendsto (fun z : ℕ × ℝ => rhsForm η (moll z.1 ((bigBall R).indicator (u z.2)))
        (fun j => moll z.1 ((bigBall R).indicator (du z.2 j)))
        (fun j => moll z.1 ((bigBall R).indicator (f z.2 j)))
        (moll z.1 ((bigBall R).indicator (g z.2)))) (atTop ×ˢ 𝓝 t)
      (𝓝 (rhsForm η ((bigBall R).indicator (u t)) (fun j => (bigBall R).indicator (du t j))
        (fun j => (bigBall R).indicator (f t j)) ((bigBall R).indicator (g t)))) := by
  have := holderTriple_four
  have h43 := one_le_four_thirds
  have h43' := four_thirds_ne_top
  have hS : MeasurableSet (bigBall R) := measurableSet_closedBall
  have : IsFiniteMeasure (volume.restrict (bigBall R)) := ⟨by
    simpa using (measure_closedBall_lt_top (μ := volume) (x := (0 : Plane)) (r := R + 2))⟩
  have hev : ∀ᶠ r in 𝓝 t, r ∈ Ioo a b := Ioo_mem_nhds ht.1 ht.2
  have cU4 := tendsto_eLpNorm_moll_indicator (t := t) (p := 4) hS (by norm_num) (by norm_num)
    (hev.mono L.mu4) (L.mu4 t ht) L.cu4
  have cU2 := tendsto_eLpNorm_moll_indicator (t := t) (p := 2) hS one_le_two (by norm_num)
    (hev.mono L.mu2) (L.mu2 t ht) L.cu2
  have cDU := fun j => tendsto_eLpNorm_moll_indicator (t := t) (p := 2) hS one_le_two
    (by norm_num) (hev.mono fun r hr => L.mdu r hr j) (L.mdu t ht j) (L.cdu j)
  have cF := fun j => tendsto_eLpNorm_moll_indicator (t := t) (p := 2) hS one_le_two
    (by norm_num) (hev.mono fun r hr => L.mf r hr j) (L.mf t ht j) (L.cf j)
  have cG := tendsto_eLpNorm_moll_indicator (t := t) (p := 4 / 3) hS h43 h43'
    (hev.mono L.mg) (L.mg t ht) L.cg
  have mM : ∀ {p : ℝ≥0∞} {h : Plane → ℂ}, 1 ≤ p → p ≠ ⊤ →
      MemLp h p (volume.restrict (bigBall R)) → ∀ n,
      MemLp (moll n ((bigBall R).indicator h)) p volume :=
    fun hp hp' hh n => memLp_moll hp hp' n (memLp_bigBall_indicator hh)
  have mI : ∀ {p : ℝ≥0∞} {h : Plane → ℂ}, MemLp h p (volume.restrict (bigBall R)) →
      MemLp ((bigBall R).indicator h) p volume := memLp_bigBall_indicator
  have hsnd : ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝 t, z.2 ∈ Ioo a b := tendsto_snd.eventually hev
  obtain ⟨⟨hwc, Cw, hCw⟩, hdw⟩ := weight_bounds hη hηc
  refine (tendsto_finsetSum _ fun j _ => Tendsto.add ?_ ?_).neg.add ?_
  · obtain ⟨hdwc, C, hC⟩ := hdw j
    exact tendsto_integral_mul_conj_mul (p := 2) (q := 2) one_le_two one_le_two
      hdwc.aestronglyMeasurable hC (mI (L.mu2 t ht)) (mI (L.mf t ht j))
      (hsnd.mono fun z hz => mM one_le_two (by norm_num) (L.mu2 _ hz) _)
      (hsnd.mono fun z hz => mM one_le_two (by norm_num) (L.mf _ hz j) _) cU2 (cF j)
  · exact tendsto_integral_mul_conj_mul (p := 2) (q := 2) one_le_two one_le_two
      hwc.aestronglyMeasurable hCw (mI (L.mdu t ht j)) (mI (L.mf t ht j))
      (hsnd.mono fun z hz => mM one_le_two (by norm_num) (L.mdu _ hz j) _)
      (hsnd.mono fun z hz => mM one_le_two (by norm_num) (L.mf _ hz j) _) (cDU j) (cF j)
  · exact tendsto_integral_mul_conj_mul (p := 4) (q := 4 / 3) (by norm_num) h43
      hwc.aestronglyMeasurable hCw (mI (L.mu4 t ht)) (mI (L.mg t ht))
      (hsnd.mono fun z hz => mM (by norm_num) (by norm_num) (L.mu4 _ hz) _)
      (hsnd.mono fun z hz => mM h43 h43' (L.mg _ hz) _) cU4 cG

/-- For the data themselves, the right side is the integral in the statement of the identity. -/
private lemma rhsForm_indicator_eq {a b t R : ℝ} (ht : t ∈ Ioo a b) {u : ℝ → Plane → ℂ}
    {du f : ℝ → Fin 2 → Plane → ℂ} {g : ℝ → Plane → ℂ} (L : LocData a b t R u du f g)
    {η : Plane → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hR : tsupport η ⊆ ball (0 : Plane) R) :
    rhsForm η ((bigBall R).indicator (u t)) (fun j => (bigBall R).indicator (du t j))
        (fun j => (bigBall R).indicator (f t j)) ((bigBall R).indicator (g t)) =
      ∫ x, (-(∑ j, (((fderiv ℝ η x (e j) : ℝ) : ℂ) * conj (u t x) +
        (η x : ℂ) * conj (du t j x)) * f t j x) + (η x : ℂ) * conj (u t x) * g t x) := by
  have := holderTriple_four
  set S : Set Plane := bigBall R with hSd
  set w : Plane → ℂ := fun x => (η x : ℂ) with hw
  set dw : Fin 2 → Plane → ℂ := fun j x => ((fderiv ℝ η x (e j) : ℝ) : ℂ) with hdwd
  obtain ⟨⟨hwc, Cw, hCw⟩, hdw⟩ := weight_bounds hη hηc
  have i1 : ∀ j, Integrable (fun x => dw j x * conj (S.indicator (u t) x) *
      S.indicator (f t j) x) volume := fun j => by
    obtain ⟨hdwc, C, hC⟩ := hdw j
    exact (memLp_mul_conj hdwc.aestronglyMeasurable hC two_ne_zero
      (memLp_bigBall_indicator (L.mu2 t ht))).integrable_mul
        (memLp_bigBall_indicator (L.mf t ht j))
  have i2 : ∀ j, Integrable (fun x => w x * conj (S.indicator (du t j) x) *
      S.indicator (f t j) x) volume := fun j =>
    (memLp_mul_conj hwc.aestronglyMeasurable hCw two_ne_zero
      (memLp_bigBall_indicator (L.mdu t ht j))).integrable_mul
        (memLp_bigBall_indicator (L.mf t ht j))
  have i3 : Integrable (fun x => w x * conj (S.indicator (u t) x) * S.indicator (g t) x)
      volume :=
    (memLp_mul_conj (p := 4) hwc.aestronglyMeasurable hCw (by norm_num)
      (memLp_bigBall_indicator (L.mu4 t ht))).integrable_mul (q := 4 / 3)
        (memLp_bigBall_indicator (L.mg t ht))
  have hs : Integrable (fun x => ∑ j, (dw j x * conj (S.indicator (u t) x) *
      S.indicator (f t j) x + w x * conj (S.indicator (du t j) x) * S.indicator (f t j) x))
      volume := integrable_finsetSum _ fun j _ => (i1 j).add (i2 j)
  have hsplit : rhsForm η (S.indicator (u t)) (fun j => S.indicator (du t j))
        (fun j => S.indicator (f t j)) (S.indicator (g t)) =
      ∫ x, (-(∑ j, (dw j x * conj (S.indicator (u t) x) * S.indicator (f t j) x +
        w x * conj (S.indicator (du t j) x) * S.indicator (f t j) x)) +
      w x * conj (S.indicator (u t) x) * S.indicator (g t) x) := by
    have h1 : (∫ x, (-(∑ j, (dw j x * conj (S.indicator (u t) x) * S.indicator (f t j) x +
            w x * conj (S.indicator (du t j) x) * S.indicator (f t j) x)) +
          w x * conj (S.indicator (u t) x) * S.indicator (g t) x)) =
        (∫ x, -(∑ j, (dw j x * conj (S.indicator (u t) x) * S.indicator (f t j) x +
            w x * conj (S.indicator (du t j) x) * S.indicator (f t j) x))) +
          ∫ x, w x * conj (S.indicator (u t) x) * S.indicator (g t) x :=
      integral_add hs.neg i3
    have h2 : ∀ j, (∫ x, (dw j x * conj (S.indicator (u t) x) * S.indicator (f t j) x +
          w x * conj (S.indicator (du t j) x) * S.indicator (f t j) x)) =
        (∫ x, dw j x * conj (S.indicator (u t) x) * S.indicator (f t j) x) +
          ∫ x, w x * conj (S.indicator (du t j) x) * S.indicator (f t j) x :=
      fun j => integral_add (i1 j) (i2 j)
    rw [h1, integral_neg, integral_finsetSum _ fun j _ => (i1 j).fun_add (i2 j)]
    simp only [h2]
    rfl
  rw [hsplit]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ S
  · simp only [indicator_of_mem hx, hw, hdwd, add_mul]
  · have h0 := cut_eq_zero hR fun h => hx (mem_bigBall h)
    simp only [hw, hdwd, h0.1, h0.2, _root_.zero_apply, Complex.ofReal_zero,
      zero_mul, add_zero, Finset.sum_const_zero, neg_zero]

/-! ### The mollified energy -/

/-- The mollified energies converge to the energy. -/
private lemma tendsto_energy_moll {R : ℝ} {v : Plane → ℂ}
    (hv : MemLp v 2 (volume.restrict (bigBall R))) {η : Plane → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hR : tsupport η ⊆ ball (0 : Plane) R) :
    Tendsto (fun n => ∫ x, η x * ‖moll n ((bigBall R).indicator v) x‖ ^ 2) atTop
      (𝓝 (∫ x, η x * ‖v x‖ ^ 2)) := by
  obtain ⟨⟨hwc, Cw, hCw⟩, -⟩ := weight_bounds hη hηc
  have hsqint : ∀ z : Plane → ℂ,
      (∫ x, (η x : ℂ) * conj (z x) * z x) = ((∫ x, η x * ‖z x‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [mul_assoc, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
  have hm := memLp_bigBall_indicator hv
  have hc := tendsto_eLpNorm_moll_sub one_le_two (by norm_num) hm
  have h1 := tendsto_integral_mul_conj_mul (l := atTop) (p := 2) (q := 2) one_le_two one_le_two
    hwc.aestronglyMeasurable hCw hm hm
    (Eventually.of_forall fun n => memLp_moll one_le_two (by norm_num) n hm)
    (Eventually.of_forall fun n => memLp_moll one_le_two (by norm_num) n hm) hc hc
  simp only [hsqint] at h1
  have h2 : (∫ x, η x * ‖(bigBall R).indicator v x‖ ^ 2) = ∫ x, η x * ‖v x‖ ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ bigBall R
    · simp only [indicator_of_mem hx]
    · simp only [(cut_eq_zero hR fun h => hx (mem_bigBall h)).1, zero_mul]
  rw [h2] at h1
  have h3 := (Complex.continuous_re.tendsto _).comp h1
  simpa [Function.comp_def] using h3

/-- The time derivative of the mollification at a point of the ball of radius `R`: the equation
tested against the mollifier centred at that point. -/
private lemma hasDerivAt_moll_apply {a b t R : ℝ} {u : ℝ → Plane → ℂ}
    {du f : ℝ → Fin 2 → Plane → ℂ} {g : ℝ → Plane → ℂ} (L : LocData a b t R u du f g)
    (hu : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ r ∈ Ioo a b,
      HasDerivAt (fun r => ∫ x, u r x * (ψ x : ℂ))
        (∫ x, (-(∑ j, ((fderiv ℝ ψ x (e j) : ℝ) : ℂ) * f r j x) + g r x * (ψ x : ℂ))) r)
    (n : ℕ) {x : Plane} (hx : x ∈ ball (0 : Plane) R) {r : ℝ} (hr : r ∈ Ioo a b) :
    HasDerivAt (fun r => moll n ((bigBall R).indicator (u r)) x)
      (∑ j, fderiv ℝ (moll n ((bigBall R).indicator (f r j))) x (e j) +
        moll n ((bigBall R).indicator (g r)) x) r := by
  set S : Set Plane := bigBall R with hSd
  have hS : MeasurableSet S := measurableSet_closedBall
  have hSf : volume S ≠ ⊤ := measure_closedBall_lt_top.ne
  have hnear : ∀ y, y ∉ S → 1 ≤ dist x y := fun y hy => by
    have h1 : dist x 0 < R := hx
    have h2 : R + 2 < dist y 0 := not_le.1 hy
    have h3 := dist_triangle y x 0
    rw [dist_comm y x] at h3
    linarith
  set ψ : Plane → ℝ := fun y => mollifier n (x - y) with hψ
  have hψs : ContDiff ℝ ∞ ψ := (contDiff_mollifier n).comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport ψ :=
    (hasCompactSupport_mollifier n).comp_homeomorph (Homeomorph.subLeft x)
  have hψ0 : ∀ y, y ∉ S → ψ y = 0 ∧ fderiv ℝ (mollifier n : Plane → ℝ) (x - y) = 0 :=
    fun y hy => mollifier_sub_eq_zero (hnear y hy)
  have hψd : ∀ y v, fderiv ℝ ψ y v = -fderiv ℝ (mollifier n : Plane → ℝ) (x - y) v := by
    intro y v
    have h1 : HasFDerivAt ψ ((fderiv ℝ (mollifier n : Plane → ℝ) (x - y)).comp
        (-ContinuousLinearMap.id ℝ Plane)) y :=
      (((contDiff_mollifier n).differentiable (by simp)) (x - y)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).const_sub x)
    simp [h1.fderiv]
  have h1 : (fun r => moll n (S.indicator (u r)) x) = fun r => ∫ y, u r y * (ψ y : ℂ) := by
    funext r'
    simp only [moll_apply]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ S
    · simp only [indicator_of_mem hy, Complex.real_smul, hψ, mul_comm]
    · simp only [indicator_of_notMem hy, smul_zero, (hψ0 y hy).1, Complex.ofReal_zero, mul_zero]
  rw [h1]
  refine (hu ψ hψs hψc r hr).congr_deriv ?_
  have hint : ∀ {p : ℝ≥0∞} {h : Plane → ℂ}, 1 ≤ p → MemLp h p (volume.restrict S) →
      ∀ v : Plane, Integrable (fun y => fderiv ℝ (mollifier n : Plane → ℝ) (x - y) v •
        S.indicator h y) volume := fun hp hh v => by
    refine (locInt_bigBall_indicator hp hh).integrable_smul_left_of_hasCompactSupport ?_ ?_
    · exact (((contDiff_mollifier n).continuous_fderiv (by simp)).comp
        (continuous_const.sub continuous_id)).clm_apply continuous_const
    · exact ((hasCompactSupport_mollifier n).fderiv_apply ℝ v).comp_homeomorph
        (Homeomorph.subLeft x)
  have hintg : Integrable (fun y => (mollifier n (x - y) : ℝ) • S.indicator (g r) y) volume :=
    (locInt_bigBall_indicator one_le_four_thirds (L.mg r hr)
      ).integrable_smul_left_of_hasCompactSupport hψs.continuous hψc
  have h2 : ∀ j, fderiv ℝ (moll n (S.indicator (f r j))) x (e j) =
      ∫ y, fderiv ℝ (mollifier n : Plane → ℝ) (x - y) (e j) • S.indicator (f r j) y :=
    fun j => fderiv_moll_eq_integral n (locInt_bigBall_indicator one_le_two (L.mf r hr j)) (e j) x
  simp only [h2, moll_apply]
  rw [← integral_finsetSum _ fun j _ => hint one_le_two (L.mf r hr j) (e j),
    ← integral_add (integrable_finsetSum _ fun j _ => hint one_le_two (L.mf r hr j) (e j)) hintg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ S
  · simp only [indicator_of_mem hy, hψd, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib,
      neg_neg, Complex.real_smul, mul_comm (g r y)]
    rfl
  · simp only [indicator_of_notMem hy, hψd, (hψ0 y hy).2, (hψ0 y hy).1, smul_zero,
      _root_.zero_apply, neg_zero, Complex.ofReal_zero, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero]

/-- A convolution of `1_{bigBall R} h` with a bounded kernel is bounded through the `L¹` norm of
`h` on the ball. -/
private lemma norm_integral_smul_indicator_le {R : ℝ} {p : ℝ≥0∞} {h : Plane → ℂ} (hp : 1 ≤ p)
    (hh : MemLp h p (volume.restrict (bigBall R))) {k : Plane → ℝ} {C : ℝ}
    (hk : ∀ z, ‖k z‖ ≤ C) {M : ℝ} (hM : ∫ y, ‖h y‖ ∂(volume.restrict (bigBall R)) ≤ M)
    (x : Plane) : ‖∫ y, k (x - y) • (bigBall R).indicator h y‖ ≤ C * M := by
  have : IsFiniteMeasure (volume.restrict (bigBall R)) := ⟨by
    simpa using (measure_closedBall_lt_top (μ := volume) (x := (0 : Plane)) (r := R + 2))⟩
  have hS : MeasurableSet (bigBall R) := measurableSet_closedBall
  have hC : 0 ≤ C := (norm_nonneg _).trans (hk 0)
  have hi : Integrable h (volume.restrict (bigBall R)) := hh.integrable hp
  have h1 : ‖∫ y, k (x - y) • (bigBall R).indicator h y‖ ≤
      ∫ y, (bigBall R).indicator (fun y => C * ‖h y‖) y := by
    refine norm_integral_le_of_norm_le ((integrable_indicator_iff hS).2 (hi.norm.const_mul C))
      (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ bigBall R
    · rw [indicator_of_mem hy, indicator_of_mem hy, norm_smul]
      exact mul_le_mul_of_nonneg_right (hk _) (norm_nonneg _)
    · simp [indicator_of_notMem hy]
  rw [integral_indicator hS, integral_const_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hM hC)

/-- Near `t`, the `L¹` norms of `u`, `f`, `g` on the ball are bounded. -/
private lemma exists_L1_bounds {a b t R : ℝ} (ht : t ∈ Ioo a b) {u : ℝ → Plane → ℂ}
    {du f : ℝ → Fin 2 → Plane → ℂ} {g : ℝ → Plane → ℂ} (L : LocData a b t R u du f g) :
    ∃ δ₀ > 0, ∃ (Mu : ℝ) (Mf : Fin 2 → ℝ) (Mg : ℝ), ∀ r ∈ ball t δ₀, r ∈ Ioo a b ∧
      ∫ x, ‖u r x‖ ∂(volume.restrict (bigBall R)) ≤ Mu ∧
      (∀ j, ∫ x, ‖f r j x‖ ∂(volume.restrict (bigBall R)) ≤ Mf j) ∧
      ∫ x, ‖g r x‖ ∂(volume.restrict (bigBall R)) ≤ Mg := by
  have : IsFiniteMeasure (volume.restrict (bigBall R)) := ⟨by
    simpa using (measure_closedBall_lt_top (μ := volume) (x := (0 : Plane)) (r := R + 2))⟩
  set μ : Measure Plane := volume.restrict (bigBall R) with hμ
  have hev : ∀ᶠ r in 𝓝 t, r ∈ Ioo a b := Ioo_mem_nhds ht.1 ht.2
  obtain ⟨Mu, hMu⟩ := eventually_integral_norm_le (μ := μ) (t := t) one_le_two (hev.mono L.mu2)
    (L.mu2 t ht) L.cu2
  have hMf : ∀ j, ∃ M, ∀ᶠ r in 𝓝 t, ∫ x, ‖f r j x‖ ∂μ ≤ M := fun j =>
    eventually_integral_norm_le (μ := μ) (t := t) one_le_two (hev.mono fun r hr => L.mf r hr j)
      (L.mf t ht j) (L.cf j)
  choose Mf hMf using hMf
  obtain ⟨Mg, hMg⟩ := eventually_integral_norm_le (μ := μ) (t := t) one_le_four_thirds
    (hev.mono L.mg) (L.mg t ht) L.cg
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hev.and (hMu.and ((eventually_all.2 hMf).and hMg)))
  exact ⟨δ₀, hδ₀, Mu, Mf, Mg, hball⟩

/-- Differentiation under the integral sign of the mollified energy, on a time interval where the
`L¹` norms are bounded. -/
private lemma hasDerivAt_energy_moll {a b t R δ₀ Mu Mg : ℝ} {Mf : Fin 2 → ℝ}
    {u : ℝ → Plane → ℂ} {du f : ℝ → Fin 2 → Plane → ℂ} {g : ℝ → Plane → ℂ}
    (L : LocData a b t R u du f g)
    (hu : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ r ∈ Ioo a b,
      HasDerivAt (fun r => ∫ x, u r x * (ψ x : ℂ))
        (∫ x, (-(∑ j, ((fderiv ℝ ψ x (e j) : ℝ) : ℂ) * f r j x) + g r x * (ψ x : ℂ))) r)
    {η : Plane → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hR : tsupport η ⊆ ball (0 : Plane) R)
    (hball : ∀ r ∈ ball t δ₀, r ∈ Ioo a b ∧
      ∫ x, ‖u r x‖ ∂(volume.restrict (bigBall R)) ≤ Mu ∧
      (∀ j, ∫ x, ‖f r j x‖ ∂(volume.restrict (bigBall R)) ≤ Mf j) ∧
      ∫ x, ‖g r x‖ ∂(volume.restrict (bigBall R)) ≤ Mg)
    (n : ℕ) {r : ℝ} (hr : r ∈ ball t δ₀) :
    HasDerivAt (fun r => ∫ x, η x * ‖moll n ((bigBall R).indicator (u r)) x‖ ^ 2)
      (2 * (∫ x, ((η x : ℂ) * conj (moll n ((bigBall R).indicator (u r)) x)) *
        (∑ j, fderiv ℝ (moll n ((bigBall R).indicator (f r j))) x (e j) +
          moll n ((bigBall R).indicator (g r)) x)).re) r := by
  set S : Set Plane := bigBall R with hSd
  have hrI := (hball r hr).1
  set U : ℝ → Plane → ℂ := fun r => moll n (S.indicator (u r)) with hU
  set V : ℝ → Plane → ℂ := fun r x =>
    ∑ j, fderiv ℝ (moll n (S.indicator (f r j))) x (e j) + moll n (S.indicator (g r)) x with hV
  have hUs : ∀ r ∈ Ioo a b, ContDiff ℝ ∞ (U r) := fun r hr =>
    contDiff_moll n (locInt_bigBall_indicator one_le_two (L.mu2 r hr))
  have hFs : ∀ r ∈ Ioo a b, ∀ j, ContDiff ℝ ∞ (moll n (S.indicator (f r j))) := fun r hr j =>
    contDiff_moll n (locInt_bigBall_indicator one_le_two (L.mf r hr j))
  have hGs : ∀ r ∈ Ioo a b, ContDiff ℝ ∞ (moll n (S.indicator (g r))) := fun r hr =>
    contDiff_moll n (locInt_bigBall_indicator one_le_four_thirds (L.mg r hr))
  -- bounds for `U` and `∂_r U`, from those of the mollifier
  obtain ⟨C0, hC0⟩ := (contDiff_mollifier (E := Plane) n).continuous
    |>.bounded_above_of_compact_support (hasCompactSupport_mollifier n)
  have hC1 : ∀ j : Fin 2, ∃ C, ∀ z : Plane, ‖fderiv ℝ (mollifier n : Plane → ℝ) z (e j)‖ ≤ C :=
    fun j => (((contDiff_mollifier (E := Plane) n).continuous_fderiv (by simp)).clm_apply
      continuous_const).bounded_above_of_compact_support
      ((hasCompactSupport_mollifier n).fderiv_apply ℝ (e j))
  choose C1 hC1 using hC1
  have hUb : ∀ r ∈ ball t δ₀, ∀ x, ‖U r x‖ ≤ C0 * Mu := fun r hr x => by
    simp only [hU, moll_apply]
    exact norm_integral_smul_indicator_le one_le_two (L.mu2 r (hball r hr).1) hC0 (hball r hr).2.1 x
  have hVb : ∀ r ∈ ball t δ₀, ∀ x, ‖V r x‖ ≤ ∑ j, C1 j * Mf j + C0 * Mg := fun r hr x => by
    have hrI := (hball r hr).1
    refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ => ?_)) ?_)
    · rw [fderiv_moll_eq_integral n (locInt_bigBall_indicator one_le_two (L.mf r hrI j))]
      exact norm_integral_smul_indicator_le
        (k := fun z => fderiv ℝ (mollifier n : Plane → ℝ) z (e j)) one_le_two
        (L.mf r hrI j) (hC1 j) ((hball r hr).2.2.1 j) x
    · simp only [moll_apply]
      exact norm_integral_smul_indicator_le one_le_four_thirds (L.mg r hrI) hC0 (hball r hr).2.2.2 x
  have hVc : ∀ r ∈ Ioo a b, Continuous (V r) := fun r hr =>
    (continuous_finsetSum _ fun j _ => ((hFs r hr j).continuous_fderiv (by simp)).clm_apply
      continuous_const).add (hGs r hr).continuous
  set B : ℝ := 2 * ((C0 * Mu) * (∑ j, C1 j * Mf j + C0 * Mg)) with hB
  have hUc := (hUs r hrI).continuous
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun r x => η x * ‖U r x‖ ^ 2)
    (F' := fun r x => η x * (2 * (conj (U r x) * V r x).re)) (x₀ := r) (s := ball t δ₀)
    (bound := fun x => ‖η x‖ * B) (isOpen_ball.mem_nhds hr)
    (by
      filter_upwards [isOpen_ball.mem_nhds hr] with s hs
      exact (hη.continuous.mul ((hUs s (hball s hs).1).continuous.norm.pow 2))
        |>.aestronglyMeasurable)
    ((hη.continuous.mul (hUc.norm.pow 2)).integrable_of_hasCompactSupport hηc.mul_right)
    (hη.continuous.mul (continuous_const.mul (Complex.continuous_re.comp
      ((Complex.continuous_conj.comp hUc).mul (hVc r hrI))))).aestronglyMeasurable
    (Eventually.of_forall fun x s hs => by
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [norm_mul, Real.norm_two]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hUb s hs x) (hVb s hs x) (norm_nonneg _)
        ((norm_nonneg _).trans (hUb s hs x)))
    ((hη.continuous.integrable_of_hasCompactSupport hηc).norm.mul_const B)
    (Eventually.of_forall fun x s hs => by
      by_cases hx : x ∈ ball (0 : Plane) R
      · have h1 := (hasDerivAt_moll_apply L hu n hx (hball s hs).1).norm_sq.const_mul (η x)
        refine h1.congr_deriv ?_
        rw [Complex.inner, mul_comm (conj _)]
      · simp only [(cut_eq_zero hR hx).1, zero_mul]
        exact hasDerivAt_const _ _)
  refine key.2.congr_deriv ?_
  have hWs : Continuous fun x => (η x : ℂ) * conj (U r x) :=
    (Complex.continuous_ofReal.comp hη.continuous).mul (Complex.continuous_conj.comp hUc)
  have hWc : HasCompactSupport fun x => (η x : ℂ) * conj (U r x) :=
    HasCompactSupport.mul_right (f := fun x => (η x : ℂ))
      (SobolevScalar.hasCompactSupport_ofReal hηc)
  have hre : ∀ x, η x * (2 * (conj (U r x) * V r x).re) =
      2 * (((η x : ℂ) * conj (U r x)) * V r x).re := fun x => by
    simp only [mul_assoc, Complex.re_ofReal_mul]
    ring
  simp only [hre]
  rw [integral_const_mul]
  congr 1
  exact integral_re ((hWs.mul (hVc r hrI)).integrable_of_hasCompactSupport hWc.mul_right)

/-- Integration by parts: testing the mollified equation with `η ū_n` gives the right side of
the identity for the mollified data. -/
private lemma integral_mul_velocity_eq_rhsForm {a b t R : ℝ} {u : ℝ → Plane → ℂ}
    {du f : ℝ → Fin 2 → Plane → ℂ} {g : ℝ → Plane → ℂ} (L : LocData a b t R u du f g)
    (hdu : ∀ r ∈ Ioo a b, ∀ j, HasWeakDeriv univ (e j) (u r) (du r j))
    {η : Plane → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hR : tsupport η ⊆ ball (0 : Plane) R) (n : ℕ) {r : ℝ} (hrI : r ∈ Ioo a b) :
    (∫ x, ((η x : ℂ) * conj (moll n ((bigBall R).indicator (u r)) x)) *
        (∑ j, fderiv ℝ (moll n ((bigBall R).indicator (f r j))) x (e j) +
          moll n ((bigBall R).indicator (g r)) x)) =
      rhsForm η (moll n ((bigBall R).indicator (u r)))
        (fun j => moll n ((bigBall R).indicator (du r j)))
        (fun j => moll n ((bigBall R).indicator (f r j)))
        (moll n ((bigBall R).indicator (g r))) := by
  set S : Set Plane := bigBall R with hSd
  set U : Plane → ℂ := moll n (S.indicator (u r)) with hU
  set DU : Fin 2 → Plane → ℂ := fun j => moll n (S.indicator (du r j)) with hDU
  set F : Fin 2 → Plane → ℂ := fun j => moll n (S.indicator (f r j)) with hF
  set G : Plane → ℂ := moll n (S.indicator (g r)) with hG
  set w : Plane → ℂ := fun x => (η x : ℂ) with hw
  set dw : Fin 2 → Plane → ℂ := fun j x => ((fderiv ℝ η x (e j) : ℝ) : ℂ) with hdwd
  obtain ⟨⟨hwc, -⟩, hdw⟩ := weight_bounds hη hηc
  have hUs : ContDiff ℝ ∞ U := contDiff_moll n (locInt_bigBall_indicator one_le_two (L.mu2 r hrI))
  have hFs : ∀ j, ContDiff ℝ ∞ (F j) := fun j =>
    contDiff_moll n (locInt_bigBall_indicator one_le_two (L.mf r hrI j))
  have hGc : Continuous G :=
    (contDiff_moll n (locInt_bigBall_indicator one_le_four_thirds (L.mg r hrI))).continuous
  have hDUc : ∀ j, Continuous (DU j) := fun j =>
    (contDiff_moll n (locInt_bigBall_indicator one_le_two (L.mdu r hrI j))).continuous
  have hUc := hUs.continuous
  have hWs : ContDiff ℝ ∞ fun x => w x * conj (U x) :=
    (Complex.ofRealCLM.contDiff.comp hη).mul (Complex.conjCLE.contDiff.comp hUs)
  have hWc : HasCompactSupport fun x => w x * conj (U x) :=
    HasCompactSupport.mul_right (f := w) (SobolevScalar.hasCompactSupport_ofReal hηc)
  -- the derivative of `η ū_n`
  have hdU : ∀ x ∈ ball (0 : Plane) R, ∀ j, fderiv ℝ U x (e j) = DU j x := by
    intro x hx j
    refine (hdu r hrI j).fderiv_moll_indicator (isCompact_closedBall _ _) (subset_univ _) ?_
    refine closedBall_subset_closedBall' ?_
    have h1 : (mollifierBump Plane n).rOut ≤ 1 := by
      change 1 / ((n : ℝ) + 2) ≤ 1
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h2 : dist x 0 < R := hx
    linarith
  have hdW : ∀ x j, fderiv ℝ (fun x => w x * conj (U x)) x (e j) =
      dw j x * conj (U x) + w x * conj (DU j x) := by
    intro x j
    have h1 : HasFDerivAt w (Complex.ofRealCLM.comp (fderiv ℝ η x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x ((hη.differentiable (by simp)) x).hasFDerivAt
    have h2 : HasFDerivAt (fun x => conj (U x))
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ U x)) x :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x
        ((hUs.differentiable (by simp)) x).hasFDerivAt
    have h3 : fderiv ℝ (fun x => w x * conj (U x)) x (e j) =
        w x * conj (fderiv ℝ U x (e j)) + conj (U x) * dw j x := by
      rw [(h1.fun_mul h2).fderiv]
      rfl
    rw [h3]
    by_cases hx : x ∈ ball (0 : Plane) R
    · rw [hdU x hx j]
      ring
    · have h0 : w x = 0 := by simp [hw, (cut_eq_zero hR hx).1]
      simp only [h0, zero_mul, zero_add, add_zero, mul_comm]
  -- integrability
  have hic : ∀ {k : Plane → ℂ}, Continuous k →
      Integrable (fun x => (w x * conj (U x)) * k x) volume := fun hk =>
    (hWs.continuous.mul hk).integrable_of_hasCompactSupport hWc.mul_right
  have hidw : ∀ j, ∀ {k : Plane → ℂ}, Continuous k →
      Integrable (fun x => dw j x * conj (U x) * k x) volume := fun j k hk =>
    (((hdw j).1.mul (Complex.continuous_conj.comp hUc)).mul hk).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (HasCompactSupport.mul_right
        (SobolevScalar.hasCompactSupport_ofReal (hηc.fderiv_apply ℝ (e j)))))
  have hiDU : ∀ j, ∀ {k : Plane → ℂ}, Continuous k →
      Integrable (fun x => w x * conj (DU j x) * k x) volume := fun j k hk =>
    ((hwc.mul (Complex.continuous_conj.comp (hDUc j))).mul hk).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (HasCompactSupport.mul_right
        (SobolevScalar.hasCompactSupport_ofReal hηc)))
  have hdFc : ∀ j, Continuous fun x => fderiv ℝ (F j) x (e j) := fun j =>
    ((hFs j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hibp : ∀ j, (∫ x, (w x * conj (U x)) * fderiv ℝ (F j) x (e j)) =
      -((∫ x, dw j x * conj (U x) * F j x) + ∫ x, w x * conj (DU j x) * F j x) := by
    intro j
    have hFc := (hFs j).continuous
    have hsum : (fun x => fderiv ℝ (fun x => w x * conj (U x)) x (e j) * F j x) =
        fun x => dw j x * conj (U x) * F j x + w x * conj (DU j x) * F j x := by
      funext x
      rw [hdW, add_mul]
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (by rw [hsum]; exact (hidw j hFc).add (hiDU j hFc))
      (hic (hdFc j)) (hic hFc)
      (fun x _ => hWs.differentiable (by simp) x)
      (fun x _ => (hFs j).differentiable (by simp) x), hsum,
      integral_add (hidw j hFc) (hiDU j hFc)]
  have h1 : (fun x => (w x * conj (U x)) * (∑ j, fderiv ℝ (F j) x (e j) + G x)) = fun x =>
      (∑ j, (w x * conj (U x)) * fderiv ℝ (F j) x (e j)) + (w x * conj (U x)) * G x := by
    funext x
    simp only [mul_add, Finset.mul_sum]
  change (∫ x, (w x * conj (U x)) * (∑ j, fderiv ℝ (F j) x (e j) + G x)) = _
  rw [h1, integral_add (integrable_finsetSum _ fun j _ => hic (hdFc j)) (hic hGc),
    integral_finsetSum _ fun j _ => hic (hdFc j)]
  rw [Finset.sum_congr rfl fun j _ => hibp j, Finset.sum_neg_distrib]
  rfl

/-! ### Passage to the limit -/

/-- If `Φ_n → Φ` near `t`, `Φ_n' = D_n` near `t` and `D_n(s) → L` jointly as `n → ∞` and `s → t`,
then `Φ'(t) = L`. -/
private lemma hasDerivAt_of_tendsto_deriv {Φ : ℝ → ℝ} {Φn D : ℕ → ℝ → ℝ} {t δ₀ L : ℝ}
    (hδ₀ : 0 < δ₀) (hlim : ∀ r ∈ ball t δ₀, Tendsto (fun n => Φn n r) atTop (𝓝 (Φ r)))
    (hderiv : ∀ n, ∀ r ∈ ball t δ₀, HasDerivAt (Φn n) (D n r) r)
    (hD : Tendsto (fun z : ℕ × ℝ => D z.1 z.2) (atTop ×ˢ 𝓝 t) (𝓝 L)) : HasDerivAt Φ L t := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨pn, hpn, pr, hpr, h⟩ := eventually_prod_iff.1 (Metric.tendsto_nhds.1 hD c hc)
  obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff_ball.1
    (hpr.and (isOpen_ball.eventually_mem (mem_ball_self hδ₀)))
  filter_upwards [ball_mem_nhds t hδ] with r hr
  have hn' : Tendsto (fun n => ‖Φn n r - Φn n t - (r - t) • L‖) atTop
      (𝓝 ‖Φ r - Φ t - (r - t) • L‖) :=
    (((hlim r (hsub r hr).2).sub (hlim t (mem_ball_self hδ₀))).sub_const _).norm
  refine le_of_tendsto hn' ?_
  -- the mean value inequality for `Φ_n(s) - s L`
  filter_upwards [hpn] with n hn
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := ball t δ) (C := c)
    (f := fun s => Φn n s - s * L) (f' := fun s => D n s - L) (x := t) (y := r)
    (fun s hs => by
      have h2 := (hderiv n s (hsub s hs).2).sub ((hasDerivAt_id s).mul_const L)
      rw [one_mul] at h2
      exact h2.hasDerivWithinAt)
    (fun s hs => by
      have := h hn (hsub s hs).1
      rw [Real.dist_eq] at this
      exact this.le)
    (convex_ball _ _) (mem_ball_self hδ) hr
  refine le_of_eq_of_le ?_ h1
  congr 1
  simp only [smul_eq_mul]
  ring

/-- **Energy identity** for weak solutions of `∂_tu = ∂_jf_j + g`, localised by a cut-off `η`:
`d/dt ∫ η |u|² = 2 Re ∫ -∂_j(η ū) f_j + η ū g`, where `u(t)` is in `H¹_loc ∩ L⁴_loc`, `f(t)` in
`L²_loc` and `g(t)` in `L^{4/3}_loc`, all continuous in time at `t`. -/
theorem hasDerivAt_weak_sq {a b t : ℝ} (ht : t ∈ Ioo a b) {u : ℝ → Plane → ℂ}
    {du f : ℝ → Fin 2 → Plane → ℂ} {g : ℝ → Plane → ℂ} {η : Plane → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hdu : ∀ r ∈ Ioo a b, ∀ j, HasWeakDeriv univ (e j) (u r) (du r j))
    (hloc : ∀ r ∈ Ioo a b, ∀ R : ℝ, MemLp (u r) 4 (volume.restrict (Metric.ball 0 R)) ∧
      (∀ j, MemLp (du r j) 2 (volume.restrict (Metric.ball 0 R)) ∧
        MemLp (f r j) 2 (volume.restrict (Metric.ball 0 R))) ∧
      MemLp (g r) (4 / 3) (volume.restrict (Metric.ball 0 R)))
    (hcont : ∀ R : ℝ, Tendsto (fun r => eLpNorm (fun x => u r x - u t x) 4
          (volume.restrict (Metric.ball 0 R)) +
        ∑ j, (eLpNorm (fun x => du r j x - du t j x) 2 (volume.restrict (Metric.ball 0 R)) +
          eLpNorm (fun x => f r j x - f t j x) 2 (volume.restrict (Metric.ball 0 R))) +
        eLpNorm (fun x => g r x - g t x) (4 / 3) (volume.restrict (Metric.ball 0 R))) (𝓝 t) (𝓝 0))
    (hu : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ r ∈ Ioo a b,
      HasDerivAt (fun r => ∫ x, u r x * (ψ x : ℂ))
        (∫ x, (-(∑ j, ((fderiv ℝ ψ x (e j) : ℝ) : ℂ) * f r j x) + g r x * (ψ x : ℂ))) r) :
    HasDerivAt (fun r => ∫ x, η x * ‖u r x‖ ^ 2)
      (2 * (∫ x, (-(∑ j, (((fderiv ℝ η x (e j) : ℝ) : ℂ) * conj (u t x) +
        (η x : ℂ) * conj (du t j x)) * f t j x) + (η x : ℂ) * conj (u t x) * g t x)).re) t := by
  -- Step 1: a ball which contains the support of `η`, and the data on a larger one
  obtain ⟨R, hR⟩ := hηc.isCompact.isBounded.subset_ball (0 : Plane)
  have L : LocData a b t R u du f g := locData_of ht hloc hcont
  -- Step 2: `L¹` bounds near `t`
  obtain ⟨δ₀, hδ₀, Mu, Mf, Mg, hball⟩ := exists_L1_bounds ht L
  -- Step 3: the right side of the identity for the data, as the limit of the mollified ones
  rw [← rhsForm_indicator_eq ht L hη hηc hR]
  have hQ := (Complex.continuous_re.tendsto _).comp (tendsto_rhsForm_moll ht L hη hηc)
  -- Step 4: the derivatives of the mollified energies converge, hence so does the derivative
  refine hasDerivAt_of_tendsto_deriv
    (Φn := fun n r => ∫ x, η x * ‖moll n ((bigBall R).indicator (u r)) x‖ ^ 2)
    (D := fun n r => 2 * (rhsForm η (moll n ((bigBall R).indicator (u r)))
      (fun j => moll n ((bigBall R).indicator (du r j)))
      (fun j => moll n ((bigBall R).indicator (f r j)))
      (moll n ((bigBall R).indicator (g r)))).re) hδ₀
    (fun r hr => tendsto_energy_moll (L.mu2 r (hball r hr).1) hη hηc hR) (fun n r hr => ?_)
    (hQ.const_mul 2)
  refine (hasDerivAt_energy_moll L hu hη hηc hR hball n hr).congr_deriv ?_
  rw [integral_mul_velocity_eq_rhsForm L hdu hη hηc hR n (hball r hr).1]

end Magnetic
