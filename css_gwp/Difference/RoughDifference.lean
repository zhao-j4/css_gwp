module

public import css_gwp.Difference.Defs
import css_gwp.Difference.RoughDifference.Local
import css_gwp.Difference.WeakEnergy
import css_gwp.Magnetic.Analysis.WeakDeriv.Product
import css_gwp.Magnetic.Analysis.SobolevScalar.Mollify

/-!
# The localised energy inequality for the difference of two finite-energy solutions

For two solutions of (CSS-DT) in the energy class with the same Gauss tension field, the quantity
`∫ η² (|φ - φ'|² + |A - A'|²)` is differentiable in time, and its derivative plus the local
dissipation `‖η ∇(A - A')‖²` is bounded by a lower order expression (`cutSq_deriv`). This is used in
the proof of the unconditional uniqueness of Section 10.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-! ### Integrability against compactly supported weights -/

private theorem rd_integrable_mul {h ψ : Plane → ℂ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ)
    (hh : ∀ R : ℝ, IntegrableOn h (Metric.ball 0 R) volume) :
    Integrable (fun x => h x * ψ x) := by
  obtain ⟨R, hR⟩ := hψc.isCompact.isBounded.subset_ball (0 : Plane)
  obtain ⟨M, hM⟩ := hψ.bounded_above_of_compact_support hψc
  have h1 : IntegrableOn (fun x => h x * ψ x) (Metric.ball 0 R) volume :=
    Integrable.mul_bdd (c := M) (hh R) hψ.aestronglyMeasurable (Eventually.of_forall hM)
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 h1
  exact hR (subset_tsupport _ (right_ne_zero_of_mul hx))

private theorem rd_integrableOn {p : ℝ≥0∞} (hp : 1 ≤ p) {h : Plane → ℂ} {R : ℝ}
    (hh : MemLp h p (volume.restrict (Metric.ball (0 : Plane) R))) :
    IntegrableOn h (Metric.ball 0 R) volume := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Plane) R)) :=
    ⟨by simpa using (measure_ball_lt_top (μ := (volume : Measure Plane)) (x := 0) (r := R))⟩
  exact hh.integrable hp

private theorem rd_memLp_two {p : ℝ≥0∞} (hp : 2 ≤ p) {h : Plane → ℂ} {R : ℝ}
    (hh : MemLp h p (volume.restrict (Metric.ball (0 : Plane) R))) :
    MemLp h 2 (volume.restrict (Metric.ball (0 : Plane) R)) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Plane) R)) :=
    ⟨by simpa using (measure_ball_lt_top (μ := (volume : Measure Plane)) (x := 0) (r := R))⟩
  exact hh.mono_exponent hp

private theorem rd_holder : ENNReal.HolderConjugate 4 (4 / 3) := ⟨by
  rw [ENNReal.inv_div (by simp) (by simp), inv_one,
    ← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2
      ⟨by simp, ENNReal.div_ne_top (by simp) (by simp)⟩) (by simp),
    ENNReal.toReal_add (by simp) (ENNReal.div_ne_top (by simp) (by simp))]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one]
  norm_num⟩

private theorem rd_four_thirds : (1 : ℝ≥0∞) ≤ 4 / 3 := by
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  norm_num

/-- The integrand of the weak energy identity is integrable. -/
private theorem rd_integrable_rdQ {η : Plane → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) {u g : Plane → ℂ} {du f : Fin 2 → Plane → ℂ}
    (hu : ∀ R : ℝ, MemLp u 4 (volume.restrict (Metric.ball 0 R)))
    (hdu : ∀ R : ℝ, ∀ j, MemLp (du j) 2 (volume.restrict (Metric.ball 0 R)))
    (hf : ∀ R : ℝ, ∀ j, MemLp (f j) 2 (volume.restrict (Metric.ball 0 R)))
    (hg : ∀ R : ℝ, MemLp g (4 / 3) (volume.restrict (Metric.ball 0 R))) :
    Integrable (fun x => rdQ (η x) (fun j => fderiv ℝ η x (e j)) (u x) (fun j => du j x)
      (fun j => f j x) (g x)) := by
  have := rd_holder
  have h1 : ∀ j, Integrable (fun x => conj (u x) * f j x *
      ((fderiv ℝ η x (e j) : ℝ) : ℂ)) := fun j =>
    rd_integrable_mul (Complex.continuous_ofReal.comp
        ((hη.continuous_fderiv (by simp)).clm_apply continuous_const))
      (SobolevScalar.hasCompactSupport_ofReal (hηc.fderiv_apply ℝ (e j)))
      fun R => (rd_memLp_two (by norm_num) (hu R).star).integrable_mul (hf R j)
  have hηC : Continuous fun x => (η x : ℂ) := Complex.continuous_ofReal.comp hη.continuous
  have hηCc : HasCompactSupport fun x => (η x : ℂ) := SobolevScalar.hasCompactSupport_ofReal hηc
  have h2 : ∀ j, Integrable (fun x => conj (du j x) * f j x * (η x : ℂ)) := fun j =>
    rd_integrable_mul hηC hηCc fun R => (hdu R j).star.integrable_mul (hf R j)
  have h3 : Integrable (fun x => conj (u x) * g x * (η x : ℂ)) :=
    rd_integrable_mul hηC hηCc fun R =>
      MemLp.integrable_mul (p := 4) (q := 4 / 3) (hu R).star (hg R)
  refine (((integrable_finsetSum Finset.univ fun j _ => (h1 j).add (h2 j)).neg).add h3).congr
    (Eventually.of_forall fun x => ?_)
  simp only [rdQ, Pi.add_apply, Pi.neg_apply]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  · ring

/-! ### The weak equations -/

/-- The weak form of the equation of one solution, tested against `ψ`. -/
private theorem rd_hasDerivAt_pair {lam T : ℝ} {X : ℝ → FEConfig}
    (h : IsSolutionDT lam (Icc 0 T) X) (o : Option (Fin 2)) (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) {r : ℝ} (hr : r ∈ Ioo 0 T) :
    HasDerivAt (fun r => ∫ x, rdu (X r) o x * (ψ x : ℂ))
      (∫ x, (-(∑ j, ((fderiv ℝ ψ x (e j) : ℝ) : ℂ) * rdf (X r) o j x) +
        rdg lam (X r) o x * (ψ x : ℂ))) r := by
  have hr' : r ∈ interior (Icc 0 T) := by rwa [interior_Icc]
  cases o with
  | none =>
    refine (h.schrodinger ψ hψ hψc r hr').congr_deriv ?_
    rw [FEConfig.schrPair, ← integral_const_mul]
    congr 1
    funext x
    have hI := Complex.I_mul_I
    simp only [rdf, rdg, rdG, Fin.sum_univ_two]
    push_cast
    linear_combination (-((X r).a 0 x : ℂ) * (X r).Dφ 0 x * (ψ x : ℂ) -
      ((X r).a 1 x : ℂ) * (X r).Dφ 1 x * (ψ x : ℂ)) * hI
  | some k =>
    have h1 := (h.heat k ψ hψ hψc r hr').ofReal_comp
    have e1 : (fun s => ((∫ x, (X s).a k x * ψ x : ℝ) : ℂ)) =
        fun s => ∫ x, rdu (X s) (some k) x * (ψ x : ℂ) := by
      funext s
      rw [← integral_complex_ofReal]
      simp only [rdu, Complex.ofReal_mul]
    rw [e1] at h1
    refine h1.congr_deriv ?_
    rw [FEConfig.heatPair, ← integral_complex_ofReal]
    congr 1
    funext x
    simp only [rdf, rdg, Fin.sum_univ_two]
    push_cast
    ring

/-- The derivative of `∫ η² |u_o - u'_o|²`. -/
private theorem rd_hasDerivAt_sq {lam T t : ℝ} {X X' : ℝ → FEConfig}
    (h : IsSolutionDT lam (Icc 0 T) X) (h' : IsSolutionDT lam (Icc 0 T) X') {η : Plane → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (ht : t ∈ Ioo 0 T)
    (o : Option (Fin 2)) :
    HasDerivAt (fun r => ∫ x, η x * ‖rdu (X r) o x - rdu (X' r) o x‖ ^ 2)
      (2 * (∫ x, rdQ (η x) (fun j => fderiv ℝ η x (e j)) (rdu (X t) o x - rdu (X' t) o x)
        (fun j => rddu (X t) o j x - rddu (X' t) o j x)
        (fun j => rdf (X t) o j x - rdf (X' t) o j x)
        (rdg lam (X t) o x - rdg lam (X' t) o x)).re) t := by
  have hnhds : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hX : Tendsto X (𝓝 t) (𝓝 (X t)) := h.continuousOn.continuousAt hnhds
  have hX' : Tendsto X' (𝓝 t) (𝓝 (X' t)) := h'.continuousOn.continuousAt hnhds
  refine hasDerivAt_weak_sq (a := 0) (b := T) ht (u := fun r x => rdu (X r) o x - rdu (X' r) o x)
    (du := fun r j x => rddu (X r) o j x - rddu (X' r) o j x)
    (f := fun r j x => rdf (X r) o j x - rdf (X' r) o j x)
    (g := fun r x => rdg lam (X r) o x - rdg lam (X' r) o x) hη hηc ?_ ?_ ?_ ?_
  · exact fun r _ j => (hasWeakDeriv_rdu (X r) o j).sub (hasWeakDeriv_rdu (X' r) o j)
  · exact fun r _ R => ⟨(memLp_rdu (X r) R o).sub (memLp_rdu (X' r) R o),
      fun j => ⟨(memLp_rddu (X r) R o j).sub (memLp_rddu (X' r) R o j),
        (memLp_rdf (X r) R o j).sub (memLp_rdf (X' r) R o j)⟩,
      (memLp_rdg (X r) R lam o).sub (memLp_rdg (X' r) R lam o)⟩
  · intro R
    have key : ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ F F' : ℝ → Plane → ℂ,
        Tendsto (fun r => eLpNorm (fun x => F r x - F t x) p
          (volume.restrict (Metric.ball 0 R))) (𝓝 t) (𝓝 0) →
        Tendsto (fun r => eLpNorm (fun x => F' r x - F' t x) p
          (volume.restrict (Metric.ball 0 R))) (𝓝 t) (𝓝 0) →
        Tendsto (fun r => eLpNorm (fun x => (F r x - F' r x) - (F t x - F' t x)) p
          (volume.restrict (Metric.ball 0 R))) (𝓝 t) (𝓝 0) := by
      intro p hp F F' hF hF'
      have hs := hF.add hF'
      rw [add_zero] at hs
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le)
        fun r => ?_
      have e1 : (fun x => (F r x - F' r x) - (F t x - F' t x)) =
          (fun x => F r x - F t x) - fun x => F' r x - F' t x := by
        funext x; simp only [Pi.sub_apply]; ring
      rw [e1]
      exact eLpNorm_sub_le hp
    have h1 := key 4 (by norm_num) (fun r => rdu (X r) o) (fun r => rdu (X' r) o)
      (tendsto_rdu hX R o) (tendsto_rdu hX' R o)
    have h2 := fun j => (key 2 one_le_two (fun r => rddu (X r) o j) (fun r => rddu (X' r) o j)
      (tendsto_rddu hX R o j) (tendsto_rddu hX' R o j)).add
      (key 2 one_le_two (fun r => rdf (X r) o j) (fun r => rdf (X' r) o j)
      (tendsto_rdf hX R o j) (tendsto_rdf hX' R o j))
    have h3 := key (4 / 3) rd_four_thirds (fun r => rdg lam (X r) o) (fun r => rdg lam (X' r) o)
      (tendsto_rdg hX R lam o) (tendsto_rdg hX' R lam o)
    have hs := (h1.add (tendsto_finsetSum Finset.univ fun j _ => h2 j)).add h3
    simpa only [add_zero, Finset.sum_const_zero] using hs
  · intro ψ hψ hψc r hr
    have hψC : Continuous fun x => (ψ x : ℂ) := Complex.continuous_ofReal.comp hψ.continuous
    have hψCc : HasCompactSupport fun x => (ψ x : ℂ) := SobolevScalar.hasCompactSupport_ofReal hψc
    have hint : ∀ Z : FEConfig, Integrable (fun x => rdu Z o x * (ψ x : ℂ)) := fun Z =>
      rd_integrable_mul hψC hψCc fun R => rd_integrableOn (by norm_num) (memLp_rdu Z R o)
    have hint' : ∀ Z : FEConfig, Integrable (fun x =>
        -(∑ j, ((fderiv ℝ ψ x (e j) : ℝ) : ℂ) * rdf Z o j x) + rdg lam Z o x * (ψ x : ℂ)) := by
      intro Z
      refine (integrable_finsetSum Finset.univ fun j _ => ?_).neg.add
        (rd_integrable_mul hψC hψCc fun R =>
          rd_integrableOn rd_four_thirds (memLp_rdg Z R lam o))
      refine (rd_integrable_mul (h := rdf Z o j)
        (ψ := fun x => ((fderiv ℝ ψ x (e j) : ℝ) : ℂ))
        (Complex.continuous_ofReal.comp
          ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const))
        (SobolevScalar.hasCompactSupport_ofReal (hψc.fderiv_apply ℝ (e j)))
        fun R => rd_integrableOn one_le_two (memLp_rdf Z R o j)).congr
        (Eventually.of_forall fun x => mul_comm _ _)
    have hd := (rd_hasDerivAt_pair h o ψ hψ hψc hr).sub (rd_hasDerivAt_pair h' o ψ hψ hψc hr)
    have e1 : (fun r => ∫ x, (rdu (X r) o x - rdu (X' r) o x) * (ψ x : ℂ)) =
        (fun r => ∫ x, rdu (X r) o x * (ψ x : ℂ)) -
          fun r => ∫ x, rdu (X' r) o x * (ψ x : ℂ) := by
      funext s
      rw [Pi.sub_apply, ← integral_sub (hint (X s)) (hint (X' s))]
      simp only [sub_mul]
    rw [e1]
    refine hd.congr_deriv ?_
    rw [← integral_sub (hint' (X r)) (hint' (X' r))]
    congr 1
    funext x
    simp only [Fin.sum_univ_two]
    ring

/-! ### The integration by parts -/

/-- `∫ η (B_1 ∂_0 z - B_0 ∂_1 z) = -∫ (∂_0η B_1 - ∂_1η B_0) z + η (∂_0 B_1 - ∂_1 B_0) z` with
`z = φ̄' (φ - φ')` and `B = A - A'`. -/
private theorem rd_parts (X X' : FEConfig) {η : Plane → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) :
    let z : Plane → ℂ := fun x => conj (X'.φ x) * (X.φ x - X'.φ x)
    let z' : Fin 2 → Plane → ℂ := fun j x =>
      conj (rddu X' none j x) * (X.φ x - X'.φ x) +
        conj (X'.φ x) * (rddu X none j x - rddu X' none j x)
    let B : Fin 2 → Plane → ℂ := fun k x => rdu X (some k) x - rdu X' (some k) x
    let dB : Fin 2 → Fin 2 → Plane → ℂ := fun k j x =>
      rddu X (some k) j x - rddu X' (some k) j x
    let M : Plane → ℂ := fun x => (η x : ℂ) * (B 1 x * z' 0 x - B 0 x * z' 1 x)
    let K : Plane → ℂ := fun x =>
      ((fderiv ℝ η x (e 0) : ℝ) * B 1 x - (fderiv ℝ η x (e 1) : ℝ) * B 0 x) * z x +
        (η x : ℂ) * (dB 1 0 x - dB 0 1 x) * z x
    Integrable M ∧ Integrable K ∧ (∫ x, M x) = -∫ x, K x := by
  intro z z' B dB M K
  have := rd_holder
  -- local bounds
  have hφ : ∀ (Z : FEConfig) (R : ℝ), MemLp Z.φ 4 (volume.restrict (Metric.ball 0 R)) :=
    fun Z R => memLp_rdu Z R none
  have hw : ∀ R : ℝ, MemLp (fun x => X.φ x - X'.φ x) 4 (volume.restrict (Metric.ball 0 R)) :=
    fun R => (hφ X R).sub (hφ X' R)
  have hdw : ∀ (R : ℝ) (j : Fin 2), MemLp (fun x => rddu X none j x - rddu X' none j x) 2
      (volume.restrict (Metric.ball 0 R)) :=
    fun R j => (memLp_rddu X R none j).sub (memLp_rddu X' R none j)
  have hB : ∀ (R : ℝ) (k : Fin 2), MemLp (B k) 4 (volume.restrict (Metric.ball 0 R)) :=
    fun R k => (memLp_rdu X R (some k)).sub (memLp_rdu X' R (some k))
  have hdB : ∀ (R : ℝ) (k j : Fin 2), MemLp (dB k j) 2 (volume.restrict (Metric.ball 0 R)) :=
    fun R k j => (memLp_rddu X R (some k) j).sub (memLp_rddu X' R (some k) j)
  have hz : ∀ R : ℝ, MemLp z 2 (volume.restrict (Metric.ball 0 R)) := fun R => by
    have : ENNReal.HolderTriple 4 4 2 := ⟨by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← add_mul,
        ENNReal.inv_two_add_inv_two, one_mul]⟩
    exact MemLp.mul (p := 4) (q := 4) (r := 2) (hφ X' R).star (hw R)
  have hz' : ∀ (R : ℝ) (j : Fin 2), MemLp (z' j) (4 / 3)
      (volume.restrict (Metric.ball 0 R)) := fun R j => by
    have h42 : ENNReal.HolderTriple 4 2 (4 / 3) := ⟨by
      rw [ENNReal.inv_div (by simp) (by simp),
        ← ENNReal.toReal_eq_toReal_iff' (by simp) (ENNReal.div_ne_top (by simp) (by simp)),
        ENNReal.toReal_add (by simp) (by simp)]
      simp only [ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_ofNat]
      norm_num⟩
    have h24 : ENNReal.HolderTriple 2 4 (4 / 3) := ⟨by
      rw [add_comm]
      exact h42.inv_add_inv_eq_inv⟩
    exact (MemLp.mul (p := 2) (q := 4) (r := 4 / 3) (memLp_rddu X' R none j).star (hw R)).add
      (MemLp.mul (p := 4) (q := 2) (r := 4 / 3) (hφ X' R).star (hdw R j))
  -- integrability of the products
  have iBz : ∀ (R : ℝ) (k : Fin 2), IntegrableOn (fun x => B k x * z x)
      (Metric.ball 0 R) volume := fun R k =>
    (rd_memLp_two (by norm_num) (hB R k)).integrable_mul (hz R)
  have idBz : ∀ (R : ℝ) (k j : Fin 2), IntegrableOn (fun x => dB k j x * z x)
      (Metric.ball 0 R) volume := fun R k j => (hdB R k j).integrable_mul (hz R)
  have iBz' : ∀ (R : ℝ) (k j : Fin 2), IntegrableOn (fun x => B k x * z' j x)
      (Metric.ball 0 R) volume := fun R k j =>
    MemLp.integrable_mul (p := 4) (q := 4 / 3) (hB R k) (hz' R j)
  -- the weights
  have hηC : Continuous fun x => (η x : ℂ) := Complex.continuous_ofReal.comp hη.continuous
  have hηCc : HasCompactSupport fun x => (η x : ℂ) := SobolevScalar.hasCompactSupport_ofReal hηc
  have hdη : ∀ j, Continuous fun x => ((fderiv ℝ η x (e j) : ℝ) : ℂ) := fun j =>
    Complex.continuous_ofReal.comp ((hη.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hdηc : ∀ j, HasCompactSupport fun x => ((fderiv ℝ η x (e j) : ℝ) : ℂ) := fun j =>
    SobolevScalar.hasCompactSupport_ofReal (hηc.fderiv_apply ℝ (e j))
  have jBz : ∀ k j : Fin 2, Integrable
      (fun x => B k x * z x * ((fderiv ℝ η x (e j) : ℝ) : ℂ)) :=
    fun k j => rd_integrable_mul (hdη j) (hdηc j) fun R => iBz R k
  have jdBz : ∀ k j : Fin 2, Integrable (fun x => dB k j x * z x * (η x : ℂ)) :=
    fun k j => rd_integrable_mul hηC hηCc fun R => idBz R k j
  have jBz' : ∀ k j : Fin 2, Integrable (fun x => B k x * z' j x * (η x : ℂ)) :=
    fun k j => rd_integrable_mul hηC hηCc fun R => iBz' R k j
  -- local integrability, for the product rule
  have loc : ∀ h : Plane → ℝ, (∀ R : ℝ, IntegrableOn h (Metric.ball 0 R) volume) →
      LocallyIntegrableOn h univ volume := by
    intro h hh
    rw [locallyIntegrableOn_univ]
    exact fun x => ⟨Metric.ball 0 (‖x‖ + 1),
      Metric.isOpen_ball.mem_nhds (by simp), hh _⟩
  have l22 : ∀ f g : Plane → ℂ,
      (∀ R : ℝ, MemLp f 2 (volume.restrict (Metric.ball 0 R))) →
      (∀ R : ℝ, MemLp g 2 (volume.restrict (Metric.ball 0 R))) →
      LocallyIntegrableOn (fun x => ‖f x‖ * ‖g x‖) univ volume := fun f g hf hg =>
    loc _ fun R => (hf R).norm.integrable_mul (hg R).norm
  have two4 : ∀ (f : Plane → ℂ), (∀ R : ℝ, MemLp f 4 (volume.restrict (Metric.ball 0 R))) →
      ∀ R : ℝ, MemLp f 2 (volume.restrict (Metric.ball 0 R)) :=
    fun f hf R => rd_memLp_two (by norm_num) (hf R)
  -- the weak derivative of `z`
  have hzd : ∀ j, HasWeakDeriv univ (e j) z (z' j) := fun j => by
    have hc : HasWeakDeriv univ (e j) (fun x => conj (X'.φ x))
        (fun x => conj (rddu X' none j x)) :=
      HasWeakDeriv.clm_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) (hasWeakDeriv_rdu X' none j)
    have hwd : HasWeakDeriv univ (e j) (fun x => X.φ x - X'.φ x)
        (fun x => rddu X none j x - rddu X' none j x) :=
      (hasWeakDeriv_rdu X none j).sub (hasWeakDeriv_rdu X' none j)
    exact HasWeakDeriv.bilin (ContinuousLinearMap.mul ℝ ℂ) isOpen_univ hc hwd
      (l22 _ _ (two4 _ fun R => (hφ X' R).star) (two4 _ hw))
      (l22 _ _ (fun R => (memLp_rddu X' R none j).star) (two4 _ hw))
      (l22 _ _ (two4 _ fun R => (hφ X' R).star) fun R => hdw R j)
  -- the weak derivative of `B z`, tested against `η`
  have key : ∀ k j : Fin 2, (∫ x, B k x * z x * ((fderiv ℝ η x (e j) : ℝ) : ℂ)) =
      -∫ x, (dB k j x * z x * (η x : ℂ) + B k x * z' j x * (η x : ℂ)) := by
    intro k j
    have hBd : HasWeakDeriv univ (e j) (B k) (dB k j) :=
      (hasWeakDeriv_rdu X (some k) j).sub (hasWeakDeriv_rdu X' (some k) j)
    have h := HasWeakDeriv.bilin (ContinuousLinearMap.mul ℝ ℂ) isOpen_univ hBd (hzd j)
      (l22 _ _ (two4 _ fun R => hB R k) hz) (l22 _ _ (fun R => hdB R k j) hz)
      (loc _ fun R => MemLp.integrable_mul (p := 4) (q := 4 / 3) (hB R k).norm (hz' R j).norm)
    have h1 := h.2.2 η hη hηc (subset_univ _)
    simp only [ContinuousLinearMap.mul_apply', Complex.real_smul] at h1
    refine (integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)).trans
      (h1.trans (congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x => ?_))))
    ring
  have eM : M = fun x => B 1 x * z' 0 x * (η x : ℂ) - B 0 x * z' 1 x * (η x : ℂ) := by
    funext x; simp only [M]; ring
  have eK : K = fun x =>
      (B 1 x * z x * ((fderiv ℝ η x (e 0) : ℝ) : ℂ) -
        B 0 x * z x * ((fderiv ℝ η x (e 1) : ℝ) : ℂ)) +
      (dB 1 0 x * z x * (η x : ℂ) - dB 0 1 x * z x * (η x : ℂ)) := by
    funext x; simp only [K]; ring
  have i1 : Integrable (fun x => B 1 x * z x * ((fderiv ℝ η x (e 0) : ℝ) : ℂ) -
      B 0 x * z x * ((fderiv ℝ η x (e 1) : ℝ) : ℂ)) := (jBz 1 0).sub (jBz 0 1)
  have i2 : Integrable (fun x => dB 1 0 x * z x * (η x : ℂ) - dB 0 1 x * z x * (η x : ℂ)) :=
    (jdBz 1 0).sub (jdBz 0 1)
  refine ⟨?_, ?_, ?_⟩
  · rw [eM]; exact (jBz' 1 0).sub (jBz' 0 1)
  · rw [eK]; exact i1.add i2
  · rw [eM, eK, integral_sub (jBz' 1 0) (jBz' 0 1), integral_add i1 i2,
      integral_sub (jBz 1 0) (jBz 0 1), integral_sub (jdBz 1 0) (jdBz 0 1), key 1 0, key 0 1,
      integral_add (jdBz 1 0) (jBz' 1 0), integral_add (jdBz 0 1) (jBz' 0 1)]
    ring

/-! ### The energy inequality -/

private theorem rd_ofReal_integral_le {f : Plane → ℝ} (hf : Integrable f) :
    ENNReal.ofReal (∫ x, f x) ≤ ∫⁻ x, ENNReal.ofReal (f x) := by
  refine (ENNReal.ofReal_le_ofReal
    (integral_mono hf hf.pos_part fun x => le_max_left _ _)).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hf.pos_part
    (Eventually.of_forall fun x => le_max_right _ _)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_mono.map_max, ENNReal.ofReal_zero, max_eq_left zero_le]

private theorem rd_toReal_eLpNorm_sq {f : Plane → ℝ} (hf : MemLp f 2 volume) :
    (eLpNorm f 2 volume ^ 2).toReal = ∫ x, f x ^ 2 := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat]
  have h0 : 0 ≤ ∫ x, ‖f x‖ ^ (2 : ℝ) := integral_nonneg fun x => by positivity
  rw [← Real.rpow_mul_natCast h0, show (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- The localised energy inequality for the difference `w = φ - φ'`, `B = A - A'` of two
finite-energy solutions with the same Gauss tension field, in the proof of the unconditional
uniqueness of Section 10. Here `ρ = 1 + |φ| + |φ'|`. -/
theorem cutSq_deriv (lam : ℝ) : ∃ C : ℝ≥0, ∀ (T : ℝ) (X X' : ℝ → FEConfig) (η : Plane → ℝ) (t : ℝ),
    IsSolutionDT lam (Icc 0 T) X → IsSolutionDT lam (Icc 0 T) X' →
    (∀ r ∈ Icc 0 T, (X r).G =ᵐ[volume] (X' r).G) → ContDiff ℝ ∞ η → HasCompactSupport η →
    (∀ x, 0 ≤ η x) → t ∈ Ioo 0 T →
    ∃ D : ℝ, HasDerivAt (fun r => cutSq η (X r) (X' r)) D t ∧
      ENNReal.ofReal (D + (∑ j, ∑ k,
          eLpNorm (fun x => η x * ((X t).da j k x - (X' t).da j k x)) 2 volume ^ 2).toReal) ≤
        C * ∫⁻ x, ENNReal.ofReal
          (η x ^ 2 * (‖(X t).φ x - (X' t).φ x‖ * (∑ k, |(X t).a k x - (X' t).a k x|) *
              (∑ j, (‖(X t).Dφ j x‖ + ‖(X' t).Dφ j x‖)) +
            ‖(X t).φ x - (X' t).φ x‖ * (∑ k, |(X t).a k x - (X' t).a k x|) ^ 2 *
              (1 + ‖(X t).φ x‖ + ‖(X' t).φ x‖) +
            (‖(X t).φ x - (X' t).φ x‖ + ∑ k, |(X t).a k x - (X' t).a k x|) ^ 2 *
              (1 + ‖(X t).φ x‖ + ‖(X' t).φ x‖) ^ 2) +
          η x * ‖fderiv ℝ η x‖ *
            (‖(X t).φ x - (X' t).φ x‖ * (∑ j, ‖(X t).Dφ j x - (X' t).Dφ j x‖) +
            ‖(X t).φ x - (X' t).φ x‖ * (∑ k, |(X t).a k x - (X' t).a k x|) *
              (1 + ‖(X t).φ x‖ + ‖(X' t).φ x‖) +
            (∑ k, |(X t).a k x - (X' t).a k x|) *
              ∑ j, ∑ k, |(X t).da j k x - (X' t).da j k x|)) := by
  refine ⟨(12 + |lam|).toNNReal, ?_⟩
  intro T X X' η t h h' hG hη hηc hη0 ht
  -- the weight `η²`
  set χ : Plane → ℝ := fun x => η x ^ 2 with hχdef
  have hχ : ContDiff ℝ ∞ χ := hη.pow 2
  have hχc : HasCompactSupport χ := hηc.comp_left (g := fun y : ℝ => y ^ 2) (zero_pow two_ne_zero)
  have hdχ : ∀ x j, fderiv ℝ χ x (e j) = 2 * η x * fderiv ℝ η x (e j) := by
    intro x j
    have h1 := ((hη.differentiable (by simp)) x).hasFDerivAt.pow 2
    have h2 : fderiv ℝ χ x = _ := h1.fderiv
    rw [h2]
    simp
  -- the derivative
  set Q : Option (Fin 2) → Plane → ℂ := fun o x =>
    rdQ (χ x) (fun j => fderiv ℝ χ x (e j)) (rdu (X t) o x - rdu (X' t) o x)
      (fun j => rddu (X t) o j x - rddu (X' t) o j x)
      (fun j => rdf (X t) o j x - rdf (X' t) o j x)
      (rdg lam (X t) o x - rdg lam (X' t) o x) with hQ
  have hQi : ∀ o, Integrable (Q o) := fun o =>
    rd_integrable_rdQ hχ hχc
      (u := fun x => rdu (X t) o x - rdu (X' t) o x)
      (du := fun j x => rddu (X t) o j x - rddu (X' t) o j x)
      (f := fun j x => rdf (X t) o j x - rdf (X' t) o j x)
      (g := fun x => rdg lam (X t) o x - rdg lam (X' t) o x)
      (fun R => (memLp_rdu (X t) R o).sub (memLp_rdu (X' t) R o))
      (fun R j => (memLp_rddu (X t) R o j).sub (memLp_rddu (X' t) R o j))
      (fun R j => (memLp_rdf (X t) R o j).sub (memLp_rdf (X' t) R o j))
      (fun R => (memLp_rdg (X t) R lam o).sub (memLp_rdg (X' t) R lam o))
  refine ⟨∑ o, 2 * (∫ x, Q o x).re, ?_, ?_⟩
  · have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun o _ =>
      rd_hasDerivAt_sq h h' hχ hχc ht o
    refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    have hi : ∀ o, Integrable (fun x => χ x * ‖rdu (X r) o x - rdu (X' r) o x‖ ^ 2) := by
      intro o
      have h1 : Integrable (fun x => ((‖rdu (X r) o x - rdu (X' r) o x‖ ^ 2 : ℝ) : ℂ) *
          (χ x : ℂ)) :=
        rd_integrable_mul (Complex.continuous_ofReal.comp hχ.continuous)
          (SobolevScalar.hasCompactSupport_ofReal hχc) fun R =>
            ((rd_memLp_two (by norm_num)
              ((memLp_rdu (X r) R o).sub (memLp_rdu (X' r) R o))).integrable_norm_pow
                two_ne_zero).ofReal
      refine h1.re.congr (Eventually.of_forall fun x => ?_)
      simp only [← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re, mul_comm]
    simp only [cutSq]
    rw [← integral_finsetSum _ fun o _ => hi o]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [rdu, Fintype.sum_option, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, χ, mul_add, Finset.mul_sum]
  -- the inequality
  obtain ⟨hMi, hKi, hMK⟩ := rd_parts (X t) (X' t) hχ hχc
  set M : Plane → ℂ := fun x => (χ x : ℂ) *
    ((rdu (X t) (some 1) x - rdu (X' t) (some 1) x) *
        (conj (rddu (X' t) none 0 x) * ((X t).φ x - (X' t).φ x) +
          conj ((X' t).φ x) * (rddu (X t) none 0 x - rddu (X' t) none 0 x)) -
      (rdu (X t) (some 0) x - rdu (X' t) (some 0) x) *
        (conj (rddu (X' t) none 1 x) * ((X t).φ x - (X' t).φ x) +
          conj ((X' t).φ x) * (rddu (X t) none 1 x - rddu (X' t) none 1 x))) with hM
  set K : Plane → ℂ := fun x =>
    ((fderiv ℝ χ x (e 0) : ℝ) * (rdu (X t) (some 1) x - rdu (X' t) (some 1) x) -
          (fderiv ℝ χ x (e 1) : ℝ) * (rdu (X t) (some 0) x - rdu (X' t) (some 0) x)) *
        (conj ((X' t).φ x) * ((X t).φ x - (X' t).φ x)) +
      (χ x : ℂ) * ((rddu (X t) (some 1) 0 x - rddu (X' t) (some 1) 0 x) -
          (rddu (X t) (some 0) 1 x - rddu (X' t) (some 0) 1 x)) *
        (conj ((X' t).φ x) * ((X t).φ x - (X' t).φ x)) with hK
  replace hMi : Integrable M := hMi
  replace hKi : Integrable K := hKi
  replace hMK : (∫ x, M x) = -∫ x, K x := hMK
  have hL : ∀ F : Plane → ℂ, Integrable F → Integrable (fun x => rdL (F x)) ∧
      (∫ x, rdL (F x)) = rdL (∫ x, F x) := by
    intro F hF
    refine ⟨hF.re.add hF.im, ?_⟩
    simp only [rdL]
    rw [← RCLike.re_to_complex, ← RCLike.im_to_complex, ← integral_re hF, ← integral_im hF]
    exact integral_add hF.re hF.im
  have hQre : ∀ o, Integrable (fun x => 2 * (Q o x).re) := fun o => (hQi o).re.const_mul 2
  set S : Plane → ℝ := fun x =>
    ∑ j, ∑ k, (η x * ((X t).da j k x - (X' t).da j k x)) ^ 2 with hS
  have hda : ∀ j k, MemLp (fun x => η x * ((X t).da j k x - (X' t).da j k x)) 2 volume := by
    intro j k
    obtain ⟨c, hc⟩ := hη.continuous.bounded_above_of_compact_support hηc
    exact MemLp.mul (p := ⊤) (q := 2) (r := 2)
      (memLp_top_of_bound hη.continuous.aestronglyMeasurable c (Eventually.of_forall hc))
      (((X t).memLp_da j k).sub ((X' t).memLp_da j k))
  have hSi : Integrable S :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      MeasureTheory.MemLp.integrable_sq (hda j k)
  have hsumS : (∑ j, ∑ k,
      eLpNorm (fun x => η x * ((X t).da j k x - (X' t).da j k x)) 2 volume ^ 2).toReal =
      ∫ x, S x := by
    have hfin : ∀ j k,
        eLpNorm (fun x => η x * ((X t).da j k x - (X' t).da j k x)) 2 volume ^ 2 ≠ ⊤ :=
      fun j k => ENNReal.pow_ne_top (hda j k).eLpNorm_lt_top.ne
    rw [ENNReal.toReal_sum fun j _ => ENNReal.sum_ne_top.2 fun k _ => hfin j k]
    simp only [S]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      MeasureTheory.MemLp.integrable_sq (hda j k)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.toReal_sum fun k _ => hfin j k,
      integral_finsetSum _ fun k _ => MeasureTheory.MemLp.integrable_sq (hda j k)]
    exact Finset.sum_congr rfl fun k _ => rd_toReal_eLpNorm_sq (hda j k)
  set I : Plane → ℝ := fun x => (∑ o, 2 * (Q o x).re) - 2 * rdL (M x) - 2 * rdL (K x) with hI
  have hIsum : Integrable (fun x => ∑ o, 2 * (Q o x).re) :=
    integrable_finsetSum _ fun o _ => hQre o
  have hLM := (hL M hMi).1.const_mul 2
  have hLK := (hL K hKi).1.const_mul 2
  have hIi : Integrable I := (hIsum.sub hLM).sub hLK
  have hD : (∑ o, 2 * (∫ x, Q o x).re) = ∫ x, I x := by
    have e1 : (∫ x, I x) = (∫ x, ∑ o, 2 * (Q o x).re) - (∫ x, 2 * rdL (M x)) -
        ∫ x, 2 * rdL (K x) := by
      have e2 := integral_sub (μ := volume) (hIsum.sub hLM) hLK
      simp only [Pi.sub_apply] at e2
      exact e2.trans (congrArg (· - _) (integral_sub hIsum hLM))
    have e3 : (∫ x, rdL (M x)) + (∫ x, rdL (K x)) = 0 := by
      rw [(hL M hMi).2, (hL K hKi).2, hMK]
      simp only [rdL, Complex.neg_re, Complex.neg_im]
      ring
    rw [e1, integral_const_mul, integral_const_mul, integral_finsetSum _ fun o _ => hQre o]
    have e4 : (∑ o, ∫ x, 2 * (Q o x).re) = ∑ o, 2 * (∫ x, Q o x).re := by
      refine Finset.sum_congr rfl fun o _ => ?_
      have e5 : (∫ x, (Q o x).re) = (∫ x, Q o x).re := integral_re (hQi o)
      rw [integral_const_mul, e5]
    rw [e4]
    linear_combination (2 : ℝ) * e3
  rw [hsumS, hD, ← integral_add hIi hSi]
  refine (rd_ofReal_integral_le (hIi.add hSi)).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono_ae ?_
  -- the pointwise facts at time `t`
  have hGt := hG t (Ioo_subset_Icc_self ht)
  have hdG : ∀ᵐ x, ∀ j, (X t).dG j x = (X' t).dG j x := by
    rw [ae_all_iff]
    intro j
    have h1 : HasWeakDeriv univ (e j) (X' t).G ((X t).dG j) :=
      ((X t).weak_dG j).congr_ae (by rw [Measure.restrict_univ]; exact hGt)
        (EventuallyEq.refl _ _)
    have h2 := HasWeakDeriv.ae_unique isOpen_univ h1 ((X' t).weak_dG j)
    rwa [Measure.restrict_univ] at h2
  filter_upwards [hGt, hdG] with x hGx hdGx
  rw [ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hF : ((X t).da 0 1 x - (X' t).da 0 1 x) - ((X t).da 1 0 x - (X' t).da 1 0 x) =
      (‖(X' t).φ x‖ ^ 2 - ‖(X t).φ x‖ ^ 2) / 2 := by
    simp only [FEConfig.G, gaussTension, FEConfig.F] at hGx
    linear_combination -hGx
  have hdηle : ∀ j, |fderiv ℝ η x (e j)| ≤ ‖fderiv ℝ η x‖ := by
    intro j
    have h1 := (fderiv ℝ η x).le_opNorm (e j)
    rwa [Real.norm_eq_abs, show ‖e j‖ = 1 by simp [e], mul_one] at h1
  have key := rd_pointwise lam (η x) ‖fderiv ℝ η x‖ (fun j => fderiv ℝ η x (e j))
    (fun j => (X t).a j x) (fun j => (X' t).a j x) ((X t).φ x) ((X' t).φ x)
    (fun j => (X t).Dφ j x) (fun j => (X' t).Dφ j x) (fun j k => (X t).da j k x)
    (fun j k => (X' t).da j k x) (fun j => (X t).dG j x)
    (fun j => (X t).heatSource j x) (fun j => (X' t).heatSource j x) (hη0 x) hdηle hF
    (fun j => by simp only [FEConfig.heatSource, FEConfig.current, eps])
    (fun j => by simp only [FEConfig.heatSource, FEConfig.current, eps, hdGx])
  have eS : S x = η x ^ 2 * ∑ j, ∑ k, ((X t).da j k x - (X' t).da j k x) ^ 2 := by
    simp only [S, mul_pow, Finset.mul_sum]
  have eI : ∀ a b : ℂ, Complex.I * a - Complex.I * b = Complex.I * (a - b) :=
    fun a b => (mul_sub _ _ _).symm
  dsimp only [Pi.add_apply]
  rw [eS]
  simp only [I, Q, M, K, Fintype.sum_option, rdu, rddu, rdf, rdg, hdχ, χ, eI,
    Complex.ofReal_sub, Complex.ofReal_mul] at key ⊢
  exact key

end Magnetic
