module

public import css_gwp.Picard.Commutator
public import css_gwp.Picard.Fields.Step
public import css_gwp.Picard.Tame

/-!
# Helpers for the difference estimates of Appendix C

Norm inequalities and bounds on one time slice of an iterate.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.Contraction

/-! ### Norms -/

/-- A continuous function with `‖f‖_{L^∞} ≤ M` is bounded by `M` everywhere. -/
theorem norm_le_of_top {F : Type*} [NormedAddCommGroup F] {f : Plane → F} (hf : Continuous f)
    {M : ℝ} (hM : 0 ≤ M) (h : eLpNorm f ⊤ volume ≤ ENNReal.ofReal M) (x : Plane) :
    ‖f x‖ ≤ M := by
  have hae : ∀ᵐ y ∂(volume : Measure Plane), ‖f y‖ ≤ M := by
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at h
    filter_upwards [eNorm_ae_le_eLpNormEssSup f volume] with y hy
    have := hy.trans h
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hM] at this
  have hopen : IsOpen {y | M < ‖f y‖} := isOpen_lt continuous_const hf.norm
  have h0 : volume {y | M < ‖f y‖} = 0 := by
    refine measure_mono_null (fun y hy => ?_) (ae_iff.1 hae)
    exact not_le.2 (show M < ‖f y‖ from hy)
  replace h0 := (hopen.measure_eq_zero_iff (volume : Measure Plane)).1 h0
  exact not_lt.1 fun hx => (h0 ▸ (show x ∈ {y | M < ‖f y‖} from hx) : x ∈ (∅ : Set Plane))

/-- `‖F‖₂ ≤ c ‖f‖₂` if `|F| ≤ c |f|` pointwise. -/
theorem l2_le {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G] {f : Plane → F}
    {g : Plane → G} {c : ℝ} (hf : AEStronglyMeasurable f volume) (h : ∀ x, ‖f x‖ ≤ c * ‖g x‖) :
    eLpNorm f 2 volume ≤ ENNReal.ofReal c * eLpNorm g 2 volume :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf (ae_of_all _ h) 2

/-- `‖f g‖₂ ≤ ‖f‖₄ ‖g‖₄`. -/
theorem l2_mul_le_l4 {f g : Plane → ℝ} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm (fun x => f x * g x) 2 volume ≤ eLpNorm f 4 volume * eLpNorm g 4 volume := by
  have h : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
  have := eLpNorm_le_eLpNorm_mul_eLpNorm (p := 4) (q := 4) (r := 2) (fun a b : ℝ => a * b) 1
    continuous_mul hf hg (ae_of_all _ fun x => by rw [one_mul, nnNorm_mul])
  simpa using this

/-- `‖f‖₄ ≤ M` if `‖f‖₂ ≤ M` and `|f| ≤ M`. -/
theorem l4_le_of_l2_top {F : Type*} [NormedAddCommGroup F] {f : Plane → F}
    (hf : Continuous f) {M : ℝ} (h2 : eLpNorm f 2 volume ≤ ENNReal.ofReal M)
    (ht : ∀ x, ‖f x‖ ≤ M) : eLpNorm f 4 volume ≤ ENNReal.ofReal M := by
  have hsq : eLpNorm (fun x => ‖f x‖ * ‖f x‖) 2 volume ≤
      ENNReal.ofReal M * ENNReal.ofReal M := by
    refine (l2_le (g := f) (c := M) (hf.norm.mul hf.norm).aestronglyMeasurable
      fun x => ?_).trans (mul_le_mul_right h2 _)
    rw [Real.norm_eq_abs]
    change |‖f x‖ * ‖f x‖| ≤ _
    rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (ht x) (norm_nonneg _)
  have h4 : eLpNorm (fun x => ‖f x‖ * ‖f x‖) 2 volume = eLpNorm f 4 volume ^ 2 := by
    have := eLpNorm_norm_rpow (μ := (volume : Measure Plane)) (p := 2) (q := 2) f
      hf.aestronglyMeasurable two_pos
    rw [show (2 : ℝ≥0∞) * ENNReal.ofReal 2 = 4 by norm_num] at this
    rw [ENNReal.rpow_two] at this
    rw [← this]
    refine eLpNorm_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Real.rpow_two, sq]
  rw [h4, ← sq] at hsq
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 hsq

/-- `gradNorm 0` is the norm of the function. -/
theorem gradNorm_zero' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Plane → F) :
    gradNorm 0 2 f = eLpNorm f 2 volume := by
  simp [gradNorm]

/-- `gradNorm 1` is the sum of the norms of the two first derivatives. -/
theorem gradNorm_one' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Plane → F) :
    gradNorm 1 2 f = ∑ j, eLpNorm (fun x => fderiv ℝ f x (e j)) 2 volume := by
  unfold gradNorm
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ fun J => ?_
  simp [iterD]

/-- The norms of order `n` of a derivative are bounded by the norms of order `n + 1`. -/
theorem gradNorm_fderiv_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Plane → F)
    (j : Fin 2) (n : ℕ) :
    gradNorm n 2 (fun x => fderiv ℝ f x (e j)) ≤ gradNorm (n + 1) 2 f := by
  have hcat : ∀ J : List (Fin 2),
      iterD e J (fun x => fderiv ℝ f x (e j)) = iterD e (J ++ [j]) f := by
    intro J
    induction J with
    | nil => rfl
    | cons k J ih => simp only [List.cons_append, iterD, ih]
  unfold gradNorm
  have hof : ∀ J : Fin n → Fin 2, List.ofFn J ++ [j] = List.ofFn (Fin.snoc J j : Fin (n + 1) → _) :=
    fun J => by
      rw [List.ofFn_succ', List.concat_eq_append]
      simp
  simp_rw [hcat, hof]
  have hinj : Function.Injective fun J : Fin n → Fin 2 => (Fin.snoc J j : Fin (n + 1) → Fin 2) :=
    fun J K h => by
      have := congrArg Fin.init h
      simpa using this
  refine le_of_eq_of_le (Finset.sum_image (f := fun K : Fin (n + 1) → Fin 2 =>
    eLpNorm (iterD e (List.ofFn K) f) 2 volume) (g := fun J => (Fin.snoc J j : Fin (n + 1) → _))
    (s := Finset.univ) hinj.injOn).symm (Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le)

/-- `x² ≤ M` with `M ≥ 1` implies `x ≤ M`. -/
theorem le_of_sq_le {x : ℝ≥0∞} {M : ℝ} (hM : 1 ≤ M) (h : x ^ 2 ≤ ENNReal.ofReal M) :
    x ≤ ENNReal.ofReal M := by
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (h.trans ?_)
  exact le_self_pow (ENNReal.one_le_ofReal.2 hM) two_ne_zero

/-! ### One time slice -/

/-- The connection of a slice in the direction `e j`. -/
theorem conn_at_e (a : Pot) (r : ℝ) (x : Plane) (j : Fin 2) :
    conn (a.at r) x (e j) = a j (r, x) := by
  fin_cases j <;> simp [conn, Pot.at, e, Fin.sum_univ_two]

/-- On the open slab the covariant derivative is computed on the time slice. -/
theorem covD_slice {T r : ℝ} {a : Pot} {φ : HPlane → ℂ} (hφ : ContDiffOn ℝ ∞ φ (slab T))
    (hr : r ∈ Ioo 0 T) (j : Fin 2) (x : Plane) :
    covD (spConn a) (ex j) φ (r, x) = covD (conn (a.at r)) (e j) (sl φ r) x := by
  simp only [covD, spConn_ex, conn_at_e]
  rw [show sl φ r = fun y => φ (r, y) from rfl, fderiv_slice_slab hφ hr]

/-- Bounds on one time slice of a field with bounded magnetic energy. -/
structure SliceBnd (M : ℝ) (a : Pot) (φ : HPlane → ℂ) (r : ℝ) : Prop where
  φ_le : ∀ x, ‖φ (r, x)‖ ≤ M
  D_le : ∀ j x, ‖covD (spConn a) (ex j) φ (r, x)‖ ≤ M
  D_two : ∀ j, eLpNorm (fun x : Plane => covD (spConn a) (ex j) φ (r, x)) 2 volume ≤
    ENNReal.ofReal M
  D_four : ∀ j, eLpNorm (fun x : Plane => covD (spConn a) (ex j) φ (r, x)) 4 volume ≤
    ENNReal.ofReal M
  DD_four : ∀ i j, eLpNorm (fun x : Plane =>
    covD (spConn a) (ex i) (covD (spConn a) (ex j) φ) (r, x)) 4 volume ≤ ENNReal.ofReal M
  rho_two : eLpNorm (fun x : Plane => chargeField φ (r, x)) 2 volume ≤ ENNReal.ofReal M

/-- The bounds of `SliceBnd` follow from a bound for the magnetic energy of order `3`. -/
theorem exists_sliceBnd : ∃ M : ℝ → ℝ, (∀ E, 1 ≤ M E) ∧ ∀ (E T r : ℝ) (a : Pot)
    (φ : HPlane → ℂ), (∀ k, ContDiffOn ℝ ∞ (a k) (slab T)) → ContDiffOn ℝ ∞ φ (slab T) →
    r ∈ Ioo 0 T → magEnergy 3 (a.at r) (sl φ r) ≤ ENNReal.ofReal (2 * E) →
    SliceBnd (M E) a φ r := by
  obtain ⟨C, hC⟩ := magEnergy_sup
  refine ⟨fun E => max (max 1 (2 * E)) (C (2 * E)), fun E =>
    le_max_of_le_left (le_max_left _ _), fun E T r a φ ha hφ hr hmag => ?_⟩
  set M := max (max 1 (2 * E)) (C (2 * E)) with hMdef
  have hM1 : 1 ≤ M := le_max_of_le_left (le_max_left _ _)
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hCM : (C (2 * E) : ℝ≥0∞) ≤ ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have h2E : ENNReal.ofReal (2 * E) ≤ ENNReal.ofReal M :=
    ENNReal.ofReal_le_ofReal (le_max_of_le_left (le_max_right _ _))
  have has : ∀ k, ContDiff ℝ ∞ (a.at r k) := fun k => contDiff_slice_slab (ha k) hr
  have hφs : ContDiff ℝ ∞ (sl φ r) := contDiff_slice_slab hφ hr
  obtain ⟨h1, h2, h3⟩ := hC (2 * E) (a.at r) (sl φ r) has hφs hmag
  have hD : ∀ j, (fun x : Plane => covD (spConn a) (ex j) φ (r, x)) =
      covD (conn (a.at r)) (e j) (sl φ r) := fun j => funext (covD_slice hφ hr j)
  have hsp : ContDiffOn ℝ ∞ (spConn a) (slab T) := contDiffOn_spConn ha
  have hDs : ∀ j, ContDiffOn ℝ ∞ (covD (spConn a) (ex j) φ) (slab T) := by
    intro j
    have e1 : covD (spConn a) (ex j) φ =
        fun z => fderiv ℝ φ z (ex j) - Complex.I * (a j z : ℂ) * φ z := by
      funext z
      rw [covD, spConn_ex]
    rw [e1]
    exact ((hφ.fderiv_of_isOpen (isOpen_slab_picard T) (m := ∞) le_rfl).clm_apply
      contDiffOn_const).sub ((contDiffOn_const.mul
        (Complex.ofRealCLM.contDiff.comp_contDiffOn (ha j))).mul hφ)
  have hDD : ∀ i j, (fun x : Plane =>
      covD (spConn a) (ex i) (covD (spConn a) (ex j) φ) (r, x)) =
      covD (conn (a.at r)) (e i) (covD (conn (a.at r)) (e j) (sl φ r)) := by
    intro i j
    funext x
    rw [covD_slice (hDs j) hr i x]
    congr 1
    exact hD j
  have hcont : ∀ j, Continuous fun x : Plane => covD (spConn a) (ex j) φ (r, x) := fun j =>
    (contDiff_slice_slab (hDs j) hr).continuous
  have hD_le : ∀ j x, ‖covD (spConn a) (ex j) φ (r, x)‖ ≤ M := by
    intro j
    refine norm_le_of_top (hcont j) hM0 ?_
    rw [hD j]
    exact (h2 j).trans hCM
  have hD_two : ∀ j, eLpNorm (fun x : Plane => covD (spConn a) (ex j) φ (r, x)) 2 volume ≤
      ENNReal.ofReal M := by
    intro j
    have hle : eLpNorm (fun x : Plane => covD (spConn a) (ex j) φ (r, x)) 2 volume ≤
        jetNorm (fun J => iterCovD (conn (a.at r)) e J (sl φ r)) 1 2 := by
      rw [hD j, jetNorm]
      refine le_of_eq_of_le ?_ (Finset.single_le_sum (a := fun _ : Fin 1 => j) (fun _ _ => zero_le)
        (Finset.mem_univ fun _ : Fin 1 => j))
      simp [iterCovD]
    refine le_of_sq_le hM1 ((pow_le_pow_left' hle 2).trans (le_trans ?_ (hmag.trans h2E)))
    refine le_add_left ?_
    exact Finset.single_le_sum (f := fun n =>
      jetNorm (fun J => iterCovD (conn (a.at r)) e J (sl φ r)) n 2 ^ 2)
      (fun _ _ => zero_le) (Finset.mem_Icc.2 ⟨le_rfl, by norm_num⟩)
  refine ⟨?_, hD_le, hD_two, fun j => l4_le_of_l2_top (hcont j) (hD_two j) (hD_le j),
    fun i j => ?_, ?_⟩
  · exact norm_le_of_top hφs.continuous hM0 (h1.trans hCM)
  · rw [hDD i j]
    exact (h3 i j).trans hCM
  · refine le_of_sq_le hM1 (le_trans ?_ (hmag.trans h2E))
    exact le_self_add

end Magnetic.Contraction
