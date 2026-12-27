module

public import css_gwp.Picard.Defs
public import css_gwp.Conservation.Defs
public import css_gwp.Picard.Algebra
public import css_gwp.Picard.Background
public import css_gwp.Picard.Path
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Magnetic.Analysis.WeakDeriv
import css_gwp.Paradifferential.Config

/-!
# Smooth affine solutions are smooth solutions

For a smooth affine path `(a, φ) ∈ (Å, φ̊) + C^∞([0, T]; H^∞)` which solves (CSS-DT), the pair
`(dtConn a, φ)` is a smooth solution of (CSS) in the sense of `def:smooth-1`
(`isSmoothSolution_of_path`), and `(a, φ)` belongs to the solution class `𝔖^N([0, T])` for every
`N` (`isAffineSolution_of_path`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

namespace SmoothClass

/-- The components of the connection `conn a`. -/
private theorem conn_apply_e (a : Fin 2 → Plane → ℝ) (x : Plane) (j : Fin 2) :
    conn a x (e j) = a j x := by
  fin_cases j <;> simp [conn, e, Fin.sum_univ_two]

/-- The curvature of `conn (a.at t)` is the curl of the slice. -/
private theorem curv_conn_at (a : Pot) (t : ℝ) (x : Plane) :
    curv (conn (a.at t)) (e 0) (e 1) x = sderiv 0 (a 1) (t, x) - sderiv 1 (a 0) (t, x) := by
  have hc : ∀ k : Fin 2, (fun y => conn (a.at t) y (e k)) = a.at t k :=
    fun k => funext fun y => conn_apply_e _ y k
  simp only [curv, hc]
  rfl

/-- The spatial slice of the DeTurck connection. -/
private theorem sliceA_dtConn (a : Pot) (t : ℝ) : sliceA (dtConn a) t = conn (a.at t) := by
  funext x
  ext v
  simp [sliceA, dtConn, spConn, conn, Pot.at, Fin.sum_univ_two]

/-- The classical derivatives of an `H^∞` function form a weak jet. -/
private theorem weakJet_classical {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : Plane → F} (hf : ContDiff ℝ ∞ f) (N : ℕ) :
    IsWeakJet N f (fun J => iterD e J f) := by
  refine ⟨rfl, fun j J _ => ?_⟩
  have h : ContDiff ℝ ∞ (iterD e J f) :=
    contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ hf.contDiffOn e J)
  exact SmoothConfig.hasWeakDeriv_of_contDiff h (e j)

/-- The slices of a path are square integrable, also at `t = 0, T`. -/
private theorem memLp_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ}
    (hT : 0 < T) {f : HPlane → F} (hf : HinfPath T f) {t : ℝ} (ht : t ∈ Icc 0 T) :
    MemLp (fun x : Plane => f (t, x)) 2 volume :=
  (hf.slice hT t ht).2 []

/-- Bounded square integrable functions belong to `L⁴`, with `‖f‖₄² ≤ B ‖f‖₂`. -/
private theorem eLpNorm_four_sq_le {f : Plane → ℝ} (hf : AEStronglyMeasurable f volume) {B : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) :
    eLpNorm f 4 volume ^ 2 ≤ ENNReal.ofReal B * eLpNorm f 2 volume := by
  have h1 : eLpNorm (fun x => ‖f x‖ ^ (2 : ℝ)) 2 volume = eLpNorm f 4 volume ^ (2 : ℝ) := by
    rw [eLpNorm_norm_rpow f hf (by norm_num)]
    congr 2
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    norm_num
  rw [← ENNReal.rpow_two, ← h1]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hf.norm.aemeasurable.pow_const _
    |>.aestronglyMeasurable) (Eventually.of_forall fun x => ?_) 2
  rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)

/-- A bounded square integrable function belongs to `L⁴`. -/
private theorem memLp_four {f : Plane → ℝ} (hf : MemLp f 2 volume) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) :
    MemLp f 4 volume := by
  refine (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 ?_
  have h := eLpNorm_four_sq_le hf.aestronglyMeasurable hB
  have h2 : eLpNorm f 4 volume ^ 2 < ⊤ :=
    h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)
  exact (ENNReal.pow_lt_top_iff.1 h2).resolve_right two_ne_zero

/-- If `f(s) - f(t)` is bounded by a multiple of `|s - t|`, it tends to zero. -/
private theorem tendsto_of_lipschitz_bound {t : ℝ} {S : Set ℝ} {g : ℝ → ℝ≥0∞} (M : ℝ≥0)
    (h : ∀ s ∈ S, g s ≤ M * ENNReal.ofReal |s - t|) : Tendsto g (𝓝[S] t) (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => (M : ℝ≥0∞) * ENNReal.ofReal |s - t|) (𝓝[S] t) (𝓝 0) := by
    have h2 : Tendsto (fun s : ℝ => ENNReal.ofReal |s - t|) (𝓝 t) (𝓝 0) := by
      have h3 : Continuous fun s : ℝ => ENNReal.ofReal |s - t| :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      simpa using h3.tendsto t
    have h4 := ENNReal.Tendsto.const_mul (a := (M : ℝ≥0∞)) h2 (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le)
    (eventually_nhdsWithin_of_forall h)

/-- The differences of the slices of a path tend to zero in `L²`. -/
private theorem tendsto_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ}
    (hT : 0 < T) {f : HPlane → F} (hf : HinfPath T f) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun s => eLpNorm (fun x : Plane => f (s, x) - f (t, x)) 2 volume)
      (𝓝[Icc 0 T] t) (𝓝 0) := by
  obtain ⟨M, hM⟩ := hf.eLpNorm_sub_le hT
  exact tendsto_of_lipschitz_bound M fun s hs => hM t ht s hs

/-- The differences of the slices of a scalar path tend to zero in `L⁴`. -/
private theorem tendsto_slice_four {T : ℝ} (hT : 0 < T) {f : HPlane → ℝ} (hf : HinfPath T f) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    Tendsto (fun s => eLpNorm (fun x : Plane => f (s, x) - f (t, x)) 4 volume)
      (𝓝[Icc 0 T] t) (𝓝 0) := by
  obtain ⟨B, hB⟩ := hf.exists_norm_le hT
  have h1 : Tendsto (fun s => ENNReal.ofReal (B + B) *
      eLpNorm (fun x : Plane => f (s, x) - f (t, x)) 2 volume) (𝓝[Icc 0 T] t) (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (B + B)) (tendsto_slice hT hf ht)
      (Or.inr ENNReal.ofReal_ne_top)
    rwa [mul_zero] at this
  have h2 : Tendsto (fun s => eLpNorm (fun x : Plane => f (s, x) - f (t, x)) 4 volume ^ 2)
      (𝓝[Icc 0 T] t) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun _ => zero_le) (eventually_nhdsWithin_of_forall fun s hs => ?_)
    refine eLpNorm_four_sq_le ?_ fun x => ?_
    · exact ((hf.continuous_slice hs).sub (hf.continuous_slice ht)).aestronglyMeasurable
    · exact (norm_sub_le _ _).trans (add_le_add (hB _ ⟨hs, mem_univ x⟩) (hB _ ⟨ht, mem_univ x⟩))
  have h3 := h2.ennrpow_const (1 / 2 : ℝ)
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h3
  refine h3.congr fun s => ?_
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

/-- A function which agrees with a path on the open slab is in `C^∞_t H^∞_x`. -/
private theorem boundedHinf_of_eqOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ}
    {f P : HPlane → F} (hP : HinfPath T P) (h : EqOn f P (slab T)) : BoundedHinf T f := by
  intro J
  obtain ⟨M, hM, hPM⟩ := hP.2 J
  refine ⟨M, hM, fun t ht => ?_⟩
  have he : (fun x : Plane => iterD etx J f (t, x)) = fun x => iterD etx J P (t, x) :=
    funext fun x => iterD_congr (isOpen_slab_path T) h J ⟨ht, mem_univ x⟩
  rw [he]
  exact hPM t ht

end SmoothClass

open SmoothClass

/-- A smooth affine solution is a smooth solution of (CSS) in the sense of `def:smooth-1`. -/
theorem isSmoothSolution_of_path {lam T : ℝ} (hT : 0 < T) {X₀ : FEConfig} (hX₀ : IsBackground X₀)
    {a : Pot} {φ : HPlane → ℂ} (h : IsAffinePath T X₀ a φ)
    (heq : ∀ z ∈ slab T, SolvesCSSDT lam a φ z) :
    ∃ Y : ℝ → FEConfig, IsSmoothSolution lam T (dtConn a) φ Y := by
  obtain ⟨hacb, hφcb, hcharge, hcurl, hdiv, hD, -, hJ⟩ := h.fields hT hX₀
  set v : Fin 2 → HPlane → ℝ := fun k z => a k z - X₀.a k z.2 with hvdef
  set u : HPlane → ℂ := fun z => φ z - X₀.φ z.2 with hudef
  have hv : ∀ k, HinfPath T (v k) := h.a
  have hu : HinfPath T u := h.φ
  set g : HPlane → ℝ := fun z => chargeField φ z - (sderiv 0 (a 1) z - sderiv 1 (a 0) z) with hgdef
  have hg : HinfPath T g := hcharge.sub hcurl
  set D : Fin 2 → HPlane → ℂ := fun j z => sderiv j φ z - Complex.I * (a j z : ℂ) * φ z with hDdef
  have hD' : ∀ j, HinfPath T (D j) := hD
  have has : ∀ t ∈ Icc 0 T, ∀ k, ContDiff ℝ ∞ (a.at t k) :=
    fun t ht k => contDiff_slice_closed (hacb k).1 ht
  have hφs : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (sl φ t) :=
    fun t ht => contDiff_slice_closed hφcb.1 ht
  have hgs : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ fun x => g (t, x) :=
    fun t ht => contDiff_slice_closed hg.1 ht
  -- splitting the derivatives of the potential into the path and the background
  have hsa : ∀ t ∈ Icc 0 T, ∀ (j k : Fin 2) (x : Plane),
      sderiv j (a k) (t, x) = sderiv j (v k) (t, x) + fderiv ℝ (X₀.a k) x (e j) := by
    intro t ht j k x
    have h1 : DifferentiableAt ℝ (fun y => v k (t, y)) x :=
      (contDiff_slice_closed (hv k).1 ht).differentiable (by simp) x
    have h2 : DifferentiableAt ℝ (X₀.a k) x := (hX₀.smooth_a k).differentiable (by simp) x
    have e1 : (fun y => a k (t, y)) = fun y => v k (t, y) + X₀.a k y := by
      funext y; simp only [hvdef]; ring
    change fderiv ℝ (fun y => a k (t, y)) x (e j) = fderiv ℝ (fun y => v k (t, y)) x (e j) + _
    rw [e1, fderiv_fun_add h1 h2]
    rfl
  have hmema : ∀ t ∈ Icc 0 T, ∀ k, MemLp (a.at t k) 4 volume := by
    intro t ht k
    obtain ⟨B, hB⟩ := (hv k).exists_norm_le hT
    have h1 := memLp_four (memLp_slice hT (hv k) ht) fun x => hB _ ⟨ht, mem_univ x⟩
    refine (h1.add (X₀.memLp_a k)).ae_eq (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, hvdef, Pot.at]
    ring
  have hmemda : ∀ t ∈ Icc 0 T, ∀ j k, MemLp (fun x => sderiv j (a k) (t, x)) 2 volume := by
    intro t ht j k
    refine ((memLp_slice hT ((hv k).sderiv hT j) ht).add (X₀.memLp_da j k)).ae_eq ?_
    filter_upwards [hX₀.da_ae j k] with x hx
    rw [Pi.add_apply, hx, hsa t ht j k x]
  have hmemch : ∀ t ∈ Icc 0 T, MemLp (fun x => 1 - ‖sl φ t x‖ ^ 2) 2 volume := by
    intro t ht
    refine ((memLp_slice hT hcharge ht).const_mul 2).ae_eq (Eventually.of_forall fun x => ?_)
    simp only [chargeField, sl]
    ring
  have hmemG : ∀ t ∈ Icc 0 T, MemLp (fun x => g (t, x)) ⊤ volume := by
    intro t ht
    obtain ⟨B, hB⟩ := hg.exists_norm_le hT
    exact memLp_top_of_bound (hgs t ht).continuous.aestronglyMeasurable B
      (Eventually.of_forall fun x => hB _ ⟨ht, mem_univ x⟩)
  have hweakD : ∀ t ∈ Icc 0 T, ∀ j : Fin 2, HasWeakCovD univ (conn (a.at t)) (e j) (sl φ t)
      (fun x => D j (t, x)) := by
    intro t ht j
    have hconn : ContDiff ℝ ∞ (conn (a.at t)) := contDiff_conn_of (has t ht)
    have h1 := (isCovJet_of_contDiff hconn (hφs t ht) 1).cons j [] (by simp)
    have e1 : iterCovD (conn (a.at t)) e [j] (sl φ t) = fun x => D j (t, x) := by
      funext x
      change covD (conn (a.at t)) (e j) (sl φ t) x = _
      rw [covD, conn_apply_e]
      rfl
    rw [e1] at h1
    exact h1
  let Z : (t : ℝ) → t ∈ Icc 0 T → FEConfig := fun t ht =>
    { a := a.at t
      φ := sl φ t
      da := fun j k x => sderiv j (a k) (t, x)
      Dφ := fun j x => D j (t, x)
      dG := fun j x => sderiv j g (t, x)
      weak_da := fun j k => SmoothConfig.hasWeakDeriv_of_contDiff (has t ht k) (e j)
      weak_Dφ := hweakD t ht
      weak_dG := fun j => SmoothConfig.hasWeakDeriv_of_contDiff (hgs t ht) (e j)
      memLp_a := hmema t ht
      memLp_da := hmemda t ht
      memLp_Dφ := fun j => memLp_slice hT (hD' j) ht
      memLp_charge := hmemch t ht
      memLp_G := hmemG t ht
      memLp_dG := fun j => memLp_slice hT (hg.sderiv hT j) ht }
  let Y : ℝ → FEConfig := fun t => if ht : t ∈ Icc 0 T then Z t ht else X₀
  have hY : ∀ t (ht : t ∈ Icc 0 T), Y t = Z t ht := fun t ht => dite_eq_left ht
  have hsmooth : ∀ t (ht : t ∈ Icc 0 T), IsSmoothConfig (Z t ht) := by
    intro t ht
    have hconn : ContDiff ℝ ∞ (conn (a.at t)) := contDiff_conn_of (has t ht)
    refine ⟨⟨fun J => iterCovD (conn (a.at t)) e J (sl φ t),
      fun N => isCovJet_of_contDiff hconn (hφs t ht) N, fun J hJne => ?_⟩, ?_⟩
    · obtain ⟨U, hU, -, hUs⟩ := hJ J hJne
      have e1 : iterCovD (conn (a.at t)) e J (sl φ t) = fun x => U (t, x) := funext (hUs t ht)
      beta_reduce
      rw [e1]
      exact memLp_slice hT hU ht
    · have hc : ContDiff ℝ ∞ fun x => sderiv 0 (a 1) (t, x) - sderiv 1 (a 0) (t, x) :=
        contDiff_slice_closed hcurl.1 ht
      refine ⟨fun J => iterD e J fun x => sderiv 0 (a 1) (t, x) - sderiv 1 (a 0) (t, x), rfl,
        fun j J => ?_, fun J => (hcurl.slice hT t ht).2 J⟩
      exact (weakJet_classical hc (J.length + 1)).cons j J (Nat.lt_succ_self _)
  refine ⟨Y, ?_, hφcb.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- smoothness of the connection
    have hsp : ContDiffOn ℝ ∞ (spConn a) (Icc 0 T ×ˢ univ) := by
      unfold spConn
      exact ContDiffOn.sum fun k _ => (hacb k).1.smul contDiffOn_const
    exact (hdiv.1.smul contDiffOn_const).add hsp
  · exact (css_deturck_iff (isOpen_slab_path T)
      (fun k => ((hacb k).1.mono (slab_subset_closed T)).of_le (by simp))
      ((hφcb.1.mono (slab_subset_closed T)).of_le (by simp))).2 heq
  · intro t ht k
    rw [hY t ht]
    funext x
    simp [Z, Pot.at]
  · intro t ht
    rw [hY t ht]
    rfl
  · intro t ht
    rw [hY t ht]
    exact hsmooth t ht
  · -- uniform bounds of the covariant energies
    intro N
    obtain ⟨Mc, hMc⟩ := hcharge.eLpNorm_slice_le hT
    obtain ⟨Mg, hMg⟩ := hg.slice_bound hT N
    have hU : ∀ J : List (Fin 2), ∃ M : ℝ≥0, J ≠ [] → ∀ t ∈ Icc 0 T,
        eLpNorm (iterCovD (conn (a.at t)) e J (sl φ t)) 2 volume ≤ M := by
      intro J
      by_cases hJne : J = []
      · exact ⟨0, fun h => absurd hJne h⟩
      obtain ⟨U, hU, -, hUs⟩ := hJ J hJne
      obtain ⟨M, hM⟩ := hU.eLpNorm_slice_le hT
      refine ⟨M, fun _ t ht => ?_⟩
      have e1 : iterCovD (conn (a.at t)) e J (sl φ t) = fun x => U (t, x) := funext (hUs t ht)
      rw [e1]
      exact hM t ht
    choose MU hMU using hU
    refine ⟨(2 * (Mc : ℝ≥0∞)) ^ 2 + ∑ _n ∈ Finset.range (N + 1), (Mg : ℝ≥0∞) ^ 2 +
      ∑ n ∈ Finset.Icc 1 N, (∑ J : Fin n → Fin 2, (MU (List.ofFn J) : ℝ≥0∞)) ^ 2, ?_,
      fun t ht => ?_⟩
    · refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨?_, ?_⟩, ?_⟩
      · exact ENNReal.pow_ne_top (ENNReal.mul_ne_top (by simp) (by simp))
      · exact ENNReal.sum_ne_top.2 fun _ _ => ENNReal.pow_ne_top (by simp)
      · exact ENNReal.sum_ne_top.2 fun _ _ =>
          ENNReal.pow_ne_top (ENNReal.sum_ne_top.2 fun _ _ => by simp)
    have hG : gaussTension (fun x => φ (t, x))
        (curv (sliceA (dtConn a) t) (e 0) (e 1)) = fun x => g (t, x) := by
      funext x
      rw [sliceA_dtConn]
      simp only [gaussTension, curv_conn_at]
      rfl
    unfold covEnergy
    rw [hG, sliceA_dtConn]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · refine pow_le_pow_left' ?_ 2
      have e1 : (fun x => 1 - ‖φ (t, x)‖ ^ 2) = (2 : ℝ) • fun x => chargeField φ (t, x) := by
        funext x
        simp only [Pi.smul_apply, chargeField, smul_eq_mul]
        ring
      rw [e1, eLpNorm_const_smul]
      refine mul_le_mul' (le_of_eq ?_) (hMc t ht)
      rw [← ofReal_norm]
      norm_num
    · refine Finset.sum_le_sum fun n hn => pow_le_pow_left' (le_trans ?_ (hMg t ht)) 2
      exact Finset.single_le_sum (f := fun m => gradNorm m 2 fun x => g (t, x))
        (fun _ _ => zero_le) hn
    · refine Finset.sum_le_sum fun n hn => pow_le_pow_left' ?_ 2
      refine Finset.sum_le_sum fun J _ => hMU (List.ofFn J) ?_ t ht
      have hn1 := (Finset.mem_Icc.1 hn).1
      rw [Ne, List.ofFn_eq_nil_iff]
      omega
  · -- continuity in the energy class
    intro t ht
    have hDd : Tendsto (fun s => distDφ (Y s) (Y t)) (𝓝[Icc 0 T] t)
        (𝓝 (∑ _j : Fin 2, 0)) := by
      refine tendsto_finsetSum _ fun j _ => (tendsto_slice hT (hD' j) ht).congr' ?_
      refine eventually_nhdsWithin_of_forall fun s hs => ?_
      beta_reduce
      rw [hY s hs, hY t ht]
    have hGd : Tendsto (fun s => distG (Y s) (Y t)) (𝓝[Icc 0 T] t)
        (𝓝 (0 + ∑ _j : Fin 2, 0)) := by
      refine Tendsto.add ((tendsto_slice hT hg ht).congr' ?_)
        (tendsto_finsetSum _ fun j _ => (tendsto_slice hT (hg.sderiv hT j) ht).congr' ?_)
      · refine eventually_nhdsWithin_of_forall fun s hs => ?_
        beta_reduce
        rw [hY s hs, hY t ht]
        rfl
      · refine eventually_nhdsWithin_of_forall fun s hs => ?_
        beta_reduce
        rw [hY s hs, hY t ht]
    have hAd : Tendsto (fun s => distA (Y s) (Y t)) (𝓝[Icc 0 T] t)
        (𝓝 (∑ _k : Fin 2, 0 + ∑ _j : Fin 2, ∑ _k : Fin 2, 0)) := by
      refine Tendsto.add (tendsto_finsetSum _ fun k _ =>
        (tendsto_slice_four hT (hv k) ht).congr' ?_)
        (tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ =>
          (tendsto_slice hT ((hv k).sderiv hT j) ht).congr' ?_)
      · refine eventually_nhdsWithin_of_forall fun s hs => ?_
        beta_reduce
        rw [hY s hs, hY t ht]
        refine congrArg (fun f => eLpNorm f 4 volume) (funext fun x => ?_)
        simp only [Z, Pot.at, hvdef]
        ring
      · refine eventually_nhdsWithin_of_forall fun s hs => ?_
        beta_reduce
        rw [hY s hs, hY t ht]
        refine congrArg (fun f => eLpNorm f 2 volume) (funext fun x => ?_)
        simp only [Z, hsa s hs j k x, hsa t ht j k x]
        ring
    have hφd : Tendsto (fun s => normL2Linf fun x => (Y s).φ x - (Y t).φ x) (𝓝[Icc 0 T] t)
        (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_slice hT hu ht)
        (Eventually.of_forall fun _ => zero_le) (eventually_nhdsWithin_of_forall fun s hs => ?_)
      rw [hY s hs, hY t ht]
      have e1 : (fun x => (Z s hs).φ x - (Z t ht).φ x) = fun x => u (s, x) - u (t, x) := by
        funext x
        simp only [Z, sl, hudef]
        ring
      rw [e1]
      refine iInf_le_of_le (fun x => u (s, x) - u (t, x)) ?_
      simp
    have hsum := ((hDd.add hGd).add hAd).add hφd
    simp only [Finset.sum_const_zero, add_zero] at hsum
    exact hsum
  · refine boundedHinf_of_eqOn hdiv fun z _ => ?_
    exact dtConn_es a z
  · intro j k
    have hb : Hinf fun x => fderiv ℝ (X₀.a k) x (e j) := by
      have hs : ContDiff ℝ ∞ fun x => fderiv ℝ (X₀.a k) x (e j) :=
        ((hX₀.smooth_a k).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      refine ⟨hs, fun J => ?_⟩
      have h1 := hX₀.gradNorm_a.2 (J ++ [j]).length (by simp) k
      have h2 : eLpNorm (iterD e (J ++ [j]) (X₀.a k)) 2 volume < ⊤ := by
        refine lt_of_le_of_lt ?_ h1
        have h3 := Finset.single_le_sum (f := fun K : Fin (J ++ [j]).length → Fin 2 =>
          eLpNorm (iterD e (List.ofFn K) (X₀.a k)) 2 volume) (fun _ _ => zero_le)
          (Finset.mem_univ (J ++ [j]).get)
        beta_reduce at h3
        rwa [List.ofFn_get] at h3
      rw [iterD_concat] at h2
      exact (memLp_iff_eLpNorm_of_ne_zero (by simp)).2 h2
    have hP := ((hv k).sderiv hT j).add (hinfPath_space (T := T) hb)
    refine boundedHinf_of_eqOn hP fun z hz => ?_
    have e1 : (fun w => dtConn a w (ex k)) = a k := funext fun w => by
      rw [dtConn_ex]
    have hz' := slab_subset_closed T hz
    change fderiv ℝ (fun w => dtConn a w (ex k)) z (ex j) =
      sderiv j (v k) z + fderiv ℝ (X₀.a k) z.2 (e j)
    rw [e1, ← sderiv_eq (hacb k).1 j z hz]
    exact hsa z.1 hz'.1 j k z.2

/-- Smooth affine paths and solutions belong to `𝔖^N` for every `N`. -/
theorem isAffineSolution_of_path {lam T : ℝ} (hT : 0 < T) {X₀ X : FEConfig}
    (hX₀ : IsBackground X₀) {a : Pot} {φ : HPlane → ℂ} (h : IsAffinePath T X₀ a φ)
    (heq : ∀ z ∈ slab T, SolvesCSSDT lam a φ z) (ha : ∀ k, X.a k =ᵐ[volume] fun x => a k (0, x))
    (hφ : X.φ =ᵐ[volume] fun x => φ (0, x)) (N : ℕ) : IsAffineSolution N lam T X₀ X a φ := by
  obtain ⟨hacb, hφcb, -⟩ := h.fields hT hX₀
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hfilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 T] 0 := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hT]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  refine ⟨fun k => ((hacb k).1.mono (slab_subset_closed T)).of_le (by simp),
    (hφcb.1.mono (slab_subset_closed T)).of_le (by simp), heq,
    fun k => ?_, ?_, ?_⟩
  · refine ((tendsto_slice hT (h.a k) h0).mono_left hfilter).congr fun t => ?_
    refine eLpNorm_congr_ae ?_
    filter_upwards [ha k] with x hx
    rw [hx]
    ring
  · refine ((tendsto_slice hT h.φ h0).mono_left hfilter).congr fun t => ?_
    refine eLpNorm_congr_ae ?_
    filter_upwards [hφ] with x hx
    rw [hx]
    ring
  · have hb := fun k => (h.a k).slice_bound hT N
    choose M hM using hb
    obtain ⟨M', hM'⟩ := h.φ.slice_bound hT N
    refine ⟨∑ k, (M k : ℝ≥0∞) + M', ENNReal.add_ne_top.2
      ⟨ENNReal.sum_ne_top.2 fun _ _ => by simp, by simp⟩, fun t ht => ?_⟩
    have htc := Ioo_subset_Icc_self ht
    refine ⟨fun k => ?_, ?_⟩
    · refine ⟨_, weakJet_classical ((h.a k).slice hT t htc).1 N, ?_⟩
      refine le_trans (hM k t htc) (le_trans ?_ le_self_add)
      exact Finset.single_le_sum (f := fun k => (M k : ℝ≥0∞)) (fun _ _ => zero_le)
        (Finset.mem_univ k)
    · exact ⟨_, weakJet_classical (h.φ.slice hT t htc).1 N, (hM' t htc).trans le_add_self⟩

end Magnetic
