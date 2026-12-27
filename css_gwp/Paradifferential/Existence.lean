module

public import css_gwp.Paradifferential.Existence.Fields
public import css_gwp.Paradifferential.Config
public import css_gwp.Conservation.Conservation
import css_gwp.Magnetic.Analysis.WeakDeriv.Basic

/-!
# Proposition 5.2: existence of smooth solutions of (dP-CSS)

`exists_smooth_dP` (`prop:dP-exist`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

open DPExistence

/-! ### Germs -/

section Germ

variable {A B : HConn} {φ ψ : HPlane → ℂ} {Ω : Set HPlane}

private lemma eqOn_covD (hΩ : IsOpen Ω) (hA : EqOn A B Ω) (hφ : EqOn φ ψ Ω) (v : HPlane) :
    EqOn (covD A v φ) (covD B v ψ) Ω := by
  intro z hz
  have h := (hφ.eventuallyEq_of_mem (hΩ.mem_nhds hz)).fderiv_eq (𝕜 := ℝ)
  simp only [covD, h, hA hz, hφ hz]

private lemma eqOn_curv (hΩ : IsOpen Ω) (hA : EqOn A B Ω) (v w : HPlane) :
    EqOn (curv A v w) (curv B v w) Ω := by
  intro z hz
  have h : ∀ u : HPlane, fderiv ℝ (fun y => A y u) z = fderiv ℝ (fun y => B y u) z := by
    intro u
    have he : EqOn (fun y => A y u) (fun y => B y u) Ω := fun y hy => by simp only [hA hy]
    exact (he.eventuallyEq_of_mem (hΩ.mem_nhds hz)).fderiv_eq
  simp only [curv, h]

private lemma solvesCSS_congr {lam : ℝ} (hΩ : IsOpen Ω) (hA : EqOn A B Ω) (hφ : EqOn φ ψ Ω)
    {z : HPlane} (hz : z ∈ Ω) (h : SolvesCSS lam B ψ z) : SolvesCSS lam A φ z := by
  have h1 : covLap A ex φ z = covLap B ex ψ z := by
    unfold covLap
    exact Finset.sum_congr rfl fun j _ =>
      eqOn_covD hΩ hA (eqOn_covD hΩ hA hφ (ex j)) (ex j) hz
  have h2 : ∀ k, current A φ (ex k) z = current B ψ (ex k) z := fun k => by
    unfold current
    rw [eqOn_covD hΩ hA hφ (ex k) hz, hφ hz]
  have h3 : ∀ l k, fderiv ℝ (curv A (ex l) (ex k)) z = fderiv ℝ (curv B (ex l) (ex k)) z :=
    fun l k => ((eqOn_curv hΩ hA (ex l) (ex k)).eventuallyEq_of_mem (hΩ.mem_nhds hz)).fderiv_eq
  refine ⟨?_, fun j => ?_⟩
  · rw [eqOn_covD hΩ hA hφ es hz, h1, hφ hz]
    exact h.schrodinger
  · rw [eqOn_curv hΩ hA es (ex j) hz]
    simp only [h2, h3]
    exact h.ampere j

end Germ

/-! ### The theorem -/

private lemma eLpNorm_one_sub_sq (φ : Plane → ℂ) :
    eLpNorm (fun x => 1 - ‖φ x‖ ^ 2) 2 volume =
      2 * eLpNorm (fun x => (1 - ‖φ x‖ ^ 2) / 2) 2 volume := by
  have : (fun x => 1 - ‖φ x‖ ^ 2) = (2 : ℝ) • fun x => (1 - ‖φ x‖ ^ 2) / 2 := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  conv_lhs => rw [this]
  rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (by norm_num)]
  norm_num

/-- The slices of a function of `C^∞([0, S] × [0, T]; H^∞)` have uniformly bounded derivatives. -/
private lemma hinfBox_slice_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hT : 0 < T) (hS : 0 < S) {g : DSpace → F} (hg : HinfBox T S g) (J : List (Fin 2)) :
    ∃ M : ℝ≥0, ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T,
      eLpNorm (iterD e J fun x : Plane => g (s, (t, x))) 2 volume ≤ M :=
  (hg.slice hT hS).2 J

private lemma hinfBox_slice_hinf {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hT : 0 < T) (hS : 0 < S) {g : DSpace → F} (hg : HinfBox T S g) {s t : ℝ}
    (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) : Hinf fun x : Plane => g (s, (t, x)) :=
  (hg.slice hT hS).1 s hs t ht

section Energy

variable {B : HConn} {ψ : HPlane → ℂ}

private lemma conn_apply_e' (a : Fin 2 → Plane → ℝ) (x : Plane) (j : Fin 2) :
    conn a x (e j) = a j x := by
  fin_cases j <;> simp [conn, e, Fin.sum_univ_two]

/-- The potential of the slice at heat-time `s` and time `t`. -/
private noncomputable abbrev sliceConn (W : Fields T S B ψ) (s t : ℝ) : Plane → Plane →L[ℝ] ℝ :=
  conn fun k x => W.a k (s, (t, x))

/-- The covariant derivative on the slices. -/
private lemma dp_covD_slice (W : Fields T S B ψ) {g : DSpace → ℂ} (s t : ℝ) (l : Fin 2) :
    covD (sliceConn W s t) (e l) (fun x => g (s, (t, x))) =
      fun x => spaceD l g (s, (t, x)) -
        Complex.I * (W.a l (s, (t, x)) : ℂ) * g (s, (t, x)) := by
  funext x
  rw [covD, conn_apply_e']
  rfl

/-- The covariant derivatives of `φ` of positive order are in `C^∞([0, S] × [0, T]; H^∞)`. -/
private lemma exists_iterCovD (hT : 0 < T) (hS : 0 < S) (W : Fields T S B ψ) (J : List (Fin 2))
    (hJ : J ≠ []) : ∃ g : DSpace → ℂ, HinfBox T S g ∧ ∀ s t : ℝ, ∀ x : Plane,
      iterCovD (sliceConn W s t) e J (fun x => W.φ (s, (t, x))) x = g (s, (t, x)) := by
  induction J with
  | nil => exact absurd rfl hJ
  | cons j J ih =>
    rcases eq_or_ne J [] with rfl | hJ'
    · refine ⟨_, W.D_hinf j, fun s t x => ?_⟩
      exact congrFun (dp_covD_slice W s t j) x
    obtain ⟨g, hg, hgs⟩ := ih hJ'
    refine ⟨fun p => spaceD j g p - Complex.I * (W.a j p : ℂ) * g p, ?_, fun s t x => ?_⟩
    · refine ((hg.spaceD hT hS j).sub
        (hinfBox_const_mul (hinfBox_ofReal_mul hT hS (W.a_cb j) hg) Complex.I)).congr
        fun p _ => ?_
      ring
    · have he : iterCovD (sliceConn W s t) e J (fun x => W.φ (s, (t, x))) =
          fun x => g (s, (t, x)) := funext (hgs s t)
      change covD (sliceConn W s t) (e j)
        (iterCovD (sliceConn W s t) e J fun x => W.φ (s, (t, x))) x = _
      rw [he]
      exact congrFun (dp_covD_slice W s t j) x

/-- The covariant energies of the slices are uniformly bounded. -/
private lemma covEnergy_bound (hT : 0 < T) (hS : 0 < S) (W : Fields T S B ψ) (N : ℕ) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 S,
      covEnergy N (sliceConn W s t) (fun x => W.φ (s, (t, x))) ≤ M := by
  set G : DSpace → ℝ := fun p => (1 - ‖W.φ p‖ ^ 2) / 2 -
    (spaceD 0 (W.a 1) p - spaceD 1 (W.a 0) p) with hGdef
  have hG : HinfBox T S G := W.charge_hinf.sub ((W.da_hinf 0 1).sub (W.da_hinf 1 0))
  obtain ⟨Mq, hMq⟩ := hinfBox_slice_bound hT hS W.charge_hinf []
  choose MG hMG using fun J => hinfBox_slice_bound hT hS hG J
  have hU : ∀ J : List (Fin 2), ∃ M : ℝ≥0, J ≠ [] → ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 S,
      eLpNorm (iterCovD (sliceConn W s t) e J fun x => W.φ (s, (t, x))) 2 volume ≤ M := by
    intro J
    by_cases hJ : J = []
    · exact ⟨0, fun h => absurd hJ h⟩
    obtain ⟨g, hg, hgs⟩ := exists_iterCovD hT hS W J hJ
    obtain ⟨M, hM⟩ := hinfBox_slice_bound hT hS hg []
    refine ⟨M, fun _ t ht s hs => ?_⟩
    rw [funext (hgs s t)]
    exact hM s hs t ht
  choose MU hMU using hU
  refine ⟨(2 * (Mq : ℝ≥0∞)) ^ 2 +
    ∑ n ∈ Finset.range (N + 1), (∑ J : Fin n → Fin 2, (MG (List.ofFn J) : ℝ≥0∞)) ^ 2 +
    ∑ n ∈ Finset.Icc 1 N, (∑ J : Fin n → Fin 2, (MU (List.ofFn J) : ℝ≥0∞)) ^ 2, ?_,
    fun t ht s hs => ?_⟩
  · refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨?_, ?_⟩, ?_⟩
    · exact ENNReal.pow_ne_top (ENNReal.mul_ne_top (by simp) (by simp))
    · exact ENNReal.sum_ne_top.2 fun _ _ =>
        ENNReal.pow_ne_top (ENNReal.sum_ne_top.2 fun _ _ => by simp)
    · exact ENNReal.sum_ne_top.2 fun _ _ =>
        ENNReal.pow_ne_top (ENNReal.sum_ne_top.2 fun _ _ => by simp)
  have hGe : gaussTension (fun x => W.φ (s, (t, x)))
      (curv (sliceConn W s t) (e 0) (e 1)) = fun x => G (s, (t, x)) := by
    funext x
    have hc : ∀ k : Fin 2, (fun y => sliceConn W s t y (e k)) = fun y => W.a k (s, (t, y)) :=
      fun k => funext fun y => conn_apply_e' _ y k
    simp only [gaussTension, curv, hc]
    rfl
  unfold covEnergy
  refine add_le_add (add_le_add ?_ (Finset.sum_le_sum fun n _ => ?_))
    (Finset.sum_le_sum fun n hn => ?_)
  · rw [eLpNorm_one_sub_sq]
    gcongr
    exact hMq s hs t ht
  · rw [hGe]
    unfold gradNorm
    gcongr with J
    exact hMG _ s hs t ht
  · unfold jetNorm
    gcongr with J
    refine hMU _ (fun h => ?_) t ht s hs
    have h1 := congrArg List.length h
    have h2 := (Finset.mem_Icc.1 hn).1
    rw [List.length_ofFn, List.length_nil] at h1
    omega

private lemma exists_config (hT : 0 < T) (hS : 0 < S) (W : Fields T S B ψ) {s t : ℝ}
    (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) : ∃ X : FEConfig,
      X.a = (fun k x => W.a k (s, (t, x))) ∧ X.φ = (fun x => W.φ (s, (t, x))) ∧
        IsSmoothConfig X := by
  refine exists_smoothConfig (fun k => contDiff_boxSlice (W.a_cb k).1 hs ht)
    (W.a_four s hs t ht) (fun j k => ?_) (contDiff_boxSlice W.φ_smooth hs ht) (fun j => ?_)
    (hinfBox_slice_hinf hT hS W.charge_hinf hs ht)
  · exact hinfBox_slice_hinf hT hS (W.da_hinf j k) hs ht
  · rw [show covD (conn fun k x => W.a k (s, (t, x))) (e j) (fun x => W.φ (s, (t, x))) = _ from
      dp_covD_slice W s t j]
    exact hinfBox_slice_hinf hT hS (W.D_hinf j) hs ht

end Energy

/-- The metric and the bound `𝔈(S)` of the data are preserved along a smooth solution. -/
private lemma memE_of_solution {lam : ℝ} (hlam : 0 ≤ lam) {B : HConn} {ψ : HPlane → ℂ}
    {Y : ℝ → FEConfig} (h : IsSmoothSolution lam T B ψ Y) (h0 : MemE (1 / 2) lam S (Y 0)) :
    ∀ t ∈ Icc 0 T, MemE (1 / 2) lam S (Y t) := by
  intro t ht
  have hG := h.gauss_eq t ht
  have hdG : ∀ j, (Y t).dG j =ᵐ[volume] (Y 0).dG j := by
    intro j
    have h1 : HasWeakDeriv univ (e j) (Y t).G ((Y t).dG j) := (Y t).weak_dG j
    have h2 : HasWeakDeriv univ (e j) (Y 0).G ((Y 0).dG j) := (Y 0).weak_dG j
    have h3 := (h1.congr_ae (ae_restrict_of_ae hG) Filter.EventuallyEq.rfl).ae_unique
      isOpen_univ h2
    rwa [Measure.restrict_univ] at h3
  unfold MemE at h0 ⊢
  rw [energy_conservation hlam h t ht,
    Finset.sum_congr rfl fun j _ => by rw [eLpNorm_congr_ae (hdG j)]]
  exact h0

/-- **Proposition 5.2** (`prop:dP-exist`). A smooth solution `(B, ψ)` of (CSS) on `[0, T] × ℝ²`
whose data belong to `𝔈(S)` is the restriction to `s = 0` of a smooth solution of (dP-CSS) on
`[0, T] × ℝ² × [0, S]`. -/
theorem exists_smooth_dP {lam T S : ℝ} (hlam : 0 ≤ lam) (hT : 0 < T) (hS : 0 < S) {B : HConn}
    {ψ : HPlane → ℂ} {Y : ℝ → FEConfig} (h : IsSmoothSolution lam T B ψ Y)
    (h0 : MemE (1 / 2) lam S (Y 0)) :
    ∃ (A : DConn) (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig), IsSmoothDP lam T S A φ X ∧
      ∀ z ∈ Icc 0 T ×ˢ (univ : Set Plane), A.atS 0 z = B z ∧ φ (0, z) = ψ z := by
  obtain ⟨W⟩ := exists_fields (S := S) hT hS h
  set A : DConn := deturckConn W.at' W.a with hA
  have h0S : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have hinit : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Plane), A.atS 0 z = B z ∧ W.φ (0, z) = ψ z := by
    intro z hz
    refine ⟨?_, W.φ_zero z hz⟩
    have hdec : ∀ v : HPlane, v = v.1 • es + ∑ k, v.2 k • ex k := by
      intro v
      refine Prod.ext ?_ ?_
      · simp [es, ex, Fin.sum_univ_two]
      · ext i
        fin_cases i <;> simp [es, ex, e, Fin.sum_univ_two]
    have hcomp : ∀ v : HPlane, A.atS 0 z v = v.1 * W.at' (0, z) + ∑ k, v.2 k * W.a k (0, z) := by
      intro v
      simp [hA, DConn.atS, deturckConn, Fin.sum_univ_two, mul_comm, add_assoc]
    refine ContinuousLinearMap.ext fun v => ?_
    conv_rhs => rw [hdec v]
    rw [hcomp, map_add, map_sum, map_smul, smul_eq_mul, W.at_zero z hz]
    simp only [map_smul, smul_eq_mul, W.a_zero _ z hz]
  have hcfg : ∀ t ∈ Icc 0 T, ∀ s ∈ Ioc 0 S, ∃ X : FEConfig,
      X.a = (fun k x => W.a k (s, (t, x))) ∧ X.φ = (fun x => W.φ (s, (t, x))) ∧
        IsSmoothConfig X := fun t ht s hs =>
    exists_config hT hS W (Ioc_subset_Icc_self hs) ht
  choose Z hZa hZφ hZs using hcfg
  set X : ℝ → ℝ → FEConfig := fun t s =>
    if hc : t ∈ Icc 0 T ∧ s ∈ Ioc 0 S then Z t hc.1 s hc.2 else Y t with hX
  have hX0 : ∀ t, X t 0 = Y t := fun t => by
    rw [hX]
    exact dite_eq_right fun hc => lt_irrefl 0 hc.2.1
  have hXs : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 S,
      (X t s).a = (fun k x => W.a k (s, (t, x))) ∧ (X t s).φ = (fun x => W.φ (s, (t, x))) ∧
        IsSmoothConfig (X t s) := by
    intro t ht s hs
    rcases hs.1.eq_or_lt with rfl | hs0
    · rw [hX0]
      refine ⟨?_, ?_, h.smooth_slice t ht⟩
      · funext k x
        rw [h.slice_a t ht k]
        exact (W.a_zero k (t, x) ⟨ht, mem_univ x⟩).symm
      · rw [h.slice_φ t ht]
        funext x
        exact (W.φ_zero (t, x) ⟨ht, mem_univ x⟩).symm
    have hc : t ∈ Icc 0 T ∧ s ∈ Ioc 0 S := ⟨ht, hs0, hs.2⟩
    have he : X t s = Z t hc.1 s hc.2 := by
      rw [hX]
      exact dite_eq_left hc
    rw [he]
    exact ⟨hZa _ _ _ _, hZφ _ _ _ _, hZs _ _ _ _⟩
  have hacb : ∀ k, ContDiffOn ℝ ∞ (W.a k) (dboxClosed T S) := fun k => (W.a_cb k).1
  refine ⟨A, W.φ, X, ?_, hinit⟩
  refine
    { smooth_A := contDiffOn_deturckConn hT hS W.at_cb hacb
      smooth_φ := W.φ_smooth
      heat := fun z hz => ⟨?_, ?_⟩
      css := fun z hz => ?_
      slice_a := fun t ht s hs k => ?_
      slice_φ := fun t ht s hs => (hXs t ht s hs).2.1
      smooth_slice := fun t ht s hs => (hXs t ht s hs).2.2
      energy := fun N => ?_
      mem := fun t ht => ?_
      continuous := fun t ht => ?_
      potential_t := ?_
      potential_s := ?_
      potential_x := fun j k => ?_ }
  · rw [hA, deturckConn_scalar hT hS hacb W.φ_smooth hz, W.φ_heat z hz]
    ring
  · exact deturckConn_gauge hT hS W.at_cb hacb hz (W.at_heat z hz) fun k => W.a_heat k z hz
  · have hsub := slab_subset_closed T
    refine solvesCSS_congr (isOpen_slab_path T) (fun w hw => (hinit w (hsub hw)).1)
      (fun w hw => (hinit w (hsub hw)).2) hz (h.eq z hz)
  · rw [(hXs t ht s hs).1]
    funext x
    exact (deturckConn_dx _ k).symm
  · obtain ⟨M, hM, hb⟩ := covEnergy_bound hT hS W N
    refine ⟨M, hM, fun t ht s hs => ?_⟩
    rw [hA, sliceA_deturckConn]
    exact hb t ht s hs
  · rw [hX0]
    exact memE_of_solution hlam h h0 t ht
  · simp only [hX0]
    exact h.continuous t ht
  · have he : (fun z => A z dt) = W.at' := funext fun z => deturckConn_dt z
    rw [he]
    exact W.at_hinf.2
  · have he : (fun z => A z ds) = fun z => spaceD 0 (W.a 0) z + spaceD 1 (W.a 1) z :=
      funext fun z => by rw [hA, deturckConn_ds, Fin.sum_univ_two]
    rw [he]
    exact ((W.da_hinf 0 0).add (W.da_hinf 1 1)).2
  · have he : (fun w => A w (dx k)) = W.a k := funext fun w => deturckConn_dx w k
    rw [he]
    refine (W.da_hinf j k).2.congr_dbox fun z hz => ?_
    exact (spaceD_eq_fderiv (differentiableAt_of_dbox (hacb k) hz) j).symm

end Magnetic
