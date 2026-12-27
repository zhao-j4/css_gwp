module

public import css_gwp.Caloric.GeneralMetric.Approx
import css_gwp.Caloric.GradientSmoothing
import css_gwp.Caloric.Energy
import css_gwp.Caloric.ScalarBounds
import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Magnetic.Covariant.Iterated

/-!
# Covariant derivatives of the smooth approximations of a caloric extension

The norms of `δ𝐃_J` for the approximations `(B + dχ_n, e^{iχ_n} ψ)` converge to those of the general
extensions, in `L^∞_s` and in `L²_{ds/s}`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

namespace CaloricExt

variable {lam S : ℝ}

/-! ### Finiteness -/

private lemma gj_flow (E : CaloricExt lam S) (hlam : 0 < lam) :
    0 < S ∧ IsCaloricFlow S E.Y E.B E.ψ ∧
      eLpNorm E.Y.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) ∧
      ∑ j, eLpNorm (E.Y.Dφ j) 2 volume ≠ ⊤ := by
  obtain ⟨hS, -, hF, hD, -⟩ := E.smoothExt.basic hlam
  exact ⟨hS, E.smoothExt.toFlow, hF, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hD⟩

private lemma gj_smoothing (E : CaloricExt lam S) (hlam : 0 < lam) (m : ℕ) :
    supNorm (Ioo 0 S) (parNorm E.B (-(1 / 2)) (m + 1) 2 E.ψ) ≠ ⊤ ∧
      scaleNorm (Ioo 0 S) 2 (parNorm E.B (-(1 / 2)) (m + 2) 2 E.ψ) ≠ ⊤ := by
  obtain ⟨C, hC⟩ := covD_smoothing m
  obtain ⟨hS, hf, hF, hD⟩ := gj_flow E hlam
  have h := hC S E.Y E.B E.ψ 2 hS hf hF le_rfl
  have e : -((2 : ℝ≥0∞)⁻¹).toReal = (-(1 / 2) : ℝ) := by
    rw [ENNReal.toReal_inv]
    norm_num
  rw [e] at h
  have h' := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hD) h
  exact ENNReal.add_ne_top.1 h'

theorem scaleNorm_parNorm_ne_top (E : CaloricExt lam S) (hlam : 0 < lam) (m : ℕ) :
    scaleNorm (Ioo 0 S) 2 (parNorm E.B (-(1 / 2)) (m + 2) 2 E.ψ) ≠ ⊤ :=
  (gj_smoothing E hlam m).2

private lemma gj_slice (E : CaloricExt lam S) (hlam : 0 < lam) {U : HPlane → ℂ}
    (hU : ∀ T, IsCaloricFlow T E.Y E.B E.ψ → ContinuousOn U (slab T)) {p M : ℝ≥0∞}
    (h : ∀ s ∈ Ioo 0 S, eLpNorm (fun x : Plane => U (s, x)) p volume ≤ M) :
    eLpNorm (fun x : Plane => U (S, x)) p volume ≤ M := by
  obtain ⟨T, hS, hT, hf⟩ := E.approx_exists_flow hlam
  exact eLpNorm_slice_le_of_Ioo hS hT (hU T hf) h

private lemma gj_at {S s γ : ℝ} (hs : 0 < s) (U : Plane → ℂ) (p : ℝ≥0∞) {M : ℝ≥0∞}
    (_hS : 0 < S) (h : ENNReal.ofReal (s ^ γ) * eLpNorm U p volume ≤ M) :
    eLpNorm (fun x => s ^ γ • U x) p volume ≤ M := by
  refine le_trans (le_of_eq ?_) h
  change eLpNorm (s ^ γ • U) p volume = _
  rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (Real.rpow_nonneg hs.le _)]

private lemma gj_fin {γ s : ℝ} (hs : 0 < s) {U : Plane → ℂ} {p M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h : eLpNorm (fun x => s ^ γ • U x) p volume ≤ M) : eLpNorm U p volume ≠ ⊤ := by
  change eLpNorm (s ^ γ • U) p volume ≤ M at h
  rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (Real.rpow_nonneg hs.le _)] at h
  intro htop
  rw [htop, ENNReal.mul_top (by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.rpow_pos_of_pos hs _)] at h
  exact hM (top_le_iff.1 h)

/-- `𝐃_J ψ(S) ∈ L²` for every nonempty word `J`. -/
theorem eLpNorm_word_top_ne (E : CaloricExt lam S) (hlam : 0 < lam) (m : ℕ)
    (J : Fin (m + 1) → Fin 2) :
    eLpNorm (fun x : Plane => iterCovD E.B ex (List.ofFn J) E.ψ (S, x)) 2 volume ≠ ⊤ := by
  have hS := E.approx_pos hlam
  set M := supNorm (Ioo 0 S) (parNorm E.B (-(1 / 2)) (m + 1) 2 E.ψ) with hM
  have hMt : M ≠ ⊤ := (gj_smoothing E hlam m).1
  set γ : ℝ := -(1 / 2) + ((m + 1 : ℕ) : ℝ) / 2 with hγ
  have h := gj_slice E hlam
    (U := fun z => z.1 ^ γ • iterCovD E.B ex (List.ofFn J) E.ψ z)
    (fun T hf => by
      refine (continuousOn_fst.rpow_const fun z hz => Or.inl ?_).smul
        (contDiffOn_iterCovD (isOpen_slab T) hf.ym.smooth hf.smooth ex _).continuousOn
      exact ((mem_slab.1 hz).1).ne')
    (p := 2) (M := M) (fun s hs => by
      refine gj_at (S := S) hs.1 _ _ hS (le_trans ?_ (le_supNorm hs))
      unfold parNorm
      rw [← hγ]
      exact mul_le_mul_right (Finset.single_le_sum
        (f := fun J : Fin (m + 1) → Fin 2 =>
          eLpNorm (fun x : Plane => iterCovD E.B ex (List.ofFn J) E.ψ (s, x)) 2 volume)
        (fun _ _ => zero_le) (Finset.mem_univ J)) _)
  exact gj_fin hS hMt h

/-- `ψ(S) ∈ L^∞`. -/
theorem eLpNorm_scalar_top_ne (E : CaloricExt lam S) (hlam : 0 < lam) :
    eLpNorm (fun x : Plane => E.ψ (S, x)) ⊤ volume ≠ ⊤ := by
  have hS := E.approx_pos hlam
  obtain ⟨C, hC⟩ := scalar_weighted_Linfty (lam := lam) (γ := 1 / 8) hlam (by norm_num)
  have h1 := hC (1 / 2) S E.Y E.B E.ψ le_rfl hS E.smoothExt.mem E.smoothExt.toFlow
  have h := gj_slice E hlam (U := fun z => z.1 ^ (1 / 8 : ℝ) • E.ψ z)
    (fun T hf => (continuousOn_fst.rpow_const fun z _ => Or.inr (by norm_num)).smul
      hf.smooth.continuousOn)
    (p := ⊤) (M := C * ENNReal.ofReal (S ^ ((1 / 8 : ℝ) - 1 / 2))) (fun s hs =>
      gj_at (S := S) hs.1 _ _ hS (le_trans (le_supNorm (I := Ioo 0 S) (g := fun s =>
        ENNReal.ofReal (s ^ (1 / 8 : ℝ)) * eLpNorm (fun x : Plane => E.ψ (s, x)) ⊤ volume) hs) h1))
  exact gj_fin hS (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) h

theorem supNorm_parNorm_ne_top (E : CaloricExt lam S) (hlam : 0 < lam) (m : ℕ) :
    supNorm (Ioc 0 S) (parNorm E.B (-(1 / 2)) (m + 1) 2 E.ψ) ≠ ⊤ := by
  have hS := E.approx_pos hlam
  have h1 : supNorm (Ioc 0 S) (parNorm E.B (-(1 / 2)) (m + 1) 2 E.ψ) ≤
      supNorm (Ioo 0 S) (parNorm E.B (-(1 / 2)) (m + 1) 2 E.ψ) +
        parNorm E.B (-(1 / 2)) (m + 1) 2 E.ψ S := by
    refine supNorm_le fun s hs => ?_
    rcases hs.2.lt_or_eq with h | h
    · exact (le_supNorm (I := Ioo 0 S) (g := parNorm E.B (-(1 / 2)) (m + 1) 2 E.ψ) (s := s) ⟨hs.1, h⟩).trans
        le_self_add
    · rw [h]
      exact le_add_self
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(gj_smoothing E hlam m).1, ?_⟩) h1
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.sum_ne_top.2 fun J _ => E.eLpNorm_word_top_ne hlam m J)

/-- `𝐃_J ψ(s) ∈ L²` for every nonempty word `J` and `s ∈ (0, S]`. -/
theorem eLpNorm_word_ne_top (E : CaloricExt lam S) (hlam : 0 < lam) (m : ℕ)
    (J : Fin (m + 1) → Fin 2) {s : ℝ} (hs : s ∈ Ioc 0 S) :
    eLpNorm (fun x : Plane => iterCovD E.B ex (List.ofFn J) E.ψ (s, x)) 2 volume ≠ ⊤ := by
  have h := ne_top_of_le_ne_top (E.supNorm_parNorm_ne_top hlam m)
    (le_supNorm (I := Ioc 0 S) (g := parNorm E.B (-(1 / 2)) (m + 1) 2 E.ψ) hs)
  intro htop
  refine h ?_
  unfold parNorm
  rw [ENNReal.sum_eq_top.2 ⟨J, Finset.mem_univ J, htop⟩, ENNReal.mul_top]
  rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact Real.rpow_pos_of_pos hs.1 _

/-! ### One heat-time -/

private lemma gj_word (E : CaloricExt lam S) {T s : ℝ} (hf : IsCaloricFlow T E.Y E.B E.ψ)
    (hs : s ∈ Ioo 0 T) (J : List (Fin 2)) (p : ℝ≥0∞) (n : ℕ) :
    eLpNorm (fun x : Plane => iterCovD (E.approxB n) ex J (E.approxψ n) (s, x) - E.jet J s x)
        p volume ≤
      E.g.err n * eLpNorm (fun x : Plane => iterCovD E.B ex J E.ψ (s, x)) p volume := by
  have hc : Continuous fun x : Plane => iterCovD E.B ex J E.ψ (s, x) :=
    continuous_slice_of_continuousOn_slab
      (contDiffOn_iterCovD (isOpen_slab T) hf.ym.smooth hf.smooth ex J).continuousOn hs
  refine le_trans (le_of_eq (congrArg (fun k => eLpNorm k p volume) (funext fun x => ?_)))
    (E.g.eLpNorm_cphase_sub_le n hc.aestronglyMeasurable p)
  have h := iterCovD_gaugeA (E.g.isSmoothGauge_moll n).smooth hf.ym.smooth hf.smooth J
    (x := (s, x)) (mem_slab.2 hs)
  rw [approxB, approxψ, h]
  rfl

/-- The difference of the jets for the `n`-th approximations is close to that of the general
extensions. -/
theorem jetDiff_approx_le (E E' : CaloricExt lam S) {T T' s : ℝ}
    (hf : IsCaloricFlow T E.Y E.B E.ψ) (hf' : IsCaloricFlow T' E'.Y E'.B E'.ψ)
    (hs : s ∈ Ioo 0 T) (hs' : s ∈ Ioo 0 T') (m : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) :
    Magnetic.jetDiff (E.approxB n) (E'.approxB n) m p (E.approxψ n) (E'.approxψ n) s ≤
        E.jetDiff E' m p s + (E.g.err n * (∑ J : Fin m → Fin 2,
          eLpNorm (fun x : Plane => iterCovD E.B ex (List.ofFn J) E.ψ (s, x)) p volume) +
          E'.g.err n * ∑ J : Fin m → Fin 2,
            eLpNorm (fun x : Plane => iterCovD E'.B ex (List.ofFn J) E'.ψ (s, x)) p volume) ∧
      E.jetDiff E' m p s ≤
        Magnetic.jetDiff (E.approxB n) (E'.approxB n) m p (E.approxψ n) (E'.approxψ n) s +
          (E.g.err n * (∑ J : Fin m → Fin 2,
          eLpNorm (fun x : Plane => iterCovD E.B ex (List.ofFn J) E.ψ (s, x)) p volume) +
          E'.g.err n * ∑ J : Fin m → Fin 2,
            eLpNorm (fun x : Plane => iterCovD E'.B ex (List.ofFn J) E'.ψ (s, x)) p volume) := by
  unfold Magnetic.jetDiff CaloricExt.jetDiff
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine ⟨Finset.sum_le_sum fun J _ => ?_, Finset.sum_le_sum fun J _ => ?_⟩
  all_goals
    have h1 := gj_word E hf hs (List.ofFn J) p n
    have h2 := gj_word E' hf' hs' (List.ofFn J) p n
    set a := fun x : Plane => E.jet (List.ofFn J) s x
    set a' := fun x : Plane => E'.jet (List.ofFn J) s x
    set b := fun x : Plane => iterCovD (E.approxB n) ex (List.ofFn J) (E.approxψ n) (s, x)
    set b' := fun x : Plane => iterCovD (E'.approxB n) ex (List.ofFn J) (E'.approxψ n) (s, x)
    change eLpNorm (b - a) p volume ≤ _ at h1
    change eLpNorm (b' - a') p volume ≤ _ at h2
  · change eLpNorm (b - b') p volume ≤ eLpNorm (a - a') p volume + _
    have e : b - b' = (a - a') + ((b - a) - (b' - a')) := by abel
    rw [e]
    exact (eLpNorm_add_le hp).trans
      (add_le_add le_rfl ((eLpNorm_sub_le hp).trans (add_le_add h1 h2)))
  · change eLpNorm (a - a') p volume ≤ eLpNorm (b - b') p volume + _
    have e : a - a' = (b - b') - ((b - a) - (b' - a')) := by abel
    rw [e]
    exact (eLpNorm_sub_le hp).trans
      (add_le_add le_rfl ((eLpNorm_sub_le hp).trans (add_le_add h1 h2)))

private lemma gj_par (E E' : CaloricExt lam S) {T T' s : ℝ}
    (hf : IsCaloricFlow T E.Y E.B E.ψ) (hf' : IsCaloricFlow T' E'.Y E'.B E'.ψ)
    (hs : s ∈ Ioo 0 T) (hs' : s ∈ Ioo 0 T') (α : ℝ) (m : ℕ) (n : ℕ) :
    parNormDiff (E.approxB n) (E'.approxB n) α m 2 (E.approxψ n) (E'.approxψ n) s ≤
        E.parDiff E' α m 2 s + (E.g.err n * parNorm E.B α m 2 E.ψ s +
          E'.g.err n * parNorm E'.B α m 2 E'.ψ s) ∧
      E.parDiff E' α m 2 s ≤
        parNormDiff (E.approxB n) (E'.approxB n) α m 2 (E.approxψ n) (E'.approxψ n) s +
          (E.g.err n * parNorm E.B α m 2 E.ψ s + E'.g.err n * parNorm E'.B α m 2 E'.ψ s) := by
  have h := jetDiff_approx_le E E' hf hf' hs hs' m (p := 2) one_le_two n
  unfold parNormDiff CaloricExt.parDiff parNorm
  simp only [← mul_assoc]
  simp only [mul_comm (E.g.err n), mul_comm (E'.g.err n), mul_assoc, ← mul_add]
  refine ⟨mul_le_mul_right (h.1.trans_eq ?_) _, mul_le_mul_right (h.2.trans_eq ?_) _⟩ <;>
    simp only [Magnetic.jetDiff, mul_comm (E.g.err n), mul_comm (E'.g.err n)]

/-! ### Norms in heat-time -/

/-- Convergence of `sup_s ‖δ(s^{1/2}𝐃)^{(m+1)} φ(s)‖`. -/
theorem near_supNorm_parDiff (E E' : CaloricExt lam S) (hlam : 0 < lam) (m : ℕ) :
    Near (supNorm (Ioc 0 S) (E.parDiff E' (-(1 / 2)) (m + 1) 2)) fun n =>
      supNorm (Ioc 0 S) (parNormDiff (E.approxB n) (E'.approxB n) (-(1 / 2)) (m + 1) 2
        (E.approxψ n) (E'.approxψ n)) := by
  obtain ⟨T, -, hT, hf⟩ := E.approx_exists_flow hlam
  obtain ⟨T', -, hT', hf'⟩ := E'.approx_exists_flow hlam
  set M := supNorm (Ioc 0 S) (parNorm E.B (-(1 / 2)) (m + 1) 2 E.ψ) with hM
  set M' := supNorm (Ioc 0 S) (parNorm E'.B (-(1 / 2)) (m + 1) 2 E'.ψ) with hM'
  have hMt : M ≠ ⊤ := E.supNorm_parNorm_ne_top hlam m
  have hM't : M' ≠ ⊤ := E'.supNorm_parNorm_ne_top hlam m
  have ht : Tendsto (fun n => E.g.err n * M + E'.g.err n * M') atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.mul_const (b := M) E.g.tendsto_err (Or.inr hMt)
    have h2 := ENNReal.Tendsto.mul_const (b := M') E'.g.tendsto_err (Or.inr hM't)
    rw [zero_mul] at h1 h2
    simpa using h1.add h2
  refine ⟨_, ht, fun n => ⟨supNorm_le fun s hs => ?_, supNorm_le fun s hs => ?_⟩⟩
  all_goals
    have h := gj_par E E' hf hf' (s := s) ⟨hs.1, hs.2.trans_lt hT⟩ ⟨hs.1, hs.2.trans_lt hT'⟩
      (-(1 / 2)) (m + 1) n
    have he : E.g.err n * parNorm E.B (-(1 / 2)) (m + 1) 2 E.ψ s +
        E'.g.err n * parNorm E'.B (-(1 / 2)) (m + 1) 2 E'.ψ s ≤
          E.g.err n * M + E'.g.err n * M' :=
      add_le_add (mul_le_mul_right (le_supNorm hs) _) (mul_le_mul_right (le_supNorm hs) _)
  · exact h.1.trans (add_le_add (le_supNorm hs) he)
  · exact h.2.trans (add_le_add (le_supNorm (g := parNormDiff (E.approxB n) (E'.approxB n)
      (-(1 / 2)) (m + 1) 2 (E.approxψ n) (E'.approxψ n)) hs) he)

/-- Convergence of `‖s^α δ(s^{1/2}𝐃)^{(k)} φ‖_{L²_{ds/s}(I) L²_x}`, provided the corresponding norms
of the two smooth representatives are finite. -/
theorem near_scaleNorm_parDiff_of (E E' : CaloricExt lam S) (hlam : 0 < lam) (α : ℝ) (k : ℕ)
    {I : Set ℝ} (hI : MeasurableSet I) (hIS : I ⊆ Ioo 0 S)
    (hNf : ∀ F : CaloricExt lam S, scaleNorm I 2 (parNorm F.B α k 2 F.ψ) ≠ ⊤)
    (hfin : ∀ F : CaloricExt lam S, ∀ s ∈ I, parNorm F.B α k 2 F.ψ s ≠ ⊤) :
    Near (scaleNorm I 2 (E.parDiff E' α k 2)) fun n =>
      scaleNorm I 2 (parNormDiff (E.approxB n) (E'.approxB n) α k 2
        (E.approxψ n) (E'.approxψ n)) := by
  obtain ⟨T, -, hT, hf⟩ := E.approx_exists_flow hlam
  obtain ⟨T', -, hT', hf'⟩ := E'.approx_exists_flow hlam
  set P := parNorm E.B α k 2 E.ψ with hP
  set P' := parNorm E'.B α k 2 E'.ψ with hP'
  set Q := fun n => parNormDiff (E.approxB n) (E'.approxB n) α k 2
    (E.approxψ n) (E'.approxψ n) with hQ
  set D := E.parDiff E' α k 2 with hD
  have hpt : ∀ s ∈ I, ∀ n,
      Q n s ≤ D s + (E.g.err n * P s + E'.g.err n * P' s) ∧
        D s ≤ Q n s + (E.g.err n * P s + E'.g.err n * P' s) := fun s hs n =>
    gj_par E E' hf hf' ⟨(hIS hs).1, (hIS hs).2.trans hT⟩ ⟨(hIS hs).1, (hIS hs).2.trans hT'⟩ _ _ n
  have hfS := hf.mono hT.le
  have hf'S := hf'.mono hT'.le
  have hPm : AEMeasurable P (volume.restrict I) :=
    (aemeasurable_parNorm hfS.ym.smooth hfS.smooth _ _ _).mono_set hIS
  have hP'm : AEMeasurable P' (volume.restrict I) :=
    (aemeasurable_parNorm hf'S.ym.smooth hf'S.smooth _ _ _).mono_set hIS
  have hQm : ∀ n, AEMeasurable (Q n) (volume.restrict I) := fun n => by
    have h1 := (E.isSmoothExt_approx hlam n).toFlow
    have h2 := (E'.isSmoothExt_approx hlam n).toFlow
    exact (aemeasurable_parNormDiff h1.ym.smooth h2.ym.smooth h1.smooth h2.smooth _ _ _).mono_set hIS
  have hDm : AEMeasurable D (volume.restrict I) := by
    refine aemeasurable_of_tendsto_metrizable_ae atTop hQm
      (ae_restrict_of_forall_mem hI fun s hs => ?_)
    have h1 := ENNReal.Tendsto.mul_const (b := P s) E.g.tendsto_err
      (Or.inr (hfin E s hs))
    have h2 := ENNReal.Tendsto.mul_const (b := P' s) E'.g.tendsto_err
      (Or.inr (hfin E' s hs))
    rw [zero_mul] at h1 h2
    have h3 : Tendsto (fun n => E.g.err n * P s + E'.g.err n * P' s) atTop (𝓝 0) := by
      simpa using h1.add h2
    have hDt : D s ≠ ⊤ := by
      refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
      refine ENNReal.sum_ne_top.2 fun J _ => ?_
      have hw : ∀ (F : CaloricExt lam S), parNorm F.B α k 2 F.ψ s ≠ ⊤ →
          eLpNorm (fun x => F.jet (List.ofFn J) s x) 2 volume ≠ ⊤ := by
        intro F hF
        obtain ⟨TF, -, hTF, hfF⟩ := F.approx_exists_flow hlam
        have hc : Continuous fun x : Plane => iterCovD F.B ex (List.ofFn J) F.ψ (s, x) :=
          continuous_slice_of_continuousOn_slab
            (contDiffOn_iterCovD (isOpen_slab TF) hfF.ym.smooth hfF.smooth ex _).continuousOn
            ⟨(hIS hs).1, (hIS hs).2.trans hTF⟩
        change eLpNorm (fun x => F.g.phase x * iterCovD F.B ex (List.ofFn J) F.ψ (s, x))
          2 volume ≠ ⊤
        rw [F.g.eLpNorm_phase_mul hc.aestronglyMeasurable]
        intro htop
        refine hF (top_le_iff.1 ?_)
        unfold parNorm
        rw [ENNReal.sum_eq_top.2 ⟨J, Finset.mem_univ J, htop⟩, ENNReal.mul_top]
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact Real.rpow_pos_of_pos (hIS hs).1 _
      exact ne_top_of_le_ne_top
        (ENNReal.add_ne_top.2 ⟨hw E (hfin E s hs), hw E' (hfin E' s hs)⟩)
        (eLpNorm_sub_le one_le_two)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => D s -
      (E.g.err n * P s + E'.g.err n * P' s)) (h := fun n => D s +
      (E.g.err n * P s + E'.g.err n * P' s)) ?_ ?_
      (fun n => tsub_le_iff_right.2 (hpt s hs n).2) (fun n => (hpt s hs n).1)
    · simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := D s)) h3 (Or.inl hDt)
    · simpa using (tendsto_const_nhds (x := D s)).add h3
  set N := scaleNorm I 2 P with hN
  set N' := scaleNorm I 2 P' with hN'
  have hNt : N ≠ ⊤ := hNf E
  have hN't : N' ≠ ⊤ := hNf E'
  have ht : Tendsto (fun n => E.g.err n * N + E'.g.err n * N') atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.mul_const (b := N) E.g.tendsto_err (Or.inr hNt)
    have h2 := ENNReal.Tendsto.mul_const (b := N') E'.g.tendsto_err (Or.inr hN't)
    rw [zero_mul] at h1 h2
    simpa using h1.add h2
  have key : ∀ (F G : ℝ → ℝ≥0∞) (n : ℕ), AEMeasurable F (volume.restrict I) →
      (∀ s ∈ I, F s ≤ G s + (E.g.err n * P s + E'.g.err n * P' s)) →
      scaleNorm I 2 F ≤ scaleNorm I 2 G + (E.g.err n * N + E'.g.err n * N') := by
    intro F G n hF h
    have hc : ∀ (F : CaloricExt lam S), ((F.g.err n).toNNReal : ℝ≥0∞) = F.g.err n :=
      fun F => ENNReal.coe_toNNReal (F.g.err_ne_top n)
    refine (scaleNorm_mono (g := fun s => G s + (E.g.err n * P s + E'.g.err n * P' s))
      hI hF h).trans ?_
    refine (scaleNorm_add_le one_le_two _ _).trans (add_le_add le_rfl ?_)
    refine (scaleNorm_add_le one_le_two _ _).trans (add_le_add ?_ ?_)
    · have h := scaleNorm_const_mul_le (q := 2) (E.g.err n).toNNReal hPm
      rwa [hc E] at h
    · have h := scaleNorm_const_mul_le (q := 2) (E'.g.err n).toNNReal hP'm
      rwa [hc E'] at h
  exact ⟨_, ht, fun n => ⟨key _ _ n (hQm n) fun s hs => (hpt s hs n).1,
    key _ _ n hDm fun s hs => (hpt s hs n).2⟩⟩

/-- Convergence of `‖δ(s^{1/2}𝐃)^{(m+2)} φ‖_{L²_{ds/s} L²_x}`. -/
theorem near_scaleNorm_parDiff (E E' : CaloricExt lam S) (hlam : 0 < lam) (m : ℕ) :
    Near (scaleNorm (Ioo 0 S) 2 (E.parDiff E' (-(1 / 2)) (m + 2) 2)) fun n =>
      scaleNorm (Ioo 0 S) 2 (parNormDiff (E.approxB n) (E'.approxB n) (-(1 / 2)) (m + 2) 2
        (E.approxψ n) (E'.approxψ n)) :=
  near_scaleNorm_parDiff_of E E' hlam _ _ measurableSet_Ioo Subset.rfl
    (fun F => F.scaleNorm_parNorm_ne_top hlam m)
    (fun F _ hs => ne_top_of_le_ne_top (F.supNorm_parNorm_ne_top hlam (m + 1))
      (le_supNorm (I := Ioc 0 S) (g := parNorm F.B (-(1 / 2)) (m + 2) 2 F.ψ)
        ⟨hs.1, hs.2.le⟩))

/-- Convergence of `‖δ𝐃^{(m+1)} φ(s)‖_{L²}`, `s ∈ (0, S]`. -/
theorem near_jetDiff_at (E E' : CaloricExt lam S) (hlam : 0 < lam) (m : ℕ) {s : ℝ}
    (hs : s ∈ Ioc 0 S) :
    Near (E.jetDiff E' (m + 1) 2 s) fun n =>
      Magnetic.jetDiff (E.approxB n) (E'.approxB n) (m + 1) 2 (E.approxψ n) (E'.approxψ n) s := by
  obtain ⟨T, -, hT, hf⟩ := E.approx_exists_flow hlam
  obtain ⟨T', -, hT', hf'⟩ := E'.approx_exists_flow hlam
  have ht : ∀ (F : CaloricExt lam S), Tendsto (fun n => F.g.err n * ∑ J : Fin (m + 1) → Fin 2,
      eLpNorm (fun x : Plane => iterCovD F.B ex (List.ofFn J) F.ψ (s, x)) 2 volume)
      atTop (𝓝 0) := by
    intro F
    have h := ENNReal.Tendsto.mul_const (b := ∑ J : Fin (m + 1) → Fin 2,
      eLpNorm (fun x : Plane => iterCovD F.B ex (List.ofFn J) F.ψ (s, x)) 2 volume)
      F.g.tendsto_err (Or.inr (ENNReal.sum_ne_top.2 fun J _ => F.eLpNorm_word_ne_top hlam m J hs))
    rwa [zero_mul] at h
  have h0 := (ht E).add (ht E')
  rw [add_zero] at h0
  exact ⟨_, h0, fun n => jetDiff_approx_le E E' hf hf' ⟨hs.1, hs.2.trans_lt hT⟩
    ⟨hs.1, hs.2.trans_lt hT'⟩ (m + 1)
    one_le_two n⟩

/-- Convergence of `‖δ𝐃^{(m+1)} φ(S)‖_{L²}`. -/
theorem near_jetDiff (E E' : CaloricExt lam S) (hlam : 0 < lam) (m : ℕ) :
    Near (E.jetDiff E' (m + 1) 2 S) fun n =>
      Magnetic.jetDiff (E.approxB n) (E'.approxB n) (m + 1) 2 (E.approxψ n) (E'.approxψ n) S :=
  near_jetDiff_at E E' hlam m ⟨E.approx_pos hlam, le_rfl⟩

/-- Convergence of `‖δφ(S)‖_{L^∞}`. -/
theorem near_scalarDiff (E E' : CaloricExt lam S) (hlam : 0 < lam) :
    Near (eLpNorm (fun x => E.scalar S x - E'.scalar S x) ⊤ volume) fun n =>
      eLpNorm (fun x : Plane => E.approxψ n (S, x) - E'.approxψ n (S, x)) ⊤ volume := by
  have ht : ∀ (F : CaloricExt lam S), Tendsto (fun n =>
      eLpNorm ((fun x : Plane => F.approxψ n (S, x)) - F.scalar S) ⊤ volume) atTop (𝓝 0) := by
    intro F
    obtain ⟨T, hS, hT, hf⟩ := F.approx_exists_flow hlam
    have hc : Continuous fun x : Plane => F.ψ (S, x) :=
      continuous_slice_of_continuousOn_slab hf.smooth.continuousOn ⟨hS, hT⟩
    have h := ENNReal.Tendsto.mul_const (b := eLpNorm (fun x : Plane => F.ψ (S, x)) ⊤ volume)
      F.g.tendsto_err (Or.inr (F.eLpNorm_scalar_top_ne hlam))
    rw [zero_mul] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => F.g.eLpNorm_cphase_sub_le n hc.aestronglyMeasurable ⊤
  exact near_eLpNorm_sub le_top (ht E) (ht E') EventuallyEq.rfl EventuallyEq.rfl

end CaloricExt

end Magnetic
