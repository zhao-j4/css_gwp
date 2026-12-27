module

public import css_gwp.Paradifferential.HeatParam.Words
public import css_gwp.Picard.LinearEvolution.Energy
import Mathlib.Analysis.Calculus.MeanValue
import css_gwp.Gauge.GaugeTransform.Regular

/-!
# Closure lemma for sequences in `HinfBox`

A sequence in `HinfBox T S` such that the increments of all its derivatives are summable in `L²_x`,
uniformly in `(s, t)`, converges with all derivatives to a member of `HinfBox T S`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

@[expose] public noncomputable section

namespace Magnetic.HeatParam

variable {T S : ℝ}

variable {T S : ℝ}

/-- A uniform limit of derivatives is the derivative of the limit, up to the boundary. -/
theorem hasDerivWithinAt_of_unif {F F' : ℕ → ℝ → ℂ} {g g' : ℝ → ℂ} {I : Set ℝ} (hI : Convex ℝ I)
    (hF : ∀ n, ∀ r ∈ I, HasDerivWithinAt (F n) (F' n r) I r)
    (hg : ∀ r ∈ I, Tendsto (fun n => F n r) atTop (𝓝 (g r)))
    (hg' : TendstoUniformlyOn F' g' atTop I) (hc : ContinuousOn g' I) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt g (g' t) I t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 (hc t ht) _ hε2
  filter_upwards [inter_mem_nhdsWithin I (Metric.ball_mem_nhds t hδ)] with r hr
  have key : ∀ᶠ n in atTop, ‖F n r - F n t - (r - t) • g' t‖ ≤ ε * ‖r - t‖ := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hg' _ hε2] with n hn
    have hJ : Convex ℝ (I ∩ Metric.ball t δ) := hI.inter (convex_ball t δ)
    have hd : ∀ q ∈ I ∩ Metric.ball t δ, HasDerivWithinAt (fun q => F n q - q • g' t)
        (F' n q - g' t) (I ∩ Metric.ball t δ) q := by
      intro q hq
      have h2 : HasDerivAt (fun q : ℝ => q • g' t) ((1 : ℝ) • g' t) q :=
        (hasDerivAt_id q).smul_const (g' t)
      rw [one_smul] at h2
      have h3 : HasDerivWithinAt (F n) (F' n q) (I ∩ Metric.ball t δ) q :=
        (hF n q hq.1).mono inter_subset_left
      exact h3.sub h2.hasDerivWithinAt
    have hb : ∀ q ∈ I ∩ Metric.ball t δ, ‖F' n q - g' t‖ ≤ ε := by
      intro q hq
      have h1 := hn q hq.1
      have h2 := h hq.1 hq.2
      rw [dist_comm, dist_eq_norm] at h1
      rw [dist_eq_norm] at h2
      calc ‖F' n q - g' t‖ = ‖(F' n q - g' q) + (g' q - g' t)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ε / 2 + ε / 2 := (norm_add_le _ _).trans (add_le_add h1.le h2.le)
        _ = ε := add_halves ε
    have := hJ.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
      ⟨ht, Metric.mem_ball_self hδ⟩ hr
    refine le_of_eq_of_le ?_ this
    rw [sub_smul]
    congr 1
    abel
  exact le_of_tendsto (((hg r hr.1).sub (hg t ht)).sub_const _).norm key

/-- The derivative in `x_j` of a member of `HinfBox`, along a line. -/
theorem hasDerivAt_x (hT : 0 < T) (hS : 0 < S) {h : DSpace → ℂ} (hh : HinfBox T S h) {s t : ℝ}
    (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 T) (x : Plane) (j : Fin 2) (r : ℝ) :
    HasDerivAt (fun r : ℝ => h (s, (t, x + r • e j)))
      (dBox T S (xi j) h (s, (t, x + r • e j))) r := by
  have h1 : ContDiff ℝ ∞ fun y : Plane => h (s, (t, y)) := ((hh.slice hT hS).1 s hs t ht).1
  have h2 := ((h1.differentiable (by simp)) (x + r • e j)).hasFDerivAt
  have h3 : HasDerivAt (fun r : ℝ => x + r • e j) (e j) r := by
    simpa using ((hasDerivAt_id r).smul_const (e j)).const_add x
  have h4 := h2.comp_hasDerivAt r h3
  have h5 := congrFun (iterD_slice_bD hT hS hh hs ht [j]) (x + r • e j)
  change fderiv ℝ (fun y : Plane => h (s, (t, y))) (x + r • e j) (e j) =
    dBox T S (xi j) h (s, (t, x + r • e j)) at h5
  rwa [h5] at h4

/-- The derivative in `t` of a member of `HinfBox`, up to the boundary. -/
theorem hasDerivWithinAt_t {h : DSpace → ℂ} (hh : HinfBox T S h) {s t : ℝ} (hs : s ∈ Icc 0 S)
    (ht : t ∈ Icc 0 T) (x : Plane) :
    HasDerivWithinAt (fun r : ℝ => h (s, (r, x))) (dBox T S (some none) h (s, (t, x)))
      (Icc 0 T) t :=
  hasDerivWithinAt_time_box hh.1 hs ht x

/-- The derivative in `s` of a member of `HinfBox`, up to the boundary. -/
theorem hasDerivWithinAt_s {h : DSpace → ℂ} (hh : HinfBox T S h) {s t : ℝ} (hs : s ∈ Icc 0 S)
    (ht : t ∈ Icc 0 T) (x : Plane) :
    HasDerivWithinAt (fun r : ℝ => h (r, (t, x))) (dBox T S none h (s, (t, x)))
      (Icc 0 S) s := by
  have h1 := (differentiableWithinAt_of_hinfBox hh (z := (s, (t, x)))
    ⟨hs, ht, mem_univ x⟩).hasFDerivWithinAt
  have h2 : HasDerivAt (fun r : ℝ => ((r, (t, x)) : DSpace)) (1, 0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s (t, x))
  exact h1.comp_hasDerivWithinAt s h2.hasDerivWithinAt
    fun r hr => show ((r, (t, x)) : DSpace) ∈ dboxClosed T S from ⟨hr, ht, mem_univ x⟩

/-- **Closure lemma.** A sequence in `HinfBox` whose derivatives of every order have summable
increments in `L²_x`, uniformly in `(s, t)`, converges with all derivatives to a member of
`HinfBox`. -/
theorem exists_limit_of_summable (hT : 0 < T) (hS : 0 < S) (v : ℕ → DSpace → ℂ)
    (hv : ∀ n, HinfBox T S (v n))
    (hd : ∀ J : List Idx, ∃ a : ℕ → ℝ, Summable a ∧ ∀ n, ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T,
      nm (bD T S J fun z => v (n + 1) z - v n z) s t ≤ a n) :
    ∃ u : DSpace → ℂ, HinfBox T S u ∧ ∀ J : List Idx, ∀ z ∈ dboxClosed T S,
      Tendsto (fun n => bD T S J (v n) z) atTop (𝓝 (bD T S J u z)) := by
  have hdv : ∀ n, HinfBox T S fun z => v (n + 1) z - v n z := fun n => (hv (n + 1)).sub (hv n)
  -- uniform pointwise bounds of the increments
  have hpt : ∀ J : List Idx, ∃ c : ℕ → ℝ, Summable c ∧ ∀ n, ∀ z ∈ dboxClosed T S,
      dist (bD T S J (v n) z) (bD T S J (v (n + 1)) z) ≤ c n := by
    intro J
    obtain ⟨C, hC0, hC⟩ := LinEvo.exists_norm_le_wsum
    choose a ha hab using hd
    refine ⟨fun n => C * ∑ K ∈ LinEvo.words 2, a (K.map xi ++ J) n,
      (summable_sum fun K _ => ha _).mul_left C, fun n z hz => ?_⟩
    obtain ⟨s, t, x⟩ := z
    obtain ⟨hs, ht, -⟩ := hz
    have hg := hinfBox_bD hT hS (hdv n) J
    have h1 := hC _ ((hg.slice hT hS).1 s hs t ht) x
    have h2 : bD T S J (fun z => v (n + 1) z - v n z) (s, (t, x)) =
        bD T S J (v (n + 1)) (s, (t, x)) - bD T S J (v n) (s, (t, x)) :=
      bD_sub hT hS J (hv (n + 1)) (hv n) ⟨hs, ht, mem_univ x⟩
    rw [h2, ← dist_eq_norm, dist_comm] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun K _ => ?_) hC0)
    unfold LinEvo.nrm
    rw [iterD_slice_bD hT hS hg hs ht K, ← bD_append]
    exact hab _ n s hs t ht
  choose c hc hcb using hpt
  set w : List Idx → DSpace → ℂ := fun J z => limUnder atTop fun n => bD T S J (v n) z with hw
  have hlim : ∀ J, ∀ z ∈ dboxClosed T S,
      Tendsto (fun n => bD T S J (v n) z) atTop (𝓝 (w J z)) := fun J z hz =>
    (cauchySeq_of_dist_le_of_summable _ (fun n => hcb J n z hz) (hc J)).tendsto_limUnder
  have hunif : ∀ J, TendstoUniformlyOn (fun n => bD T S J (v n)) (w J) atTop (dboxClosed T S) := by
    intro J
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(tendsto_sum_nat_add (c J)).eventually (gt_mem_nhds hε)] with n hn z hz
    rw [dist_comm]
    refine lt_of_le_of_lt ?_ hn
    refine (dist_le_tsum_of_dist_le_of_tendsto _ (fun m => hcb J m z hz) (hc J)
      (hlim J z hz) n).trans_eq ?_
    simp only [add_comm n]
  have hcont : ∀ J, ContinuousOn (w J) (dboxClosed T S) := fun J =>
    (hunif J).continuousOn
      (Frequently.of_forall fun n => (hinfBox_bD hT hS (hv n) J).1.continuousOn)
  -- `L²` bounds
  have hL2 : ∀ J, ∃ M : ℝ≥0, ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T,
      eLpNorm (fun x : Plane => w J (s, (t, x))) 2 volume ≤ M := by
    intro J
    obtain ⟨M, hM0, hM⟩ := nm_bound hT hS (hinfBox_bD hT hS (hv 0) J)
    obtain ⟨a, ha, hab⟩ := hd J
    have ha0 : ∀ n, 0 ≤ a n := fun n =>
      (nm_nonneg _ _ _).trans (hab n 0 ⟨le_rfl, hS.le⟩ 0 ⟨le_rfl, hT.le⟩)
    refine ⟨(M + ∑' n, a n).toNNReal, fun s hs t ht => ?_⟩
    have hn : ∀ n, nm (bD T S J (v n)) s t ≤ M + ∑ i ∈ Finset.range n, a i := by
      intro n
      induction n with
      | zero => simpa using hM s hs t ht
      | succ n ih =>
        have heq : EqOn (bD T S J (v (n + 1)))
            (fun z => bD T S J (v n) z + bD T S J (fun z => v (n + 1) z - v n z) z)
            (dboxClosed T S) := by
          intro z hz
          have := bD_sub hT hS J (hv (n + 1)) (hv n) hz
          simp only at this ⊢
          rw [this]
          ring
        rw [nm_congr heq hs ht, Finset.sum_range_succ, ← add_assoc]
        exact (nm_add_le hT hS (hinfBox_bD hT hS (hv n) J) (hinfBox_bD hT hS (hdv n) J)
          hs ht).trans (add_le_add ih (hab n s hs t ht))
    have hn' : ∀ n, eLpNorm (fun x : Plane => bD T S J (v n) (s, (t, x))) 2 volume ≤
        ENNReal.ofReal (M + ∑' n, a n) := by
      intro n
      rw [← ofReal_nm hT hS (hinfBox_bD hT hS (hv n) J) hs ht]
      refine ENNReal.ofReal_le_ofReal ((hn n).trans ?_)
      exact add_le_add le_rfl (ha.sum_le_tsum _ fun i _ => ha0 i)
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun n => (memLp_slice_box hT hS (hinfBox_bD hT hS (hv n) J) hs ht).aestronglyMeasurable)
      (fun x => w J (s, (t, x)))
      ((hcont J).comp_continuous (by fun_prop : Continuous fun x : Plane => ((s, (t, x)) : DSpace))
        fun x => show ((s, (t, x)) : DSpace) ∈ dboxClosed T S from
          ⟨hs, ht, mem_univ x⟩).aestronglyMeasurable
      (Eventually.of_forall fun x => hlim J (s, (t, x)) ⟨hs, ht, mem_univ x⟩)).trans ?_
    exact liminf_le_of_frequently_le' (Frequently.of_forall hn')
  -- derivatives of the limits
  have hx : ∀ J j, ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, ∀ x : Plane,
      HasDerivAt (fun r : ℝ => w J (s, (t, x + r • e j))) (w (xi j :: J) (s, (t, x))) 0 := by
    intro J j s hs t ht x
    have hm : ∀ r : ℝ, ((s, (t, x + r • e j)) : DSpace) ∈ dboxClosed T S :=
      fun r => ⟨hs, ht, mem_univ _⟩
    have hline : Continuous fun r : ℝ => ((s, (t, x + r • e j)) : DSpace) := by fun_prop
    have h := hasDerivWithinAt_of_unif (I := univ)
      (F := fun n r => bD T S J (v n) (s, (t, x + r • e j)))
      (F' := fun n r => bD T S (xi j :: J) (v n) (s, (t, x + r • e j)))
      (g := fun r => w J (s, (t, x + r • e j)))
      (g' := fun r => w (xi j :: J) (s, (t, x + r • e j))) convex_univ
      (fun n r _ => (hasDerivAt_x hT hS (hinfBox_bD hT hS (hv n) J) hs ht x j r).hasDerivWithinAt)
      (fun r _ => hlim J _ (hm r))
      (((hunif (xi j :: J)).comp fun r : ℝ => ((s, (t, x + r • e j)) : DSpace)).mono
        fun r _ => hm r)
      ((hcont (xi j :: J)).comp hline.continuousOn fun r _ => hm r) (mem_univ 0)
    have h' := hasDerivWithinAt_univ.1 h
    rwa [zero_smul, add_zero] at h'
  have ht' : ∀ J, ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, ∀ x : Plane,
      HasDerivWithinAt (fun r : ℝ => w J (s, (r, x))) (w (some none :: J) (s, (t, x)))
        (Icc 0 T) t := by
    intro J s hs t ht x
    have hm : ∀ r ∈ Icc 0 T, ((s, (r, x)) : DSpace) ∈ dboxClosed T S :=
      fun r hr => ⟨hs, hr, mem_univ _⟩
    have hline : Continuous fun r : ℝ => ((s, (r, x)) : DSpace) := by fun_prop
    exact hasDerivWithinAt_of_unif (I := Icc 0 T)
      (F := fun n r => bD T S J (v n) (s, (r, x)))
      (F' := fun n r => bD T S (some none :: J) (v n) (s, (r, x)))
      (g := fun r => w J (s, (r, x)))
      (g' := fun r => w (some none :: J) (s, (r, x))) (convex_Icc 0 T)
      (fun n r hr => hasDerivWithinAt_t (hinfBox_bD hT hS (hv n) J) hs hr x)
      (fun r hr => hlim J _ (hm r hr))
      (((hunif (some none :: J)).comp fun r : ℝ => ((s, (r, x)) : DSpace)).mono hm)
      ((hcont (some none :: J)).comp hline.continuousOn hm) ht
  have hs' : ∀ J, ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, ∀ x : Plane,
      HasDerivWithinAt (fun r : ℝ => w J (r, (t, x))) (w (none :: J) (s, (t, x)))
        (Icc 0 S) s := by
    intro J s hs t ht x
    have hm : ∀ r ∈ Icc 0 S, ((r, (t, x)) : DSpace) ∈ dboxClosed T S :=
      fun r hr => ⟨hr, ht, mem_univ _⟩
    have hline : Continuous fun r : ℝ => ((r, (t, x)) : DSpace) := by fun_prop
    exact hasDerivWithinAt_of_unif (I := Icc 0 S)
      (F := fun n r => bD T S J (v n) (r, (t, x)))
      (F' := fun n r => bD T S (none :: J) (v n) (r, (t, x)))
      (g := fun r => w J (r, (t, x)))
      (g' := fun r => w (none :: J) (r, (t, x))) (convex_Icc 0 S)
      (fun n r hr => hasDerivWithinAt_s (hinfBox_bD hT hS (hv n) J) hr ht x)
      (fun r hr => hlim J _ (hm r hr))
      (((hunif (none :: J)).comp fun r : ℝ => ((r, (t, x)) : DSpace)).mono hm)
      ((hcont (none :: J)).comp hline.continuousOn hm) hs
  have hfam : ∀ g ∈ range w, HinfBox T S g := by
    refine hinfBox_of_family hT hS (range w) ?_ ?_ ?_ ?_ ?_
    · rintro _ ⟨J, rfl⟩
      exact hcont J
    · rintro _ ⟨J, rfl⟩
      obtain ⟨M, hM⟩ := hL2 J
      exact ⟨M, fun s hs t ht => hM s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht)⟩
    · rintro _ ⟨J, rfl⟩ j
      exact ⟨_, ⟨xi j :: J, rfl⟩, hx J j⟩
    · rintro _ ⟨J, rfl⟩
      exact ⟨_, ⟨some none :: J, rfl⟩, ht' J⟩
    · rintro _ ⟨J, rfl⟩
      exact ⟨_, ⟨none :: J, rfl⟩, hs' J⟩
  have hu : HinfBox T S (w []) := hfam _ ⟨[], rfl⟩
  have hid : ∀ J, EqOn (bD T S J (w [])) (w J) (dboxClosed T S) := by
    intro J
    induction J with
    | nil => exact fun _ _ => rfl
    | cons i J ih =>
      refine (dBox_congr i ih).trans ?_
      rintro ⟨s, t, x⟩ ⟨hs, ht, -⟩
      have hwJ : HinfBox T S (w J) := hfam _ ⟨J, rfl⟩
      rcases i with _ | _ | j
      · exact (uniqueDiffOn_Icc hS s hs).eq_deriv _ (hasDerivWithinAt_s hwJ hs ht x)
          (hs' J s hs t ht x)
      · exact (uniqueDiffOn_Icc hT t ht).eq_deriv _ (hasDerivWithinAt_t hwJ hs ht x)
          (ht' J s hs t ht x)
      · have h1 := (hasDerivAt_x hT hS hwJ hs ht x j 0).unique (hx J j s hs t ht x)
        rwa [zero_smul, add_zero] at h1
  refine ⟨w [], hu, fun J z hz => ?_⟩
  rw [hid J hz]
  exact hlim J z hz

end Magnetic.HeatParam

