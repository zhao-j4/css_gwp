module

public import css_gwp.Gauge.Defs
public import css_gwp.Tension.Main.Differences
public import css_gwp.Picard.Path.Slices
import css_gwp.Tension.Main.FieldBounds
import css_gwp.Tension.TimeRegularity.Basic
import css_gwp.Tension.TimeRegularity.Elec
import css_gwp.Tension.Slice.Data
import css_gwp.Paradifferential.Box.Slices
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Tension.Main.Slices
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Differences of the magnetic potential at `s = S`: common facts

Facts about a single smooth solution of (dP-CSS) in caloric-temporal gauge used in the proof of
Proposition 7.6: uniform `L²` bounds for the electric field, the identity `∂_t A_k(S) = F_{tk}(S)`,
and the elementary inequalities for the right-hand sides.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic.GaugeDiff

variable {lam T S : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}

/-- The weighted derivatives of the electric field of one solution are bounded in `L²_x`, uniformly
in the time, for heat-times in `(0, S]`. -/
theorem exists_gradNorm_elec_le (hlam : 0 < lam) (hS : 0 < S)
    (h : IsSmoothDP lam T S A φ X) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ t ∈ Ioo 0 T, ∀ r ∈ Icc s S, ∀ j,
      gradNorm n 2 (fun x => A.elec t r j x) ≤ M := by
  rcases le_or_gt T 0 with hT | hT
  · exact ⟨0, ENNReal.zero_ne_top, fun t ht => absurd (ht.1.trans ht.2) hT.not_gt⟩
  obtain ⟨C, hC⟩ := elec_Lp hlam n
  obtain ⟨B0, -, hφ⟩ := h.exists_norm_boxDs_le hS []
  obtain ⟨M1, hM1, hD⟩ := h.exists_jetNorm_le 1
  set R : ℝ≥0∞ := C * (ENNReal.ofReal B0 * (∑ _j : Fin 2, M1) + ENNReal.ofReal S⁻¹) with hR
  have hRtop : R ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.2 fun _ _ => hM1),
        ENNReal.ofReal_ne_top⟩)
  have hw : 0 < s ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hs _
  refine ⟨R / ENNReal.ofReal (s ^ ((n : ℝ) / 2)),
    ENNReal.div_ne_top hRtop (ENNReal.ofReal_pos.2 hw).ne', fun t ht r hr j => ?_⟩
  have hr' : r ∈ Ioc 0 S := ⟨hs.trans_le hr.1, hr.2⟩
  have ht' := Ioo_subset_Icc_self ht
  have key := hC T S A φ X t r 2 hS h ht hr' le_rfl
  have hexp : (1 : ℝ) / 2 - ((2 : ℝ≥0∞)⁻¹).toReal + (n : ℝ) / 2 = (n : ℝ) / 2 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; ring
  rw [hexp] at key
  have h1 : eLpNorm (dslice φ t r) ⊤ volume ≤ ENNReal.ofReal B0 := by
    rw [eLpNorm_exponent_top
      (h.contDiff_dslice ⟨hr'.1.le, hr.2⟩ ht').continuous.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x => ?_)
    exact hφ r ⟨hr'.1.le, hr.2⟩ t ht x
  have h2 : ∀ j, eLpNorm ((X t 0).Dφ j) 2 volume ≤ M1 := by
    intro j
    have h0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
    have h3 := (hD t ht' 0 h0).2 1 (by simp)
    have h4 := (Finset.single_le_sum (f := fun J : Fin 1 → Fin 2 =>
      eLpNorm (iterCovD (A.slice t 0) e (List.ofFn J) (dslice φ t 0)) 2 volume)
      (a := fun _ => j) (fun _ _ => zero_le) (Finset.mem_univ fun _ => j)).trans h3
    rw [iterCovD_slice_eq hT hS h.smooth_A h.smooth_φ h0 ht] at h4
    refine le_of_eq_of_le (eLpNorm_congr_ae ?_) h4
    exact (h.data_ae hS ht').1 j
  have h5 : ENNReal.ofReal (s ^ ((n : ℝ) / 2)) * gradNorm n 2 (fun x => A.elec t r j x) ≤ R := by
    refine le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) ?_) (key.trans ?_)
    · exact Real.rpow_le_rpow hs.le hr.1 (by positivity)
    · exact Finset.single_le_sum (f := fun j => gradNorm n 2 (A.elec t r j))
        (fun _ _ => zero_le) (Finset.mem_univ j)
    · exact mul_le_mul_right (add_le_add (mul_le_mul' h1
        (Finset.sum_le_sum fun j _ => h2 j)) le_rfl) _
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hw).ne')
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h5

/-- The slices of the electric field are smooth. -/
theorem contDiff_elec (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S) {t r : ℝ}
    (ht : t ∈ Ioo 0 T) (hr : r ∈ Icc 0 S) (j : Fin 2) :
    ContDiff ℝ ∞ fun x : Plane => A.elec t r j x := by
  have he : (fun x : Plane => A.elec t r j x) = fun x => elecBox T S A j (r, (t, x)) :=
    funext fun x => h.elec_eq hr ht j x
  rw [he]
  exact contDiff_slice_box (h.smooth_elecBox hT hS j) hr (Ioo_subset_Icc_self ht)

/-- The path `(t, x) ↦ A_k(t, x, S)`. -/
@[expose] noncomputable def topPath (S : ℝ) (A : DConn) (k : Fin 2) (w : HPlane) : ℝ :=
  A (S, w) (dx k)

/-- The path `(t, x) ↦ ∂_j A_k(t, x, S)`. -/
@[expose] noncomputable def topD (T S : ℝ) (A : DConn) (j k : Fin 2) (w : HPlane) : ℝ :=
  dConn T S A j k (S, w)

/-- The path `A_k(S)` is smooth on the closed slab. -/
theorem smooth_topPath (h : IsSmoothDP lam T S A φ X) (hS : 0 < S) (k : Fin 2) :
    ContDiffOn ℝ ∞ (topPath S A k) (Icc 0 T ×ˢ univ) :=
  (h.smooth_connX k).comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun _ hw => ⟨⟨hS.le, le_rfl⟩, hw⟩

/-- `∂_j A_k(S)` belongs to `C^∞_t H^∞_x`. -/
theorem hinf_topD (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S) (j k : Fin 2) :
    HinfPath T (topD T S A j k) :=
  (h.hinf_dConn hT hS j k).slice_s hT hS ⟨hS.le, le_rfl⟩

/-- `topD` is the spatial derivative of `topPath`, also at `t = 0, T`. -/
theorem topD_eq (h : IsSmoothDP lam T S A φ X) (hS : 0 < S) (j k : Fin 2) {t : ℝ}
    (ht : t ∈ Icc 0 T) (x : Plane) :
    topD T S A j k (t, x) = fderiv ℝ (fun y => topPath S A k (t, y)) x (e j) := by
  set ι : Plane →L[ℝ] DSpace := (ContinuousLinearMap.inr ℝ ℝ HPlane).comp
    (ContinuousLinearMap.inr ℝ ℝ Plane) with hι
  have hmaps : MapsTo (fun y : Plane => ((S, (t, y)) : DSpace)) univ (dboxClosed T S) :=
    fun y _ => ⟨⟨hS.le, le_rfl⟩, ht, mem_univ y⟩
  have hd : HasFDerivAt (fun y : Plane => ((S, (t, y)) : DSpace)) ι x := by
    have e1 : (fun y : Plane => ((S, (t, y)) : DSpace)) = fun y => (S, (t, 0)) + ι y := by
      funext y; simp [hι]
    rw [e1]
    exact ι.hasFDerivAt.const_add _
  have hf := ((h.smooth_connX k).differentiableOn (by simp) (S, (t, x))
    (hmaps (mem_univ x))).hasFDerivWithinAt
  have hc := hf.comp x hd.hasFDerivWithinAt hmaps
  rw [hasFDerivWithinAt_univ] at hc
  have e2 : (fun y => topPath S A k (t, y)) = connX A k ∘ fun y : Plane => ((S, (t, y)) : DSpace) :=
    rfl
  rw [e2, hc.fderiv]
  rfl

/-- In temporal gauge `∂_t A_k(S) = F_{tk}(S)`. -/
theorem fderiv_topPath_es (hA : IsCaloricTemporal T S A) (k : Fin 2) {w : HPlane}
    (hw : w ∈ slab T) :
    fderiv ℝ (topPath S A k) w es = A.elec w.1 S k w.2 := by
  change _ = curv (A.atS S) es (ex k) w
  have h0 : (fun y : HPlane => A.atS S y es) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_slab_path T).mem_nhds hw] with y hy
    exact hA.temporal y.1 (Ioo_subset_Icc_self hy.1) y.2
  rw [curv_apply, h0.fderiv_eq, fderiv_fun_const]
  change _ = fderiv ℝ (topPath S A k) w es - 0
  rw [sub_zero]

/-- `∂_t ∂_j A_k(S) = ∂_j F_{tk}(S)`. -/
theorem tderiv_topD (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (hA : IsCaloricTemporal T S A) (j k : Fin 2) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Plane) :
    tderiv T (topD T S A j k) (t, x) = fderiv ℝ (fun y => A.elec t S k y) x (e j) := by
  have hz : ((t, x) : HPlane) ∈ slab T := ⟨ht, mem_univ x⟩
  have hn := (isOpen_slab_path T).mem_nhds hz
  have hG := smooth_topPath h hS k
  set G := topPath S A k with hGdef
  have hcd : ContDiffAt ℝ 2 G (t, x) :=
    (hG.contDiffAt (closedSlab_mem_nhds hz)).of_le (by norm_cast)
  have hd : DifferentiableAt ℝ (fderiv ℝ G) (t, x) :=
    (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsym : IsSymmSndFDerivAt ℝ G (t, x) := hcd.isSymmSndFDerivAt (by simp)
  have e1 : topD T S A j k =ᶠ[𝓝 (t, x)] fun w => fderiv ℝ G w (ex j) := by
    filter_upwards [hn] with w hw
    rw [topD_eq h hS j k (Ioo_subset_Icc_self hw.1)]
    exact fderiv_slice ((hG.contDiffAt (closedSlab_mem_nhds hw)).differentiableAt (by simp)) (e j)
  have e2 : (fun w => fderiv ℝ G w es) =ᶠ[𝓝 (t, x)] fun w => A.elec w.1 S k w.2 := by
    filter_upwards [hn] with w hw
    exact fderiv_topPath_es hA k hw
  have hd2 : DifferentiableAt ℝ (fun w => fderiv ℝ G w es) (t, x) :=
    hd.clm_apply (differentiableAt_const _)
  have e3 : (fun y => A.elec t S k y) = fun y => (fun w => fderiv ℝ G w es) (t, y) := by
    funext y
    exact (fderiv_topPath_es hA k (w := (t, y)) ⟨ht, mem_univ y⟩).symm
  rw [tderiv_eq (hinf_topD h hT hS j k).1 _ hz, e1.fderiv_eq, e3, fderiv_slice hd2,
    fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa [ex] using hsym.eq es (ex j)

/-! ### Elementary inequalities -/

/-- `D (s₀^{1/2} + D) ≤ 2 (s₀ + D²)`. -/
theorem mul_sqrt_add_le {s₀ : ℝ} (hs₀ : 0 < s₀) (D : ℝ≥0∞) :
    D * (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + D) ≤ 2 * (ENNReal.ofReal s₀ + D ^ 2) := by
  rcases eq_or_ne D ⊤ with rfl | hD
  · simp [ENNReal.mul_top]
  obtain ⟨d, rfl⟩ : ∃ d : ℝ≥0, D = d := ⟨D.toNNReal, (ENNReal.coe_toNNReal hD).symm⟩
  set r := s₀ ^ (1 / 2 : ℝ) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr2 : r ^ 2 = s₀ := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hs₀.le]
    norm_num
  have hd : (0 : ℝ) ≤ d := d.2
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hr0 hd, ← ENNReal.ofReal_mul hd,
    ← ENNReal.ofReal_pow hd, ← ENNReal.ofReal_add hs₀.le (by positivity),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith only [sq_nonneg (r - d), hr2, hs₀, sq_nonneg (d : ℝ)]

/-! ### Terms of the distance -/

/-- The derivatives of order `m + 1 ≤ M + 1` of `δA_x(S)` are controlled by the distance. -/
theorem gradNorm_le_distPathE0 (N : ℕ) {M m : ℕ} (hm : m ∈ Finset.range (M + 1))
    (S : ℝ) (X X' : FEConfig) (a a' : ℝ → Plane → Plane →L[ℝ] ℝ) (u u' : ℝ → Plane → ℂ)
    (k : Fin 2) :
    gradNorm (m + 1) 2 (fun x => a S x (e k) - a' S x (e k)) ≤
      distPathE0 N M S X X' a a' u u' := by
  unfold distPathE0
  refine le_trans ?_ (le_add_right (le_add_left (le_add_left le_rfl)))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) hm)
  exact Finset.single_le_sum
    (f := fun k => gradNorm (m + 1) 2 fun x => a S x (e k) - a' S x (e k))
    (fun _ _ => zero_le) (Finset.mem_univ k)

/-- The `L⁴` norm of `δA_x(S)` is controlled by the distance. -/
theorem eLpNorm_four_le_distPathE0 (N M : ℕ) (S : ℝ) (X X' : FEConfig)
    (a a' : ℝ → Plane → Plane →L[ℝ] ℝ) (u u' : ℝ → Plane → ℂ) (k : Fin 2) :
    eLpNorm (fun x => a S x (e k) - a' S x (e k)) 4 volume ≤ distPathE0 N M S X X' a a' u u' := by
  unfold distPathE0
  refine le_trans ?_ (le_add_right (le_add_left (le_add_right le_rfl)))
  exact Finset.single_le_sum
    (f := fun k => eLpNorm (fun x => a S x (e k) - a' S x (e k)) 4 volume)
    (fun _ _ => zero_le) (Finset.mem_univ k)

end Magnetic.GaugeDiff
