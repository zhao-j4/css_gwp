module

public import css_gwp.Caloric.MetricDefs
public import css_gwp.Caloric.Slices.Connection
import css_gwp.Caloric.SmoothExt
import css_gwp.Caloric.Energy
import css_gwp.Caloric.GradientSmoothing
import css_gwp.Caloric.GaussTension
import css_gwp.Caloric.GaussTension.Basic
import css_gwp.Caloric.GaussTension.Duhamel
import css_gwp.Caloric.GaussTension.Derivative
import css_gwp.Caloric.ScalarBounds.Charge
import css_gwp.Magnetic.MagneticFieldSmoothing
import css_gwp.Magnetic.Parabolic.DiffConnection
import css_gwp.Magnetic.Parabolic.DiffConnection.Basic
import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.HelmholtzTransport.Basic
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Magnetic.Analysis.WeakDeriv
import css_gwp.Caloric.DivCurl

/-!
# Time slices of caloric extensions

Section 3.5 of the paper: the time slices `(A(s), φ(s))`, `s ∈ (0, S]`, of the caloric extension
of `X ∈ 𝔈(S)` are smooth finite-energy configurations.

## Main statements

* `exists_isSlice`: the time slices are finite-energy configurations.
* `slice_smooth`: all `𝐃_J φ(s)`, `|J| ≥ 1`, and all `∂_J F₁₂(s)` are square integrable.
* `IsSmoothExt.magField_slice`: `F₁₂(s) = e^{sΔ} F̄`.
* `IsSmoothExt.eLpNorm_conn_slice_sub_data_le`: `‖A_k(s) - Ā_k‖₄ ≤ 8 s^{1/4} ‖F̄‖₂`.
* `IsSmoothExt.eLpNorm_conn_slice_increment_le`: the same between two positive times.
* `IsSlice.F_eq`, `IsSlice.G_eq`: the magnetic field and the Gauss tension field of a slice.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

open HelmholtzTransport DiffConnection

variable {lam S : ℝ} {X : FEConfig} {A : HConn} {φ : HPlane → ℂ}

/-! ### Identification of the fields of a slice -/

/-- The magnetic field of a time slice `Y` of `(A, φ)` at time `s` is `F₁₂(s)`. -/
theorem IsSlice.F_eq {s : ℝ} {Y : FEConfig} (hY : IsSlice A φ s Y) :
    Y.F = fun x => magField A (s, x) := by
  funext x
  simp only [FEConfig.F, hY.da]
  rfl

/-- The Gauss tension field of a time slice `Y` of `(A, φ)` at time `s` is `G(s)`. -/
theorem IsSlice.G_eq {s : ℝ} {Y : FEConfig} (hY : IsSlice A φ s Y) :
    Y.G = fun x => gaussField A φ (s, x) := by
  unfold FEConfig.G
  rw [hY.F_eq, hY.scalar]
  rfl

/-- The flow of a caloric extension exists on a slab containing all the times `s ∈ (0, S]` in its
interior. -/
theorem IsSmoothExt.exists_flow_mem (h : IsSmoothExt lam S X A φ) {s : ℝ} (hs : s ∈ Ioc 0 S) :
    ∃ T, S < T ∧ s ∈ Ioo 0 T ∧ IsCaloricFlow T X A φ := by
  obtain ⟨T, hT, hf⟩ := h.flow
  exact ⟨T, hT, ⟨hs.1, hs.2.trans_lt hT⟩, hf⟩

/-- The magnetic field of the slices is the linear heat flow of the data: `F₁₂(s) = e^{sΔ} F̄`. -/
theorem IsSmoothExt.magField_slice (h : IsSmoothExt lam S X A φ) {s : ℝ} (hs : s ∈ Ioc 0 S) :
    (fun x : Plane => magField A (s, x)) = heat s X.F := by
  obtain ⟨T, -, hsT, hf⟩ := h.exists_flow_mem hs
  funext x
  exact magField_eq_heat hf.ym hf.mag X.memLp_F hsT x

/-- `‖A_k(s) - Ā_k‖_{L⁴} ≤ 8 s^{1/4} ‖F̄‖_{L²}` for `s ∈ (0, S]`. -/
theorem IsSmoothExt.eLpNorm_conn_slice_sub_data_le (h : IsSmoothExt lam S X A φ) {s : ℝ}
    (hs : s ∈ Ioc 0 S) (k : Fin 2) :
    eLpNorm (fun x : Plane => A (s, x) (ex k) - X.a k x) 4 volume ≤
      ENNReal.ofReal (8 * s ^ (1 / 4 : ℝ)) * eLpNorm X.F 2 volume := by
  obtain ⟨T, -, hsT, hf⟩ := h.exists_flow_mem hs
  exact hf.eLpNorm_conn_sub_data_le hsT k

/-- `‖A_k(s) - A_k(r)‖_{L⁴} ≤ 8 (s^{1/4} - r^{1/4}) ‖F̄‖_{L²}` for `0 < r ≤ s ≤ S`. -/
theorem IsSmoothExt.eLpNorm_conn_slice_increment_le (h : IsSmoothExt lam S X A φ) {r s : ℝ}
    (hr : 0 < r) (hrs : r ≤ s) (hsS : s ≤ S) (k : Fin 2) :
    eLpNorm (fun x : Plane => A (s, x) (ex k) - A (r, x) (ex k)) 4 volume ≤
      ENNReal.ofReal (8 * (s ^ (1 / 4 : ℝ) - r ^ (1 / 4 : ℝ))) * eLpNorm X.F 2 volume := by
  obtain ⟨T, hT, hf⟩ := h.flow
  exact hf.eLpNorm_conn_increment_le hr hrs (hsS.trans_lt hT) k

/-! ### Passing to `s = S` -/

/-- A weighted bound `s^α ‖V(s)‖_p ≤ M` on `(0, S)` for a function continuous on a longer slab
holds on `(0, S]`. -/
theorem eLpNorm_rpow_slice_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}
    (hS : 0 < S) (hT : S < T) {V : HPlane → E} (hV : ContinuousOn V (slab T)) {p M : ℝ≥0∞}
    (h : ∀ r ∈ Ioo 0 S,
      ENNReal.ofReal (r ^ α) * eLpNorm (fun x : Plane => V (r, x)) p volume ≤ M)
    {s : ℝ} (hs : s ∈ Ioc 0 S) :
    ENNReal.ofReal (s ^ α) * eLpNorm (fun x : Plane => V (s, x)) p volume ≤ M := by
  rcases hs.2.lt_or_eq with hlt | rfl
  · exact h s ⟨hs.1, hlt⟩
  have key : ∀ r : ℝ, 0 < r → eLpNorm (fun x : Plane => r ^ α • V (r, x)) p volume =
      ENNReal.ofReal (r ^ α) * eLpNorm (fun x : Plane => V (r, x)) p volume := by
    intro r hr
    rw [show (fun x : Plane => r ^ α • V (r, x)) = r ^ α • fun x : Plane => V (r, x) from rfl,
      eLpNorm_const_smul, Real.eNorm_of_nonneg (Real.rpow_nonneg hr.le _)]
  have hU : ContinuousOn (fun z : HPlane => z.1 ^ α • V z) (slab T) :=
    (continuous_fst.continuousOn.rpow_const fun z hz =>
      Or.inl (mem_slab.1 hz).1.ne').smul hV
  rw [← key s hs.1]
  refine eLpNorm_slice_le_of_Ioo (U := fun z : HPlane => z.1 ^ α • V z) hS hT hU fun r hr => ?_
  rw [key r hr.1]
  exact h r hr

private lemma memLp_of_ofReal_mul_le {F : Type*} [NormedAddCommGroup F] {f : Plane → F}
    {p M : ℝ≥0∞} {c : ℝ} (hp : p ≠ 0) (hc : 0 < c) (hM : M ≠ ⊤)
    (h : ENNReal.ofReal c * eLpNorm f p volume ≤ M) : MemLp f p volume := by
  refine (memLp_iff_eLpNorm_of_ne_zero hp).2 (lt_top_iff_ne_top.2 fun htop => hM ?_)
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne'] at h
  exact top_le_iff.1 h

/-- The `L^p` norm of `𝐃_J` (with `A = 0`) of a real smooth field, on a slice. -/
private lemma eLpNorm_iterCovD_zero_ofReal {T s : ℝ} (hs : s ∈ Ioo 0 T) {f : HPlane → ℝ}
    (hf : ContDiffOn ℝ ∞ f (slab T)) (J : List (Fin 2)) (p : ℝ≥0∞) :
    eLpNorm (fun x : Plane => iterCovD 0 ex J (fun z => (f z : ℂ)) (s, x)) p volume =
      eLpNorm (fun x : Plane => iterD ex J f (s, x)) p volume := by
  have hm : AEStronglyMeasurable (fun x : Plane => iterD ex J f (s, x)) volume :=
    (continuous_slice_of_continuousOn_slab
      (contDiffOn_iterD (isOpen_slab T) hf ex J).continuousOn hs).aestronglyMeasurable
  have e1 : (fun x : Plane => iterCovD 0 ex J (fun z => (f z : ℂ)) (s, x)) =
      fun x => ((iterD ex J f (s, x) : ℝ) : ℂ) := by
    funext x
    rw [iterCovD_zero]
    exact iterD_ofReal (isOpen_slab T) hf ex J (mem_slab_mk hs x)
  rw [e1]
  exact eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hm) hm
    (Eventually.of_forall fun x => Complex.norm_real _)

private lemma eLpNorm_word_le {n : ℕ}
    (F : (Fin n → Fin 2) → ℝ≥0∞) (J : List (Fin 2)) (hJ : J.length = n)
    (G : List (Fin 2) → ℝ≥0∞) (hF : ∀ K, F K = G (List.ofFn K)) : G J ≤ ∑ K, F K := by
  subst hJ
  have := Finset.single_le_sum (f := F) (fun _ _ => zero_le) (Finset.mem_univ (J.get))
  rwa [hF, List.ofFn_get] at this

/-! ### Smoothness of the slices -/

private lemma memLp_iterCovD_slice (hlam : 0 < lam) (h : IsSmoothExt lam S X A φ) {s : ℝ}
    (hs : s ∈ Ioc 0 S) {J : List (Fin 2)} (hJ : J ≠ []) :
    MemLp (fun x : Plane => iterCovD A ex J φ (s, x)) 2 volume := by
  obtain ⟨hS, -, hF, -, -⟩ := h.basic hlam
  obtain ⟨T, hT, hf⟩ := h.flow
  obtain ⟨n, hn⟩ : ∃ n, J.length = n + 1 :=
    ⟨J.length - 1, by have := List.length_pos_iff.2 hJ; omega⟩
  obtain ⟨C, hC⟩ := covD_smoothing n
  have hD := X.dNorm_ne_top
  have hV : ContinuousOn (iterCovD A ex J φ) (slab T) :=
    (contDiffOn_iterCovD (isOpen_slab T) hf.ym.smooth hf.smooth ex J).continuousOn
  have key := eLpNorm_rpow_slice_le (α := -(1 / 2) + ((n + 1 : ℕ) : ℝ) / 2) (p := 2)
    (M := C * ∑ j, eLpNorm (X.Dφ j) 2 volume) hS hT hV (fun r hr => ?_) hs
  · exact memLp_of_ofReal_mul_le two_ne_zero (Real.rpow_pos_of_pos hs.1 _)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hD) key
  have h1 := (le_supNorm (g := parNorm A (-((2 : ℝ≥0∞)⁻¹).toReal) (n + 1) 2 φ) hr).trans
    (le_self_add.trans (hC S X A φ 2 hS h.toFlow hF le_rfl))
  have he : (-((2 : ℝ≥0∞)⁻¹).toReal) = -(1 / 2) := by simp
  rw [parNorm, he] at h1
  refine le_trans ?_ h1
  gcongr
  exact eLpNorm_word_le _ J hn
    (fun K => eLpNorm (fun x : Plane => iterCovD A ex K φ (r, x)) 2 volume) (fun _ => rfl)

private lemma memLp_iterD_magField_slice (hlam : 0 < lam) (h : IsSmoothExt lam S X A φ) {s : ℝ}
    (hs : s ∈ Ioc 0 S) (J : List (Fin 2)) :
    MemLp (fun x : Plane => iterD ex J (magField A) (s, x)) 2 volume := by
  obtain ⟨hS, -, -, -, -⟩ := h.basic hlam
  obtain ⟨T, hT, hf⟩ := h.flow
  obtain ⟨C, hC⟩ := magField_smoothing J.length
  have hmag : ContDiffOn ℝ ∞ (magField A) (slab T) :=
    contDiffOn_magField (isOpen_slab T) hf.ym.smooth
  have hV : ContinuousOn (iterD ex J (magField A)) (slab T) :=
    (contDiffOn_iterD (isOpen_slab T) hmag ex J).continuousOn
  have h0 := h.toFlow
  have key := eLpNorm_rpow_slice_le (α := (J.length : ℝ) / 2) (p := 2)
    (M := C * eLpNorm X.F 2 volume) hS hT hV (fun r hr => ?_) hs
  · exact memLp_of_ofReal_mul_le two_ne_zero (Real.rpow_pos_of_pos hs.1 _)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top X.memLp_F.eLpNorm_ne_top) key
  have h1 := (le_supNorm hr).trans (hC 2 S A X.F le_rfl h0.ym h0.mag)
  have he : (1 / 2 - ((2 : ℝ≥0∞)⁻¹).toReal) + (J.length : ℝ) / 2 = (J.length : ℝ) / 2 := by
    simp
  rw [parNorm, he] at h1
  refine le_trans ?_ h1
  gcongr
  refine eLpNorm_word_le _ J rfl
    (fun K => eLpNorm (fun x : Plane => iterD ex K (magField A) (r, x)) 2 volume) (fun K => ?_)
  exact eLpNorm_iterCovD_zero_ofReal ⟨hr.1, hr.2.trans hT⟩ hmag _ _

/-- The time slices are smooth configurations: all `𝐃_J φ(s)`, `|J| ≥ 1`, and all `∂_J F₁₂(s)` are
square integrable. -/
theorem slice_smooth {lam S : ℝ} (hlam : 0 < lam) {X : FEConfig} {A : HConn} {φ : HPlane → ℂ}
    (h : IsSmoothExt lam S X A φ) {s : ℝ} (hs : s ∈ Ioc 0 S) (J : List (Fin 2)) :
    (J ≠ [] → MemLp (fun x : Plane => iterCovD A ex J φ (s, x)) 2 volume) ∧
      MemLp (fun x : Plane => iterD ex J (magField A) (s, x)) 2 volume :=
  ⟨memLp_iterCovD_slice hlam h hs, memLp_iterD_magField_slice hlam h hs J⟩

/-! ### The slices are finite-energy configurations -/

/-- The `L⁴` bound of `A_k(s)` and the `L²` bound of `div A(s)`. -/
private lemma conn_slice_bounds (h : IsSmoothExt lam S X A φ) {s : ℝ} (hs : s ∈ Ioc 0 S) :
    (∀ k, MemLp (fun x : Plane => A (s, x) (ex k)) 4 volume) ∧
      MemLp (fun x : Plane => ∑ l, fderiv ℝ (fun w => A w (ex l)) (s, x) (ex l)) 2 volume := by
  obtain ⟨T, -, hsT, hf⟩ := h.exists_flow_mem hs
  have hT : 0 < T := hsT.1.trans hsT.2
  obtain ⟨C, hC⟩ := diff_connection_bounds
  have htr : ∀ k : Fin 2, HasTrace 1 (fun z => (0 : HConn) z (ex k)) (fun _ => (0 : ℝ)) := by
    intro k K _
    simp
  have hg : ∀ j k : Fin 2,
      HasWeakDeriv univ (e j) (fun x => X.a k x - (fun _ => (0 : ℝ)) x) (X.da j k) := by
    intro j k
    simpa using X.weak_da j k
  have H := (hC T A 0 X.F 0 X.a (fun _ _ => 0) X.da hT hf.ym (gauss_isYMHeatFlow_zero T)
    hf.caloric (fun _ _ => rfl) hf.mag (gauss_hasMagneticData_zero T) X.memLp_F MemLp.zero
    hf.trace_a htr hg).2 s hsT
  have hda : (∑ j, ∑ k, eLpNorm (X.da j k) 2 volume) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun j _ => ENNReal.sum_ne_top.2 fun k _ => (X.memLp_da j k).eLpNorm_ne_top
  have hF : eLpNorm (fun x => X.F x - (0 : Plane → ℝ) x) 2 volume ≠ ⊤ := by
    simpa using X.memLp_F.eLpNorm_ne_top
  refine ⟨fun k => ?_, ?_⟩
  · have h1 := H.1 k
    simp only [zero_apply, Pi.zero_apply, sub_zero] at h1 hF
    refine (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 (h1.trans_lt ?_)
    exact ENNReal.add_lt_top.2 ⟨(X.memLp_a k).eLpNorm_lt_top,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
        hF.lt_top⟩
  · have h1 := H.2
    simp only [zero_apply, Pi.zero_apply, sub_zero] at h1
    exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (h1.trans_lt hda.lt_top)

private lemma memLp_charge_slice (hlam : 0 < lam) (h : IsSmoothExt lam S X A φ) {s : ℝ}
    (hs : s ∈ Ioc 0 S) : MemLp (fun x : Plane => 1 - ‖φ (s, x)‖ ^ 2) 2 volume := by
  obtain ⟨hS, -, -, -, -⟩ := h.basic hlam
  obtain ⟨T, hT, hf⟩ := h.flow
  obtain ⟨C, hC⟩ := charge_bound
  set M : ℝ≥0∞ := C * (eLpNorm (fun x => 1 - ‖X.φ x‖ ^ 2) 2 volume +
    ∑ j, eLpNorm (X.Dφ j) 2 volume) with hM
  have hMt : M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.add_ne_top.2 ⟨X.memLp_charge.eLpNorm_ne_top, X.dNorm_ne_top⟩)
  have hV : ContinuousOn (fun z => 1 - ‖φ z‖ ^ 2) (slab T) :=
    continuousOn_const.sub (hf.smooth.continuousOn.norm.pow 2)
  have key := eLpNorm_rpow_slice_le (α := 0) (p := 2) (M := M) hS hT hV (fun r hr => ?_) hs
  · exact memLp_of_ofReal_mul_le two_ne_zero (Real.rpow_pos_of_pos hs.1 _) hMt key
  rw [Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  exact (le_supNorm (g := fun s => eLpNorm (fun x : Plane => 1 - ‖φ (s, x)‖ ^ 2) 2 volume)
    hr).trans (hC (1 / 2) lam S X A φ le_rfl hlam hS h.mem h.toFlow)

private lemma memLp_gauss_slice (hlam : 0 < lam) (h : IsSmoothExt lam S X A φ) {s : ℝ}
    (hs : s ∈ Ioc 0 S) : MemLp (fun x : Plane => gaussField A φ (s, x)) ⊤ volume := by
  obtain ⟨hS, -, hF, -, -⟩ := h.basic hlam
  obtain ⟨T, hT, hf⟩ := h.flow
  obtain ⟨C, hC⟩ := gauss_Linfty
  set M : ℝ≥0∞ := eLpNorm X.G ⊤ volume + C * (∑ j, eLpNorm (X.Dφ j) 2 volume) ^ 2 with hM
  have hMt : M ≠ ⊤ := ENNReal.add_ne_top.2 ⟨X.memLp_G_top.eLpNorm_ne_top,
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.pow_ne_top X.dNorm_ne_top)⟩
  have hV : ContinuousOn (gaussField A φ) (slab T) := (contDiffOn_gaussField hf).continuousOn
  have key := eLpNorm_rpow_slice_le (α := 0) (p := ⊤) (M := M) hS hT hV (fun r hr => ?_) hs
  · exact memLp_of_ofReal_mul_le ENNReal.top_ne_zero (Real.rpow_pos_of_pos hs.1 _) hMt key
  rw [Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  exact (le_supNorm (g := fun s => eLpNorm (fun x : Plane => gaussField A φ (s, x)) ⊤ volume)
    hr).trans (hC S X A φ hS h.toFlow hF)

private lemma memLp_dGauss_slice (hlam : 0 < lam) (h : IsSmoothExt lam S X A φ) {s : ℝ}
    (hs : s ∈ Ioc 0 S) (j : Fin 2) :
    MemLp (fun x : Plane => fderiv ℝ (gaussField A φ) (s, x) (ex j)) 2 volume := by
  obtain ⟨hS, -, hF, -, -⟩ := h.basic hlam
  obtain ⟨T, hT, hf⟩ := h.flow
  obtain ⟨C, hC⟩ := gauss_smoothing 0
  set M : ℝ≥0∞ := C * (∑ j, eLpNorm (X.dG j) 2 volume +
    (∑ j, eLpNorm (X.Dφ j) 2 volume) ^ 2) with hM
  have hMt : M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun j _ => (X.memLp_dG j).eLpNorm_ne_top,
      ENNReal.pow_ne_top X.dNorm_ne_top⟩)
  have hG : ContDiffOn ℝ ∞ (gaussField A φ) (slab T) := contDiffOn_gaussField hf
  have hV : ContinuousOn (iterD ex [j] (gaussField A φ)) (slab T) :=
    (contDiffOn_iterD (isOpen_slab T) hG ex [j]).continuousOn
  have key := eLpNorm_rpow_slice_le (α := 0) (p := 2) (M := M) hS hT hV (fun r hr => ?_) hs
  · exact memLp_of_ofReal_mul_le two_ne_zero (Real.rpow_pos_of_pos hs.1 _) hMt key
  have h1 := (le_supNorm (g := parNorm 0 (-((2 : ℝ≥0∞)⁻¹).toReal) (0 + 1) 2
    (fun z => (gaussField A φ z : ℂ))) hr).trans
    (le_self_add.trans (hC S X A φ 2 hS h.toFlow hF le_rfl))
  have he : (-((2 : ℝ≥0∞)⁻¹).toReal) + ((0 + 1 : ℕ) : ℝ) / 2 = 0 := by simp
  rw [parNorm, he] at h1
  refine le_trans ?_ h1
  gcongr
  refine eLpNorm_word_le _ [j] rfl
    (fun K => eLpNorm (fun x : Plane => iterD ex K (gaussField A φ) (r, x)) 2 volume) (fun K => ?_)
  exact eLpNorm_iterCovD_zero_ofReal ⟨hr.1, hr.2.trans hT⟩ hG _ _

/-- The time slices are finite-energy configurations. -/
theorem exists_isSlice {lam S : ℝ} (hlam : 0 < lam) {X : FEConfig} {A : HConn} {φ : HPlane → ℂ}
    (h : IsSmoothExt lam S X A φ) {s : ℝ} (hs : s ∈ Ioc 0 S) : ∃ Y, IsSlice A φ s Y := by
  obtain ⟨T, -, hsT, hf⟩ := h.exists_flow_mem hs
  have hA := hf.ym.smooth
  have hφs : ContDiff ℝ ∞ (fun x : Plane => φ (s, x)) :=
    contDiffOn_univ.1 (hf.smooth.comp (contDiff_prodMk_right s).contDiffOn fun y _ =>
      mem_slab_mk hsT y)
  have has : ∀ k, ContDiff ℝ ∞ (fun x : Plane => A (s, x) (ex k)) := fun k =>
    contDiff_slice_of_slab hsT (contDiffOn_comp_A hf.ym (ex k))
  have hGs : ContDiff ℝ ∞ (fun x : Plane => gaussField A φ (s, x)) :=
    contDiff_slice_of_slab hsT (contDiffOn_gaussField hf)
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  -- classical derivatives of the slices
  have hdA : ∀ (j k : Fin 2) (x : Plane),
      fderiv ℝ (fun y => A (s, y) (ex k)) x (e j) =
        fderiv ℝ (fun z => A z (ex k)) (s, x) (ex j) := fun j k x =>
    slice_fderiv (differentiableAt_comp_A hf.ym hsT x (ex k)) j
  have hdφ : ∀ (j : Fin 2) (x : Plane),
      fderiv ℝ (fun y => φ (s, y)) x (e j) = fderiv ℝ φ (s, x) (ex j) := by
    intro j x
    have hd : DifferentiableAt ℝ φ (s, x) := (hf.smooth.contDiffAt
      ((isOpen_slab T).mem_nhds (mem_slab_mk hsT x))).differentiableAt h1
    have h2 : HasFDerivAt (fun y => φ (s, y))
        ((fderiv ℝ φ (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ Plane)) x :=
      hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right s x)
    rw [h2.fderiv]
    rfl
  have hdG : ∀ (j : Fin 2) (x : Plane),
      fderiv ℝ (fun y => gaussField A φ (s, y)) x (e j) =
        fderiv ℝ (gaussField A φ) (s, x) (ex j) := fun j x =>
    slice_fderiv (((contDiffOn_gaussField hf).contDiffAt
      ((isOpen_slab T).mem_nhds (mem_slab_mk hsT x))).differentiableAt h1) j
  -- the weak derivatives
  have hwa : ∀ j k : Fin 2, HasWeakDeriv univ (e j) (fun x : Plane => A (s, x) (ex k))
      (fun x => fderiv ℝ (fun z => A z (ex k)) (s, x) (ex j)) := fun j k =>
    (hasWeakDeriv_of_contDiffOn isOpen_univ
      ((has k).of_le (by exact_mod_cast le_top)).contDiffOn (e j)).congr_right
      MeasurableSet.univ fun x _ => hdA j k x
  have hconn : ContDiff ℝ ∞ (conn fun k x => A (s, x) (ex k)) := by
    unfold conn
    exact ContDiff.sum fun k _ => (has k).smul contDiff_const
  have hcomp : ∀ (j : Fin 2) (x : Plane),
      conn (fun k x => A (s, x) (ex k)) x (e j) = A (s, x) (ex j) := by
    intro j x
    fin_cases j <;> simp [conn, e]
  have hwφ : ∀ j : Fin 2, HasWeakCovD univ (conn fun k x => A (s, x) (ex k)) (e j)
      (fun x => φ (s, x)) (fun x => covD A (ex j) φ (s, x)) := by
    intro j
    have h2 := (isCovJet_of_contDiff hconn hφs 1).cons j [] (by simp)
    have he : iterCovD (conn fun k x => A (s, x) (ex k)) e [j] (fun x => φ (s, x)) =
        fun x => covD A (ex j) φ (s, x) := by
      funext x
      change covD (conn fun k x => A (s, x) (ex k)) (e j) (fun x => φ (s, x)) x = _
      unfold covD
      rw [hdφ, hcomp]
    rw [he] at h2
    exact h2
  have hwG : ∀ j : Fin 2, HasWeakDeriv univ (e j) (fun x : Plane => gaussField A φ (s, x))
      (fun x => fderiv ℝ (gaussField A φ) (s, x) (ex j)) := fun j =>
    (hasWeakDeriv_of_contDiffOn isOpen_univ
      (hGs.of_le (by exact_mod_cast le_top)).contDiffOn (e j)).congr_right
      MeasurableSet.univ fun x _ => hdG j x
  -- integrability
  have hbounds := conn_slice_bounds h hs
  have hcurl : MemLp (fun x : Plane => magField A (s, x)) 2 volume :=
    (slice_smooth hlam h hs []).2
  have hda : ∀ j k : Fin 2,
      MemLp (fun x : Plane => fderiv ℝ (fun z => A z (ex k)) (s, x) (ex j)) 2 volume := by
    intro j k
    obtain ⟨C, hC⟩ := eLpNorm_grad_le_div_curl
    have H := hC (fun k x => A (s, x) (ex k))
      (fun j k x => fderiv ℝ (fun z => A z (ex k)) (s, x) (ex j)) hbounds.1 hwa
    have hdiv : (fun x : Plane => fderiv ℝ (fun z => A z (ex 0)) (s, x) (ex 0) +
          fderiv ℝ (fun z => A z (ex 1)) (s, x) (ex 1)) =
        fun x => ∑ l, fderiv ℝ (fun w => A w (ex l)) (s, x) (ex l) := by
      funext x
      rw [Fin.sum_univ_two]
    have hfin : (C : ℝ≥0∞) * (eLpNorm (fun x : Plane => magField A (s, x)) 2 volume +
        eLpNorm (fun x : Plane => ∑ l, fderiv ℝ (fun w => A w (ex l)) (s, x) (ex l)) 2
          volume) < ⊤ :=
      ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.add_lt_top.2 ⟨hcurl.eLpNorm_lt_top, hbounds.2.eLpNorm_lt_top⟩)
    rw [← hdiv] at hfin
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_of_le_of_lt ?_ (H.trans_lt hfin))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))
    exact Finset.single_le_sum
      (f := fun k => eLpNorm (fun x : Plane => fderiv ℝ (fun z => A z (ex k)) (s, x) (ex j)) 2
        volume) (fun _ _ => zero_le) (Finset.mem_univ k)
  have hDφ : ∀ j : Fin 2, MemLp (fun x : Plane => covD A (ex j) φ (s, x)) 2 volume := fun j =>
    (slice_smooth hlam h hs [j]).1 (by simp)
  exact ⟨{ a := fun k x => A (s, x) (ex k)
           φ := fun x => φ (s, x)
           da := fun j k x => fderiv ℝ (fun z => A z (ex k)) (s, x) (ex j)
           Dφ := fun j x => covD A (ex j) φ (s, x)
           dG := fun j x => fderiv ℝ (gaussField A φ) (s, x) (ex j)
           weak_da := hwa
           weak_Dφ := hwφ
           weak_dG := hwG
           memLp_a := hbounds.1
           memLp_da := hda
           memLp_Dφ := hDφ
           memLp_charge := memLp_charge_slice hlam h hs
           memLp_G := memLp_gauss_slice hlam h hs
           memLp_dG := memLp_dGauss_slice hlam h hs },
    fun _ => rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

end Magnetic
