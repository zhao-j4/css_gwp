module

public import css_gwp.Picard.Background
public import css_gwp.Picard.Energy.Basic
public import css_gwp.Picard.Path.Basic
import css_gwp.Picard.Path.Slices
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.ProjIcc
import css_gwp.Picard.Energy

/-!
# The magnetic energy along a path (Appendix C)

Real-valued form of the magnetic energy of an affine path, its continuity in time, and an elementary
comparison lemma for the squares of nonnegative functions.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

namespace Growth

/-- `∑_{|J| = n} ‖𝐃_J φ(t)‖_{L²}`, as a real number. -/
@[expose] noncomputable def yn (a : Pot) (φ : HPlane → ℂ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ J : Fin n → Fin 2, l2N (iterCovD (conn (a.at t)) e (List.ofFn J) (sl φ t))

/-- `‖½(1 - |φ(t)|²)‖_{L²}`, as a real number. -/
@[expose] noncomputable def rn (φ : HPlane → ℂ) (t : ℝ) : ℝ :=
  l2N fun x => (1 - ‖sl φ t x‖ ^ 2) / 2

/-- The magnetic energy of order `N` at time `t`, as a real number. -/
@[expose] noncomputable def en (a : Pot) (φ : HPlane → ℂ) (N : ℕ) (t : ℝ) : ℝ :=
  rn φ t ^ 2 + ∑ n ∈ Finset.Icc 1 N, yn a φ n t ^ 2

/-- `yn` is nonnegative. -/
theorem yn_nonneg (a : Pot) (φ : HPlane → ℂ) (n : ℕ) (t : ℝ) : 0 ≤ yn a φ n t :=
  Finset.sum_nonneg fun _ _ => l2N_nonneg _

/-- The energy is nonnegative. -/
theorem en_nonneg (a : Pot) (φ : HPlane → ℂ) (N : ℕ) (t : ℝ) : 0 ≤ en a φ N t :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

section Path

variable {T : ℝ} {X₀ : FEConfig} {a : Pot} {φ : HPlane → ℂ}

/-- The covariant derivatives of an affine path are paths in `C^∞_t H^∞_x`. -/
theorem exists_jet (hT : 0 < T) (hX : IsBackground X₀) (hp : IsAffinePath T X₀ a φ)
    {J : List (Fin 2)} (hJ : J ≠ []) : ∃ U : HPlane → ℂ, HinfPath T U ∧
      (∀ z ∈ slab T, iterCovD (spConn a) ex J φ z = U z) ∧
      ∀ t ∈ Icc 0 T, iterCovD (conn (a.at t)) e J (sl φ t) = fun x => U (t, x) := by
  obtain ⟨U, hU, h1, h2⟩ := (IsAffinePath.fields hT hX hp).2.2.2.2.2.2.2 J hJ
  exact ⟨U, hU, h1, fun t ht => funext (h2 t ht)⟩

/-- The covariant derivatives of the slices are in `L²`. -/
theorem memLp_jet (hT : 0 < T) (hX : IsBackground X₀) (hp : IsAffinePath T X₀ a φ)
    {J : List (Fin 2)} (hJ : J ≠ []) {t : ℝ} (ht : t ∈ Icc 0 T) :
    MemLp (iterCovD (conn (a.at t)) e J (sl φ t)) 2 volume := by
  obtain ⟨U, hU, -, h2⟩ := exists_jet hT hX hp hJ
  rw [h2 t ht]
  exact (hU.slice hT t ht).2 []

/-- The charge densities of the slices are in `L²`. -/
theorem memLp_rho (hT : 0 < T) (hX : IsBackground X₀) (hp : IsAffinePath T X₀ a φ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    MemLp (fun x => (1 - ‖sl φ t x‖ ^ 2) / 2) 2 volume :=
  (((IsAffinePath.fields hT hX hp).2.2.1).slice hT t ht).2 []

private theorem ofFn_ne_nil {n : ℕ} (hn : 1 ≤ n) (J : Fin n → Fin 2) : List.ofFn J ≠ [] := by
  intro h
  have := congrArg List.length h
  simp only [List.length_ofFn, List.length_nil] at this
  omega

/-- `‖𝐃^{(n)} φ(t)‖ = yn` for `n ≥ 1`. -/
theorem jetNorm_eq (hT : 0 < T) (hX : IsBackground X₀) (hp : IsAffinePath T X₀ a φ)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ∈ Icc 0 T) :
    jetNorm (fun J => iterCovD (conn (a.at t)) e J (sl φ t)) n 2 =
      ENNReal.ofReal (yn a φ n t) := by
  rw [jetNorm, yn, ENNReal.ofReal_sum_of_nonneg fun _ _ => l2N_nonneg _]
  exact Finset.sum_congr rfl fun J _ => (ofReal_l2N (memLp_jet hT hX hp (ofFn_ne_nil hn J) ht)).symm

/-- The magnetic energy of an affine path is finite, and equals `en`. -/
theorem magEnergy_eq (hT : 0 < T) (hX : IsBackground X₀) (hp : IsAffinePath T X₀ a φ)
    (N : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    magEnergy N (a.at t) (sl φ t) = ENNReal.ofReal (en a φ N t) := by
  rw [magEnergy, en, ENNReal.ofReal_add (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
    rn, ENNReal.ofReal_pow (l2N_nonneg _), ofReal_l2N (memLp_rho hT hX hp ht)]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [ENNReal.ofReal_pow (yn_nonneg _ _ _ _),
    jetNorm_eq hT hX hp (Finset.mem_Icc.1 hn).1 ht]

/-- `yn` is continuous in time, up to `t = 0, T`. -/
theorem continuousOn_yn (hT : 0 < T) (hX : IsBackground X₀) (hp : IsAffinePath T X₀ a φ)
    {n : ℕ} (hn : 1 ≤ n) : ContinuousOn (yn a φ n) (Icc 0 T) := by
  refine continuousOn_finsetSum _ fun J _ => ?_
  obtain ⟨U, hU, -, h2⟩ := exists_jet hT hX hp (ofFn_ne_nil hn J)
  exact (HinfPath.continuousOn_l2N hT hU).congr fun t ht => by simp only [h2 t ht]

/-- `rn` is continuous in time, up to `t = 0, T`. -/
theorem continuousOn_rn (hT : 0 < T) (hX : IsBackground X₀) (hp : IsAffinePath T X₀ a φ) :
    ContinuousOn (rn φ) (Icc 0 T) :=
  HinfPath.continuousOn_l2N (f := fun z : HPlane => (1 - ‖φ z‖ ^ 2) / 2) hT
    (IsAffinePath.fields hT hX hp).2.2.1

/-- The energy is continuous in time, up to `t = 0, T`. -/
theorem continuousOn_en (hT : 0 < T) (hX : IsBackground X₀) (hp : IsAffinePath T X₀ a φ)
    (N : ℕ) : ContinuousOn (en a φ N) (Icc 0 T) :=
  ((continuousOn_rn hT hX hp).pow 2).add <| continuousOn_finsetSum _ fun _ hn =>
    (continuousOn_yn hT hX hp (Finset.mem_Icc.1 hn).1).pow 2

end Path

/-- If `y ≥ 0` grows at most by `∫ h`, then `y²` grows at most by `∫ 2 y h`. -/
theorem sq_le_of_le_integral {y h : ℝ → ℝ} {t : ℝ} (hy : Continuous y) (hh : Continuous h)
    (hy0 : ∀ r, 0 ≤ y r) (ht : 0 ≤ t)
    (hle : ∀ s ∈ Icc 0 t, ∀ u ∈ Icc s t, y u ≤ y s + ∫ r in s..u, h r) :
    y t ^ 2 ≤ y 0 ^ 2 + ∫ r in (0 : ℝ)..t, 2 * y r * h r := by
  have hyh : Continuous fun r => 2 * y r * h r := (continuous_const.mul hy).mul hh
  refine image_le_of_liminf_slope_right_le_deriv_boundary (f := fun u => y u ^ 2)
    (B := fun u => y 0 ^ 2 + ∫ r in (0 : ℝ)..u, 2 * y r * h r)
    (B' := fun r => 2 * y r * h r) (a := 0) (b := t) (hy.pow 2).continuousOn
    (by simp) ?_ ?_ ?_ (right_mem_Icc.2 ht)
  · exact (continuous_const.add (intervalIntegral.continuous_primitive
      (fun a b => hyh.intervalIntegrable a b) 0)).continuousOn
  · intro x _
    exact ((hyh.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add _).hasDerivWithinAt
  · intro x hx r hr
    set I : ℝ → ℝ := fun u => ∫ r in x..u, h r with hI
    have hId : HasDerivAt I (h x) x := (hh.integral_hasStrictDerivAt x x).hasDerivAt
    have hIx : I x = 0 := intervalIntegral.integral_same
    have hIs : Tendsto (slope I x) (𝓝[>] x) (𝓝 (h x)) :=
      (hasDerivAt_iff_tendsto_slope.1 hId).mono_left
        (nhdsWithin_mono _ fun u (hu : x < u) => ne_of_gt hu)
    have hI0 : Tendsto I (𝓝[>] x) (𝓝 0) := by
      rw [← hIx]
      exact hId.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun u => slope I x u * (2 * y x + I u)) (𝓝[>] x)
        (𝓝 (h x * (2 * y x + 0))) := hIs.mul (tendsto_const_nhds.add hI0)
    have hlt : h x * (2 * y x + 0) < r := by
      rw [add_zero, mul_comm]
      exact hr
    refine Eventually.frequently ?_
    filter_upwards [hlim.eventually_lt_const hlt, Ioo_mem_nhdsGT hx.2] with u hu hu'
    refine lt_of_le_of_lt ?_ hu
    have h1 : y u ≤ y x + I u := hle x (Ico_subset_Icc_self hx) u ⟨hu'.1.le, hu'.2.le⟩
    have h2 : y u ^ 2 - y x ^ 2 ≤ I u * (2 * y x + I u) := by
      have := mul_self_le_mul_self (hy0 u) h1
      nlinarith only [this]
    rw [slope_def_field, slope_def_field, hIx, sub_zero, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h2 (sub_nonneg.2 hu'.1.le)

end Growth

end Magnetic
