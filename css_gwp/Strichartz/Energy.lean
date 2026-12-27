module

public import css_gwp.Strichartz.Defs
public import css_gwp.Paradifferential.Defs
public import css_gwp.Strichartz.Energy.Paths
public import css_gwp.Picard.Energy.Basic
import css_gwp.Strichartz.LowHigh
import css_gwp.Strichartz.LowHigh.Fields
import css_gwp.Continuation.AbstractEnergy
import css_gwp.Conservation.Conservation.Bounds
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Picard.Path.Basic
import css_gwp.Picard.Path.Bounded
import css_gwp.Picard.Path.Slices

/-!
# The energy estimate for the linear paradifferential equation

Section 8 of the paper, Proposition 8.1, (8.1): for `N = (i𝐃_t + 𝐃^j𝐃_j) u`,
`|d/dt ‖(s^{1/2}𝐃)^{(n)} u‖²| ≤ C (‖(s^{1/2}𝐃)^{(n)} u‖ ‖(s^{1/2}𝐃)^{(n)} N‖
+ 𝒞^♯ ‖(s^{1/2}𝐃)^{(≤ n)} u‖²)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

open Magnetic.AffineBounds

variable {lam T S s : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig} {u : HPlane → ℂ}

/-- An `H^∞` path is continuous in `L²_x`. -/
theorem HinfPath.tendsto_eLpNorm_two_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hT : 0 < T) {f : HPlane → F} (hf : HinfPath T f) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun r => eLpNorm (fun x : Plane => f (r, x) - f (t, x)) 2 volume) (𝓝[Icc 0 T] t)
      (𝓝 0) := by
  have hg : HinfPath T fun z : HPlane => f z - f (t, z.2) :=
    hf.sub (hinfPath_space (hf.slice hT t ht))
  have hc := (HinfPath.continuousOn_l2N hT hg) t ht
  have h0 : l2N (fun x : Plane => f (t, x) - f (t, x)) = 0 := by
    simp [l2N]
  rw [ContinuousWithinAt, h0] at hc
  have h1 := ENNReal.tendsto_ofReal hc
  rw [ENNReal.ofReal_zero] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact ENNReal.ofReal_toReal ((hg.slice hT r hr).2 []).eLpNorm_lt_top.ne

/-- On the time slices the covariant derivatives are `covP`, also at `t = 0, T`. -/
theorem iterCovD_slice_paraPot (A : DConn) (s : ℝ) (u : HPlane → ℂ) (t : ℝ) (J : List (Fin 2)) :
    iterCovD (A.slice t s) e J (sl u t) = fun x => covP (paraPot A s) u J (t, x) := by
  have h : conn ((paraPot A s).at t) = A.slice t s :=
    conn_timeSlice (A.atS s) t ((paraPot A s).at t) fun _ => rfl
  rw [← h]
  exact iterCovD_slice_covP (paraPot A s) u t J

/-- `paraEnergy` in terms of `L²` norms of `covP`. -/
theorem IsSmoothDP.paraEnergy_eq (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (hs : s ∈ Icc 0 S) (hu : HinfPath T u) (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    paraEnergy n A s u t = s ^ n * ∑ J : Fin n → Fin 2,
      l2N (fun x => covP (paraPot A s) u (List.ofFn J) (t, x)) ^ 2 := by
  unfold paraEnergy covSq
  refine congrArg _ (Finset.sum_congr rfl fun J _ => ?_)
  rw [iterCovD_slice_paraPot]
  exact integral_norm_sq_eq_l2N
    (((h.hinfPath_covPara hT hS hs hu _).slice hT t ht).2 [])

/-- `‖(s^{1/2}𝐃)^{(n)} u(t)‖` in terms of `L²` norms of `covP`. -/
theorem IsSmoothDP.scaledNorm_eq (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (hs : s ∈ Icc 0 S) (hu : HinfPath T u) (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    scaledNorm (A.slice t s) s n (sl u t) = ENNReal.ofReal (s ^ ((n : ℝ) / 2) *
      ∑ J : Fin n → Fin 2, l2N (fun x => covP (paraPot A s) u (List.ofFn J) (t, x))) := by
  unfold scaledNorm planeNorm
  have h1 : ∀ J : Fin n → Fin 2, eLpNorm (iterCovD (A.slice t s) e (List.ofFn J) (sl u t)) 2
      volume = ENNReal.ofReal (l2N fun x => covP (paraPot A s) u (List.ofFn J) (t, x)) := by
    intro J
    rw [iterCovD_slice_paraPot]
    exact (ENNReal.ofReal_toReal
      (((h.hinfPath_covPara hT hS hs hu _).slice hT t ht).2 []).eLpNorm_lt_top.ne).symm
  have hsum : 0 ≤ ∑ J : Fin n → Fin 2,
      l2N (fun x => covP (paraPot A s) u (List.ofFn J) (t, x)) :=
    Finset.sum_nonneg fun J _ => l2N_nonneg _
  rw [Finset.sum_congr rfl fun J _ => h1 J,
    ← ENNReal.ofReal_sum_of_nonneg fun J _ => l2N_nonneg _,
    ← ENNReal.ofReal_mul' hsum]

/-- The derivative of `‖𝐃_J u(t)‖²_{L²}`. -/
private theorem hasDerivAt_word (h : IsSmoothDP lam T S A φ X) (hT : 0 < T) (hS : 0 < S)
    (hs : s ∈ Icc 0 S) (hu : HinfPath T u) (J : List (Fin 2)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ∃ d : ℝ, HasDerivAt (fun r => ∫ x : Plane, ‖covP (paraPot A s) u J (r, x)‖ ^ 2) d t ∧
      |d| ≤ 2 * l2N (fun x => covP (paraPot A s) u J (t, x)) *
        l2N (fun x => paraOp (A.atS s) (covP (paraPot A s) u J) (t, x)) := by
  set v := covP (paraPot A s) u J with hv
  set f := paraOp (A.atS s) v with hf
  have hvP : HinfPath T v := h.hinfPath_covPara hT hS hs hu J
  have hgP := h.hinfPath_paraPath hT hS hs hu J
  have hfg : EqOn f (paraPath T A s u J) (slab T) := h.paraOp_eqOn_paraPath hT hS hs hu J
  have hΩ : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hvs : ContDiffOn ℝ ∞ v (slab T) := hvP.1.mono (slab_subset_closed T)
  have hfs : ∀ r ∈ Ioo 0 T, (fun x : Plane => f (r, x)) =
      fun x => paraPath T A s u J (r, x) := fun r hr =>
    funext fun x => hfg ⟨hr, mem_univ x⟩
  have hsl : ∀ (w : HPlane → ℂ), HinfPath T w → ∀ r ∈ Ioo 0 T,
      MemLp (fun x : Plane => w (r, x)) 2 volume := fun w hw r hr =>
    (hw.slice hT r (Ioo_subset_Icc_self hr)).2 []
  have hcont : ∀ (w : HPlane → ℂ), HinfPath T w → ∀ r ∈ Ioo 0 T,
      Tendsto (fun q => eLpNorm (fun x : Plane => w (q, x) - w (r, x)) 2 volume) (𝓝 r)
        (𝓝 0) := by
    intro w hw r hr
    have := hw.tendsto_eLpNorm_two_sub hT (Ioo_subset_Icc_self hr)
    rwa [nhdsWithin_eq_nhds.2 (Icc_mem_nhds hr.1 hr.2)] at this
  have key := abstract_energy (T := T) (A := A.atS s) (V := 0) (u := v) (f := f)
    ((h.contDiffOn_atS hs).of_le (WithTop.coe_le_coe.2 le_top))
    (hvs.of_le (WithTop.coe_le_coe.2 le_top))
    (fun z _ => by simp [hf, paraOp]) (hsl v hvP)
    (fun r hr => by rw [hfs r hr]; exact hsl _ hgP r hr) ?_ (hcont v hvP) ?_ t ht
  · exact ⟨_, key.1, key.1.deriv ▸ key.2⟩
  · intro r hr
    have hD : ∀ j : Fin 2, ∃ M : ℝ≥0, ∀ q ∈ Icc 0 T,
        eLpNorm (fun x : Plane => covP (paraPot A s) u (j :: J) (q, x)) 2 volume ≤ M :=
      fun j => (h.hinfPath_covPara hT hS hs hu (j :: J)).eLpNorm_slice_le hT
    choose M hM using hD
    refine ⟨((∑ j, M j : ℝ≥0) : ℝ≥0∞), ENNReal.coe_ne_top, ?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds hr] with q hq j
    have e1 : (fun x : Plane => covD (A.atS s) (ex j) v (q, x)) =
        fun x => covP (paraPot A s) u (j :: J) (q, x) := by
      funext x
      have hz : ((q, x) : HPlane) ∈ slab T := ⟨hq, mem_univ x⟩
      have e2 : EqOn v (iterCovD (A.atS s) ex J u) (slab T) :=
        (h.iterCovD_atS_eqOn hT hS hs hu J).symm
      rw [covD_congr_of_eventuallyEq (e2.eventuallyEq_of_mem (hΩ.mem_nhds hz))]
      exact h.iterCovD_atS_eqOn hT hS hs hu (j :: J) hz
    rw [e1]
    exact (hM j q (Ioo_subset_Icc_self hq)).trans (ENNReal.coe_le_coe.2
      (Finset.single_le_sum (f := M) (fun _ _ => zero_le) (Finset.mem_univ j)))
  · intro r hr
    refine (hcont _ hgP r hr).congr' ?_
    filter_upwards [isOpen_Ioo.mem_nhds hr] with q hq
    exact congrArg (eLpNorm · 2 volume) (funext fun x => by
      rw [hfg ⟨hq, mem_univ x⟩, hfg ⟨hr, mem_univ x⟩])

/-- **Proposition 8.1, (8.1)** (`eq:paralinear-energy`), the energy estimate for (Paralin) with
right side `N = (i𝐃_t + 𝐃^j𝐃_j) u`, in any gauge. -/
theorem para_energy {lam : ℝ} (hlam : 0 < lam) (n : ℕ) : ∃ C : ℝ≥0, ∀ (T S : ℝ) (A : DConn)
    (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (u : HPlane → ℂ) (t s : ℝ), 0 < S →
    IsSmoothDP lam T S A φ X → HinfPath T u → t ∈ Ioo 0 T → s ∈ Ioc 0 S →
    DifferentiableAt ℝ (paraEnergy n A s u) t ∧
      ENNReal.ofReal |deriv (paraEnergy n A s u) t| ≤
        C * (scaledNorm (A.slice t s) s n (sl u t) *
            scaledNorm (A.slice t s) s n (sl (paraOp (A.atS s) u) t) +
          cSharp S X φ t s * scaledNormLe (A.slice t s) s n (sl u t) ^ 2) := by
  obtain ⟨C, hC⟩ := low_high_bound hlam n
  refine ⟨2 * (1 + C), fun T S A φ X u t s hS h hu ht hs => ?_⟩
  have hT : 0 < T := ht.1.trans ht.2
  have hsI : s ∈ Icc 0 S := Ioc_subset_Icc_self hs
  have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hs0 : 0 < s := hs.1
  have hΩ : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hz : ∀ x : Plane, ((t, x) : HPlane) ∈ slab T := fun x => ⟨ht, mem_univ x⟩
  have hA := h.contDiffOn_atS hsI
  have hus : ContDiffOn ℝ ∞ u (slab T) := hu.1.mono (slab_subset_closed T)
  choose d hd hdle using fun J : Fin n → Fin 2 =>
    hasDerivAt_word h hT hS hsI hu (List.ofFn J) ht
  -- the derivative of the energy
  have hE : paraEnergy n A s u = fun r => s ^ n * ∑ J : Fin n → Fin 2,
      ∫ x : Plane, ‖covP (paraPot A s) u (List.ofFn J) (r, x)‖ ^ 2 := by
    funext r
    unfold paraEnergy covSq
    simp only [iterCovD_slice_paraPot]
  have hder : HasDerivAt (paraEnergy n A s u) (s ^ n * ∑ J, d J) t := by
    rw [hE]
    exact (HasDerivAt.fun_sum fun J _ => hd J).const_mul _
  refine ⟨hder.differentiableAt, ?_⟩
  rw [hder.deriv]
  -- the norms
  set N := paraOp (A.atS s) u with hN
  set a : (Fin n → Fin 2) → ℝ := fun J =>
    l2N (fun x => covP (paraPot A s) u (List.ofFn J) (t, x)) with ha
  set b : (Fin n → Fin 2) → ℝ := fun J =>
    l2N (fun x => paraOp (A.atS s) (covP (paraPot A s) u (List.ofFn J)) (t, x)) with hb
  set w : ℝ≥0∞ := ENNReal.ofReal (s ^ ((n : ℝ) / 2)) with hw
  have hsw : ENNReal.ofReal (s ^ n) = w * w := by
    rw [hw, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _), ← Real.rpow_add hs0, add_halves,
      Real.rpow_natCast]
  set Nu := scaledNorm (A.slice t s) s n (sl u t) with hNu
  set NN := scaledNorm (A.slice t s) s n (sl N t) with hNN
  set Le := scaledNormLe (A.slice t s) s n (sl u t) with hLe
  set Q := cSharp S X φ t s with hQ
  set comm : (Fin n → Fin 2) → Plane → ℂ := fun J x =>
    paraOp (A.atS s) (iterCovD (A.atS s) ex (List.ofFn J) u) (t, x) -
      iterCovD (A.atS s) ex (List.ofFn J) (paraOp (A.atS s) u) (t, x) with hcomm
  have hlow : w * ∑ J, eLpNorm (comm J) 2 volume ≤ C * (Q * Le) :=
    hC T S A φ X u t s hS h hus ht hs
  have hau : ∀ J, ENNReal.ofReal (a J) = eLpNorm (fun x =>
      covP (paraPot A s) u (List.ofFn J) (t, x)) 2 volume := fun J =>
    ENNReal.ofReal_toReal
      (((h.hinfPath_covPara hT hS hsI hu _).slice hT t ht').2 []).eLpNorm_lt_top.ne
  have hNu' : Nu = w * ∑ J, ENNReal.ofReal (a J) := by
    rw [hNu, scaledNorm, planeNorm, hw]
    simp only [iterCovD_slice_paraPot, hau]
  have haNu : ∀ J, w * ENNReal.ofReal (a J) ≤ Nu := fun J => by
    rw [hNu']
    exact mul_le_mul_right (Finset.single_le_sum (f := fun J => ENNReal.ofReal (a J))
      (fun _ _ => zero_le) (Finset.mem_univ J)) _
  have hbJ : ∀ J, ENNReal.ofReal (b J) ≤
      eLpNorm (iterCovD (A.slice t s) e (List.ofFn J) (sl N t)) 2 volume +
        eLpNorm (comm J) 2 volume := by
    intro J
    refine ENNReal.ofReal_toReal_le.trans ?_
    have e1 : (fun x => paraOp (A.atS s) (covP (paraPot A s) u (List.ofFn J)) (t, x)) =
        fun x => iterCovD (A.slice t s) e (List.ofFn J) (sl N t) x + comm J x := by
      funext x
      have e2 : EqOn (covP (paraPot A s) u (List.ofFn J))
          (iterCovD (A.atS s) ex (List.ofFn J) u) (slab T) :=
        (h.iterCovD_atS_eqOn hT hS hsI hu (List.ofFn J)).symm
      have e3 : paraOp (A.atS s) (covP (paraPot A s) u (List.ofFn J)) (t, x) =
          paraOp (A.atS s) (iterCovD (A.atS s) ex (List.ofFn J) u) (t, x) := by
        have h1 := e2.eventuallyEq_of_mem (hΩ.mem_nhds (hz x))
        unfold paraOp
        rw [covD_congr_of_eventuallyEq h1, covLap_congr_of_eventuallyEq h1]
      have hNs : ContDiffOn ℝ ∞ N (slab T) :=
        (contDiffOn_const.mul (contDiffOn_covD hΩ hA hus es)).add
          (ContDiffOn.sum fun j _ => contDiffOn_covD hΩ hA
            (contDiffOn_covD hΩ hA hus (ex j)) (ex j))
      have e4 : iterCovD (A.atS s) ex (List.ofFn J) N (t, x) =
          iterCovD (A.slice t s) e (List.ofFn J) (sl N t) x :=
        iterCovD_slice hA hNs ht (List.ofFn J) x
      rw [e3, ← e4, hcomm]
      simp only [hN]
      ring
    rw [e1]
    exact eLpNorm_add_le one_le_two
  have hsumb : w * ∑ J, ENNReal.ofReal (b J) ≤ NN + C * (Q * Le) := by
    refine (mul_le_mul_right (Finset.sum_le_sum fun J _ => hbJ J) w).trans ?_
    rw [Finset.sum_add_distrib, mul_add]
    exact add_le_add le_rfl hlow
  have hNuLe : Nu ≤ Le := Finset.single_le_sum
    (f := fun m => scaledNorm (A.slice t s) s m (sl u t)) (fun _ _ => zero_le)
    (Finset.self_mem_range_succ n)
  have habs : |s ^ n * ∑ J, d J| ≤ s ^ n * ∑ J, 2 * (a J * b J) := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hs0.le n)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hs0.le n)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J _ => ?_)
    rw [← mul_assoc]
    exact hdle J
  have ha0 : ∀ J, 0 ≤ a J := fun J => l2N_nonneg _
  have hb0 : ∀ J, 0 ≤ b J := fun J => l2N_nonneg _
  have hstep : ENNReal.ofReal |s ^ n * ∑ J, d J| ≤
      2 * ∑ J, (w * ENNReal.ofReal (a J)) * (w * ENNReal.ofReal (b J)) := by
    refine (ENNReal.ofReal_le_ofReal habs).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (pow_nonneg hs0.le n), hsw,
      ENNReal.ofReal_sum_of_nonneg fun J _ => mul_nonneg zero_le_two (mul_nonneg (ha0 J) (hb0 J)),
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul (ha0 J), ENNReal.ofReal_ofNat]
    ring
  refine hstep.trans ?_
  have h2 : ∑ J, (w * ENNReal.ofReal (a J)) * (w * ENNReal.ofReal (b J)) ≤
      Nu * (NN + C * (Q * Le)) := by
    refine (Finset.sum_le_sum fun J _ => mul_le_mul_left (haNu J) _).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact mul_le_mul_right hsumb _
  refine (mul_le_mul_right h2 2).trans ?_
  rw [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_ofNat, mul_assoc]
  refine mul_le_mul_right ?_ 2
  have h3 : Nu * (C * (Q * Le)) ≤ C * (Q * Le ^ 2) := by
    refine (mul_le_mul_left hNuLe _).trans (le_of_eq ?_)
    ring
  calc Nu * (NN + C * (Q * Le)) = Nu * NN + Nu * (C * (Q * Le)) := mul_add _ _ _
    _ ≤ Nu * NN + C * (Q * Le ^ 2) := add_le_add le_rfl h3
    _ ≤ (1 + C) * (Nu * NN + Q * Le ^ 2) := by
      rw [add_mul, one_mul, mul_add (C : ℝ≥0∞)]
      exact add_le_add le_self_add le_add_self

end Magnetic
