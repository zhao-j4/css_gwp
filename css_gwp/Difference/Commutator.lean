module

public import css_gwp.Difference.Defs
public import css_gwp.Strichartz.Defs
import css_gwp.Difference.Commutator.Smoothing
import css_gwp.Difference.Equations.ParaOp
import css_gwp.Caloric.MagneticPotential
import css_gwp.Gauge.Differences.AtDiff
import css_gwp.Gauge.Bounds.ConnUniform
import css_gwp.Gauge.Potentials.DivX
import css_gwp.Tension.Main.Slices
import css_gwp.Tension.Main.Transfer
import css_gwp.Tension.TimeRegularity.Elec
import css_gwp.Paradifferential.Box.Slices
import css_gwp.Energy.Shift
import css_gwp.Energy.Fields.Slab
import css_gwp.Strichartz.LowHigh.Fields
import css_gwp.Magnetic.Covariant.Iterated
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Section 10: the commutator of `δ` with `i𝐃_t + 𝐃^j𝐃_j`

`commutator_diff`: the difference of the two paradifferential operators applied to `𝐃'_J φ'`, in
`L²_{ds/s} L²_x` and at `s = S`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- `‖f g‖₂ ≤ ‖f‖_∞ ‖g‖₂` for a real `f` and a complex `g`. -/
private theorem comm_eLpNorm_top_two {f : Plane → ℝ} {g : Plane → ℂ} (hf : Continuous f)
    (hg : Continuous g) :
    eLpNorm (fun x => (f x : ℂ) * g x) 2 volume ≤ eLpNorm f ⊤ volume * eLpNorm g 2 volume := by
  have h := eLpNorm_smul_le_mul_eLpNorm (μ := (volume : Measure Plane)) (p := ⊤) (q := 2) (r := 2)
    hf.aestronglyMeasurable hg.aestronglyMeasurable
  have e1 : (fun x => (f x : ℂ) * g x) = f • g := by
    funext x
    simp [Complex.real_smul]
  rw [e1]
  exact h

/-- The `L²` estimate of the four terms of the commutator. -/
private theorem comm_four_terms {a b : Plane → ℝ} {w : Plane → ℂ} {d : Fin 2 → Plane → ℝ}
    {wj : Fin 2 → Plane → ℂ} (ha : Continuous a) (hb : Continuous b) (hw : Continuous w)
    (hd : ∀ j, Continuous (d j)) (hwj : ∀ j, Continuous (wj j)) {α β γ U N N' P : ℝ≥0∞}
    (hα : eLpNorm a 2 volume ≤ α) (hβ : eLpNorm b 2 volume ≤ β)
    (hγ : ∑ j, eLpNorm (d j) ⊤ volume ≤ γ) (hU : ∀ j, eLpNorm (d j) ⊤ volume ≤ U)
    (hN : ∀ j, eLpNorm (wj j) 2 volume ≤ N) (hN' : eLpNorm w 2 volume ≤ N')
    (hP : eLpNorm w ⊤ volume ≤ P) :
    eLpNorm (fun x => (a x : ℂ) * w x - 2 * Complex.I * ∑ j, (d j x : ℂ) * wj j x -
        Complex.I * (b x : ℂ) * w x - ((∑ j, d j x ^ 2 : ℝ) : ℂ) * w x) 2 volume ≤
      (α + β + γ * (2 + U)) * (P + N + N') := by
  set T₁ : Plane → ℂ := fun x => (a x : ℂ) * w x with hT₁
  set T₂ : Fin 2 → Plane → ℂ := fun j x => (d j x : ℂ) * wj j x with hT₂
  set T₃ : Plane → ℂ := fun x => (b x : ℂ) * w x with hT₃
  set T₄ : Fin 2 → Plane → ℂ := fun j x => (d j x : ℂ) * ((d j x : ℂ) * w x) with hT₄
  have e : (fun x => (a x : ℂ) * w x - 2 * Complex.I * ∑ j, (d j x : ℂ) * wj j x -
        Complex.I * (b x : ℂ) * w x - ((∑ j, d j x ^ 2 : ℝ) : ℂ) * w x) =
      T₁ - (2 * Complex.I) • (∑ j, T₂ j) - Complex.I • T₃ - ∑ j, T₄ j := by
    funext x
    simp only [hT₁, hT₂, hT₃, hT₄, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two,
      Pi.add_apply]
    push_cast
    ring
  have h1 : eLpNorm T₁ 2 volume ≤ α * P :=
    (eLpNorm_real_mul_2top ha hw).trans (mul_le_mul' hα hP)
  have h3 : eLpNorm T₃ 2 volume ≤ β * P :=
    (eLpNorm_real_mul_2top hb hw).trans (mul_le_mul' hβ hP)
  have h2 : eLpNorm (∑ j, T₂ j) 2 volume ≤ γ * N := by
    refine (eLpNorm_sum_le one_le_two).trans ?_
    refine (Finset.sum_le_sum fun j _ => (comm_eLpNorm_top_two (hd j) (hwj j)).trans
      (mul_le_mul' le_rfl (hN j))).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul' hγ le_rfl
  have h4 : eLpNorm (∑ j, T₄ j) 2 volume ≤ γ * (U * N') := by
    refine (eLpNorm_sum_le one_le_two).trans ?_
    have hj : ∀ j, eLpNorm (T₄ j) 2 volume ≤ eLpNorm (d j) ⊤ volume * (U * N') := fun j => by
      have hc : Continuous fun x => (d j x : ℂ) * w x :=
        (Complex.continuous_ofReal.comp (hd j)).mul hw
      exact (comm_eLpNorm_top_two (hd j) hc).trans (mul_le_mul' le_rfl
        ((comm_eLpNorm_top_two (hd j) hw).trans (mul_le_mul' (hU j) hN')))
    refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul' hγ le_rfl
  have h2' : eLpNorm ((2 * Complex.I) • (∑ j, T₂ j)) 2 volume ≤ 2 * (γ * N) := by
    rw [eLpNorm_const_smul]
    refine mul_le_mul' (le_of_eq ?_) h2
    rw [eNorm_mul, eNorm_eq_nnNorm, eNorm_eq_nnNorm, Complex.nnNorm_I]
    simp
  have h3' : eLpNorm (Complex.I • T₃) 2 volume ≤ β * P := by
    rw [eLpNorm_const_smul]
    have hI : ‖Complex.I‖ₑ = 1 := by
      rw [eNorm_eq_nnNorm, Complex.nnNorm_I, ENNReal.coe_one]
    rw [hI, one_mul]
    exact h3
  rw [e]
  refine (eLpNorm_sub_le one_le_two).trans ?_
  refine (add_le_add ((eLpNorm_sub_le one_le_two).trans
    (add_le_add ((eLpNorm_sub_le one_le_two).trans (add_le_add h1 h2')) h3')) h4).trans ?_
  have hP' : P ≤ P + N + N' := le_self_add.trans le_self_add
  have hNle : N ≤ P + N + N' := le_add_self.trans le_self_add
  have hN'' : N' ≤ P + N + N' := le_add_self
  refine (add_le_add (add_le_add (add_le_add (mul_le_mul' le_rfl hP')
    (mul_le_mul' le_rfl (mul_le_mul' le_rfl hNle))) (mul_le_mul' le_rfl hP'))
    (mul_le_mul' le_rfl (mul_le_mul' le_rfl hN''))).trans_eq ?_
  ring

/-! ### The potentials -/

/-- `log(S/s₀) ≥ 1` for `s₀ < S/1000`. -/
private lemma comm_one_le_log {S s₀ : ℝ} (hS : 0 < S) (hs₀ : 0 < s₀) (hs₀S : s₀ < S / 1000) :
    1 ≤ Real.log (S / s₀) := by
  have h1 : (1000 : ℝ) ≤ S / s₀ := by
    rw [le_div_iff₀ hs₀]
    rw [lt_div_iff₀ (by norm_num)] at hs₀S
    linarith
  rw [Real.le_log_iff_exp_le (by positivity)]
  linarith [Real.exp_one_lt_d9]

/-- In the Coulomb caloric-temporal gauge, `‖A_j(t, s)‖_∞ ≲ 1 + t`. -/
private theorem comm_pot_top {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) : ∃ K : ℝ≥0,
    ∀ (T : ℝ) (B : DConn) (f : DSpace → ℂ) (Y : ℝ → ℝ → FEConfig) (t : ℝ),
    IsSmoothDP lam T S B f Y → IsCaloricTemporal T S B → (∀ x, B.divX 0 S x = 0) →
    t ∈ Ioo 0 T → ∀ s ∈ Icc 0 S, ∀ j,
      eLpNorm (B.pot t s j) ⊤ volume ≤ K * ENNReal.ofReal (1 + t) := by
  obtain ⟨Kc, hun⟩ := conn_uniform hlam hS
  refine ⟨Kc, fun T B f Y t hY hB hd ht s hs j => ?_⟩
  have hsub : dboxClosed t S ⊆ dboxClosed T S := fun z hz =>
    ⟨hz.1, Icc_subset_Icc_right ht.2.le hz.2.1, hz.2.2⟩
  have hres : IsCaloricTemporal t S B :=
    ⟨fun z hz => hB.caloric z (hsub hz),
      fun r hr x => hB.temporal r (Icc_subset_Icc_right ht.2.le hr) x⟩
  refine le_trans ?_ (hun t B f Y t s ht.1 (hY.mono_time ht.1 ht.2.le) hres hd
    ⟨ht.1.le, le_rfl⟩ hs)
  exact (Finset.single_le_sum (f := fun k => eLpNorm (B.pot t s k) ⊤ volume)
    (fun _ _ => zero_le) (Finset.mem_univ j)).trans le_self_add

/-- The potentials `A_j(t, s)` are smooth in `x`. -/
private lemma comm_pot_contDiff {lam T S t s : ℝ} {B : DConn} {f : DSpace → ℂ}
    {Y : ℝ → ℝ → FEConfig} (hY : IsSmoothDP lam T S B f Y) (ht : t ∈ Icc 0 T)
    (hs : s ∈ Icc 0 S) (j : Fin 2) : ContDiff ℝ ∞ (B.pot t s j) :=
  contDiff_slice_box (hY.smooth_A.clm_apply (contDiffOn_const (c := dx j))) hs ht

/-- `div δA_x(t, S)` is continuous. -/
private lemma comm_div_continuous {lam T S t : ℝ} {A A' : DConn} {φ φ' : DSpace → ℂ}
    {X X' : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X)
    (h' : IsSmoothDP lam T S A' φ' X') (hS : 0 < S) (ht : t ∈ Icc 0 T) :
    Continuous fun x => A.divX t S x - A'.divX t S x := by
  have h1 : ∀ (B : DConn) (f : DSpace → ℂ) (Y : ℝ → ℝ → FEConfig),
      IsSmoothDP lam T S B f Y → Continuous (B.divX t S) := by
    intro B f Y hY
    exact continuous_finsetSum _ fun j _ => ((comm_pot_contDiff hY ht
      (right_mem_Icc.2 hS.le) j).continuous_fderiv (by simp)).clm_apply continuous_const
  exact (h1 A φ X h).sub (h1 A' φ' X' h')

/-- `‖div δA_x(t, S)‖₂` is controlled by the weak distance. -/
private lemma comm_div_le {lam T S t : ℝ} {A A' : DConn} {φ φ' : DSpace → ℂ}
    {X X' : ℝ → ℝ → FEConfig} (h : IsSmoothDP lam T S A φ X)
    (h' : IsSmoothDP lam T S A' φ' X') (hS : 0 < S) (ht : t ∈ Icc 0 T) (N M : ℕ) :
    eLpNorm (fun x => A.divX t S x - A'.divX t S x) 2 volume ≤
      distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t)
        (dslice φ' t) := by
  have hSI : S ∈ Icc 0 S := right_mem_Icc.2 hS.le
  set d : Fin 2 → Plane → ℝ := fun j x => A.pot t S j x - A'.pot t S j x with hd
  have e1 : (fun x => A.divX t S x - A'.divX t S x) = ∑ j, iterD e [j] (d j) := by
    funext x
    rw [Finset.sum_apply]
    simp only [DConn.divX, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = fderiv ℝ (A.pot t S j - A'.pot t S j) x (e j)
    rw [fderiv_sub ((comm_pot_contDiff h ht hSI j).differentiable (by simp) x)
      ((comm_pot_contDiff h' ht hSI j).differentiable (by simp) x)]
    rfl
  have h1 : eLpNorm (fun x => A.divX t S x - A'.divX t S x) 2 volume ≤
      ∑ j, gradNorm (0 + 1) 2 (fun x => A.slice t S x (e j) - A'.slice t S x (e j)) := by
    rw [e1]
    refine (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun j _ => ?_)
    exact Finset.single_le_sum (f := fun I : Fin 1 → Fin 2 =>
      eLpNorm (iterD e (List.ofFn I) (d j)) 2 volume) (a := fun _ => j) (fun _ _ => zero_le)
      (Finset.mem_univ fun _ => j)
  refine h1.trans ?_
  refine (Finset.single_le_sum (f := fun m => ∑ k, gradNorm (m + 1) 2 fun x =>
    A.slice t S x (e k) - A'.slice t S x (e k)) (fun _ _ => zero_le)
    (Finset.mem_range.2 (Nat.succ_pos M))).trans ?_
  unfold distPathE0
  exact le_add_self.trans (le_add_self.trans le_self_add)

/-! ### The formula for the difference of the two operators -/

/-- The right-hand side of the formula for the difference of the two operators:
`δA_t w - 2i ∑_j δA_j 𝐃'_j w - i (div δA_x(S)) w - |δA_x|² w`, where `w = 𝐃'_J φ'`. -/
private noncomputable def commRHS (A A' : DConn) (B' : HConn) (ψ' : HPlane → ℂ)
    (J : List (Fin 2)) (t S s : ℝ) (x : Plane) : ℂ :=
  ((A (s, (t, x)) dt - A' (s, (t, x)) dt : ℝ) : ℂ) * iterCovD B' ex J ψ' (s, x) -
    2 * Complex.I * ∑ j, ((A.pot t s j x - A'.pot t s j x : ℝ) : ℂ) *
      iterCovD B' ex (j :: J) ψ' (s, x) -
    Complex.I * ((A.divX t S x - A'.divX t S x : ℝ) : ℂ) * iterCovD B' ex J ψ' (s, x) -
    ((∑ j, (A.pot t s j x - A'.pot t s j x) ^ 2 : ℝ) : ℂ) * iterCovD B' ex J ψ' (s, x)

/-- The difference of the two operators applied to `𝐃'_J φ'` is `commRHS`. -/
private lemma comm_formula {lam T S t s : ℝ} {A A' : DConn} {φ φ' : DSpace → ℂ}
    {X X' : ℝ → ℝ → FEConfig} {B' : HConn} {ψ' : HPlane → ℂ}
    (h : IsSmoothDP lam T S A φ X) (h' : IsSmoothDP lam T S A' φ' X')
    (hA : IsCaloricTemporal T S A) (hA' : IsCaloricTemporal T S A')
    (heq' : IsSliceEq S B' ψ' (A'.slice t) (dslice φ' t)) (hS : 0 < S) (ht : t ∈ Ioo 0 T)
    (hs : s ∈ Ioc 0 S) (J : List (Fin 2)) :
    (fun x => paraOp (A.atS s) (covPath A' φ' s J) (t, x) -
        paraOp (A'.atS s) (covPath A' φ' s J) (t, x)) = commRHS A A' B' ψ' J t S s := by
  funext x
  have hT : 0 < T := ht.1.trans ht.2
  have ht' := Ioo_subset_Icc_self ht
  have hsI : s ∈ Icc 0 S := ⟨hs.1.le, hs.2⟩
  have hΩ : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hz : ((t, x) : HPlane) ∈ slab T := ⟨ht, mem_univ x⟩
  have hmaps : MapsTo (fun w : HPlane => ((s, w) : DSpace)) (slab T) (dboxClosed T S) :=
    fun w hw => ⟨hsI, Ioo_subset_Icc_self hw.1, hw.2⟩
  have hf : ContDiffOn ℝ ∞ (fun w => φ' (s, w)) (slab T) :=
    h'.smooth_φ.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmaps
  have hBs := h'.contDiffOn_atS hsI
  have heqon : ∀ K, EqOn (covPath A' φ' s K) (iterCovD (A'.atS s) ex K fun w => φ' (s, w))
      (slab T) := fun K => h'.covPath_eqOn hsI K
  have hus : ContDiffOn ℝ ∞ (covPath A' φ' s J) (slab T) :=
    (contDiffOn_iterCovD hΩ hBs hf ex J).congr (heqon _)
  have hcov : ∀ K : List (Fin 2), covPath A' φ' s K (t, x) = iterCovD B' ex K ψ' (s, x) :=
    fun K => (heq'.iterCovD_eq hs K x).symm
  have hj : ∀ j, covD (A'.atS s) (ex j) (covPath A' φ' s J) (t, x) =
      iterCovD B' ex (j :: J) ψ' (s, x) := by
    intro j
    rw [← hcov, heqon (j :: J) hz]
    exact covD_congr_of_eventuallyEq ((heqon _).eventuallyEq_of_mem (hΩ.mem_nhds hz)) _ _
  have hdv : ∀ (B₀ : DConn) (f : DSpace → ℂ) (Y : ℝ → ℝ → FEConfig),
      IsSmoothDP lam T S B₀ f Y → IsCaloricTemporal T S B₀ →
      B₀.divX t s x = B₀.divX t S x := fun B₀ f Y hY hB₀ =>
    hY.divX_eq hT hS hB₀.caloric ht' hsI x
  rw [h.paraOp_sub h' hsI hus ht]
  simp only [hj, commRHS, hcov, hdv A φ X h hA, hdv A' φ' X' h' hA']

/-- `commRHS` is continuous in `(s, x)`. -/
private lemma comm_rhs_continuousOn {lam T S t : ℝ} {A A' : DConn} {φ φ' : DSpace → ℂ}
    {X X' : ℝ → ℝ → FEConfig} {B' : HConn} {ψ' : HPlane → ℂ}
    (h : IsSmoothDP lam T S A φ X) (h' : IsSmoothDP lam T S A' φ' X') (hS : 0 < S)
    (ht : t ∈ Icc 0 T)
    (hword : ∀ K, ContinuousOn (fun z => iterCovD B' ex K ψ' z) (slab S)) (J : List (Fin 2)) :
    ContinuousOn (fun z : HPlane => commRHS A A' B' ψ' J t S z.1 z.2) (slab S) := by
  have hac : ∀ (B : DConn) (f : DSpace → ℂ) (Y : ℝ → ℝ → FEConfig),
      IsSmoothDP lam T S B f Y →
      ContinuousOn (fun z : HPlane => B (z.1, (t, z.2))) (slab S) := by
    intro B f Y hY
    refine hY.smooth_A.continuousOn.comp ?_ fun z hz =>
      ⟨Ioo_subset_Icc_self hz.1, ht, mem_univ _⟩
    exact (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
  have hac' : ContinuousOn (fun z : HPlane =>
      ((A (z.1, (t, z.2)) dt - A' (z.1, (t, z.2)) dt : ℝ) : ℂ)) (slab S) :=
    Complex.continuous_ofReal.comp_continuousOn
      (((hac A φ X h).clm_apply continuousOn_const).sub
        ((hac A' φ' X' h').clm_apply continuousOn_const))
  have hdc : ∀ j, ContinuousOn (fun z : HPlane => A.pot t z.1 j z.2 - A'.pot t z.1 j z.2)
      (slab S) := fun j =>
    ((hac A φ X h).clm_apply (continuousOn_const (c := dx j))).sub
      ((hac A' φ' X' h').clm_apply (continuousOn_const (c := dx j)))
  have hdc' : ∀ j, ContinuousOn (fun z : HPlane =>
      ((A.pot t z.1 j z.2 - A'.pot t z.1 j z.2 : ℝ) : ℂ)) (slab S) := fun j =>
    Complex.continuous_ofReal.comp_continuousOn (hdc j)
  have hbc' : ContinuousOn (fun z : HPlane =>
      ((A.divX t S z.2 - A'.divX t S z.2 : ℝ) : ℂ)) (slab S) :=
    (Complex.continuous_ofReal.comp
      ((comm_div_continuous h h' hS ht).comp continuous_snd)).continuousOn
  refine (((hac'.mul (hword _)).sub (continuousOn_const.mul
    (continuousOn_finsetSum _ fun j _ => (hdc' j).mul (hword _)))).sub
    ((continuousOn_const.mul hbc').mul (hword _))).sub ?_
  exact (Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_finsetSum _ fun j _ => (hdc j).pow 2)).mul (hword _)

/-! ### The estimates -/

/-- The jets of the flow are continuous on the slab. -/
private lemma comm_word_continuousOn {S : ℝ} {B : HConn} {ψ : HPlane → ℂ}
    {a : ℝ → Plane → Plane →L[ℝ] ℝ} {u : ℝ → Plane → ℂ} (heq : IsSliceGauge S B ψ a u)
    (K : List (Fin 2)) : ContinuousOn (fun z => iterCovD B ex K ψ z) (slab S) := by
  obtain ⟨T, hST, hB, hψ⟩ := heq.flow
  exact (contDiffOn_iterCovD (isOpen_Ioo.prod isOpen_univ) hB hψ ex K).continuousOn.mono
    (prod_mono (Ioo_subset_Ioo_right hST.le) Subset.rfl)

/-- The weight of the flow is measurable in `s`. -/
private lemma comm_weight_aemeasurable {S : ℝ} {B : HConn} {ψ : HPlane → ℂ}
    {a : ℝ → Plane → Plane →L[ℝ] ℝ} {u : ℝ → Plane → ℂ} (heq : IsSliceGauge S B ψ a u)
    (n : ℕ) : AEMeasurable (commWeight B n ψ) (volume.restrict (Ioo 0 S)) := by
  obtain ⟨T, hST, hB, hψ⟩ := heq.flow
  have hslab : slab S ⊆ slab T := prod_mono (Ioo_subset_Ioo_right hST.le) Subset.rfl
  have hm : ∀ (α : ℝ) (k : ℕ) (p : ℝ≥0∞),
      AEMeasurable (parNorm B α k p ψ) (volume.restrict (Ioo 0 S)) := fun α k p =>
    aemeasurable_parNorm (hB.mono hslab) (hψ.mono hslab) α k p
  exact ((hm _ _ _).add (hm _ _ _)).add (hm _ _ _)

/-- The weight of the flow in terms of the norms of the planar fields. -/
private lemma comm_weight_eq {S s : ℝ} {B : HConn} {ψ : HPlane → ℂ}
    {a : ℝ → Plane → Plane →L[ℝ] ℝ} {u : ℝ → Plane → ℂ} (heq : IsSliceGauge S B ψ a u)
    (hs : s ∈ Ioc 0 S) (n : ℕ) :
    commWeight B n ψ s = ENNReal.ofReal (s ^ (((n : ℝ) + 1) / 2)) *
      (planeNorm (a s) (n + 1) ⊤ (u s) + planeNorm (a s) (n + 2) 2 (u s) +
        planeNorm (a s) (n + 1) 2 (u s)) := by
  have e1 : (0 : ℝ) + ((n + 1 : ℕ) : ℝ) / 2 = ((n : ℝ) + 1) / 2 := by
    push_cast; ring
  have e2 : -(1 / 2 : ℝ) + ((n + 2 : ℕ) : ℝ) / 2 = ((n : ℝ) + 1) / 2 := by
    push_cast; ring
  unfold commWeight
  rw [heq.parNorm_eq hs, heq.parNorm_eq hs, heq.parNorm_eq hs]
  unfold pathNorm
  rw [e1, e2, mul_add, mul_add]

/-- The estimate at one heat-time: bounds for `δA_t`, `div δA_x(S)` and `δA_x` give a bound for
`commRHS` by the weight of the flow. -/
private lemma comm_slice {lam T S t s : ℝ} {n : ℕ} {A A' : DConn} {φ φ' : DSpace → ℂ}
    {X X' : ℝ → ℝ → FEConfig} {B' : HConn} {ψ' : HPlane → ℂ}
    (h : IsSmoothDP lam T S A φ X) (h' : IsSmoothDP lam T S A' φ' X') (hS : 0 < S)
    (ht : t ∈ Icc 0 T) (heq' : IsSliceEq S B' ψ' (A'.slice t) (dslice φ' t))
    (hs : s ∈ Ioc 0 S) (J : Fin (n + 1) → Fin 2) {α β γ U c : ℝ≥0∞}
    (hα : eLpNorm (fun x => A (s, (t, x)) dt - A' (s, (t, x)) dt) 2 volume ≤ α)
    (hβ : eLpNorm (fun x => A.divX t S x - A'.divX t S x) 2 volume ≤ β)
    (hγ : ∑ j, eLpNorm (fun x => A.pot t s j x - A'.pot t s j x) ⊤ volume ≤ γ)
    (hU : ∀ j, eLpNorm (fun x => A.pot t s j x - A'.pot t s j x) ⊤ volume ≤ U)
    (hc : α + β + γ * (2 + U) ≤ c) :
    ENNReal.ofReal (s ^ (((n : ℝ) + 1) / 2)) *
        eLpNorm (commRHS A A' B' ψ' (List.ofFn J) t S s) 2 volume ≤
      c * commWeight B' n ψ' s := by
  have hsI : s ∈ Icc 0 S := ⟨hs.1.le, hs.2⟩
  obtain ⟨T', hST', hB', hψ'⟩ := heq'.flow
  have hsT : s ∈ Ioo 0 T' := ⟨hs.1, hs.2.trans_lt hST'⟩
  set word : List (Fin 2) → Plane → ℂ := fun K x => iterCovD B' ex K ψ' (s, x) with hword
  have hwc : ∀ K, Continuous (word K) := fun K =>
    (contDiffOn_iterCovD (isOpen_Ioo.prod isOpen_univ) hB' hψ' ex K).continuousOn.comp_continuous
      (Continuous.prodMk_right s) fun x => ⟨hsT, mem_univ x⟩
  have hwn : ∀ (K : List (Fin 2)) (p : ℝ≥0∞), eLpNorm (word K) p volume =
      eLpNorm (iterCovD (A'.slice t s) e K (dslice φ' t s)) p volume := fun K p =>
    congrArg (fun g => eLpNorm g p volume) (funext fun x => heq'.iterCovD_eq hs K x)
  have hsingle : ∀ p : ℝ≥0∞, eLpNorm (word (List.ofFn J)) p volume ≤
      planeNorm (A'.slice t s) (n + 1) p (dslice φ' t s) := fun p => by
    rw [hwn]
    exact Finset.single_le_sum (f := fun I : Fin (n + 1) → Fin 2 =>
      eLpNorm (iterCovD (A'.slice t s) e (List.ofFn I) (dslice φ' t s)) p volume)
      (fun _ _ => zero_le) (Finset.mem_univ J)
  have hsucc : ∀ j, eLpNorm (word (j :: List.ofFn J)) 2 volume ≤
      planeNorm (A'.slice t s) (n + 2) 2 (dslice φ' t s) := fun j => by
    rw [hwn, ← List.ofFn_cons]
    exact Finset.single_le_sum (f := fun I : Fin (n + 2) → Fin 2 =>
      eLpNorm (iterCovD (A'.slice t s) e (List.ofFn I) (dslice φ' t s)) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ (Fin.cons j J : Fin (n + 2) → Fin 2))
  have hdcont : ∀ j, Continuous fun x => A.pot t s j x - A'.pot t s j x := fun j =>
    (comm_pot_contDiff h ht hsI j).continuous.sub (comm_pot_contDiff h' ht hsI j).continuous
  have hacont : Continuous fun x => A (s, (t, x)) dt - A' (s, (t, x)) dt := by
    have hin : Continuous fun x : Plane => ((s, (t, x)) : DSpace) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    have h1 : ∀ (B : DConn) (f : DSpace → ℂ) (Y : ℝ → ℝ → FEConfig),
        IsSmoothDP lam T S B f Y → Continuous fun x => B (s, (t, x)) dt := fun B f Y hY =>
      (hY.smooth_A.continuousOn.comp_continuous hin
        fun x => ⟨hsI, ht, mem_univ x⟩).clm_apply continuous_const
    exact (h1 A φ X h).sub (h1 A' φ' X' h')
  have hmain := comm_four_terms (w := word (List.ofFn J))
    (wj := fun j => word (j :: List.ofFn J)) hacont (comm_div_continuous h h' hS ht) (hwc _)
    hdcont (fun j => hwc _) hα hβ hγ hU hsucc (hsingle 2) (hsingle ⊤)
  rw [comm_weight_eq heq'.toIsSliceGauge hs, mul_left_comm]
  exact mul_le_mul' le_rfl (hmain.trans (mul_le_mul' hc le_rfl))

/-- Passage from the estimate at one heat-time to the norm in `L²_{ds/s}` and at `s = S`. -/
private lemma comm_conclude {S r : ℝ} (hS : 0 < S) {G : ℝ → Plane → ℂ}
    (hGc : ContinuousOn (fun z : HPlane => G z.1 z.2) (slab S)) {W : ℝ → ℝ≥0∞}
    (hWm : AEMeasurable W (volume.restrict (Ioo 0 S))) {c Cf : ℝ≥0∞} (hc : c ≠ ⊤)
    (key : ∀ s ∈ Ioc 0 S, ENNReal.ofReal (s ^ r) * eLpNorm (G s) 2 volume ≤ c * W s)
    (h1 : scaleNorm (Ioo 0 S) 2 W ≤ Cf) (h2 : W S ≤ Cf) :
    scaleNorm (Ioo 0 S) 2 (fun s => ENNReal.ofReal (s ^ r) * eLpNorm (G s) 2 volume) +
      eLpNorm (G S) 2 volume ≤ c * Cf * (1 + ((S ^ r)⁻¹.toNNReal : ℝ≥0∞)) := by
  set w₀ : ℝ≥0 := (S ^ r)⁻¹.toNNReal with hw₀
  have hL2 : scaleNorm (Ioo 0 S) 2 (fun s => ENNReal.ofReal (s ^ r) *
      eLpNorm (G s) 2 volume) ≤ c * Cf := by
    have hFm : AEMeasurable (fun s => ENNReal.ofReal (s ^ r) * eLpNorm (G s) 2 volume)
        (volume.restrict (Ioo 0 S)) :=
      (by fun_prop : Measurable fun s : ℝ => ENNReal.ofReal (s ^ r)).aemeasurable.mul
        (aemeasurable_sliceNorm (f := fun z => G z.1 z.2) hGc 2)
    have hcc : c = (c.toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hc).symm
    refine (scaleNorm_mono measurableSet_Ioo (g := fun s => c * W s) hFm
      fun s hs => key s (Ioo_subset_Ioc_self hs)).trans ?_
    rw [hcc]
    exact (scaleNorm_const_mul_le _ hWm).trans (mul_le_mul' le_rfl h1)
  have hend : eLpNorm (G S) 2 volume ≤ c * Cf * w₀ := by
    have hr0 : 0 < S ^ r := Real.rpow_pos_of_pos hS _
    have h3 := (key S ⟨hS, le_rfl⟩).trans (mul_le_mul' le_rfl h2)
    have h4 : (w₀ : ℝ≥0∞) * ENNReal.ofReal (S ^ r) = 1 := by
      change ENNReal.ofReal (S ^ r)⁻¹ * ENNReal.ofReal (S ^ r) = 1
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hr0.le), inv_mul_cancel₀ hr0.ne',
        ENNReal.ofReal_one]
    calc eLpNorm (G S) 2 volume
        = w₀ * (ENNReal.ofReal (S ^ r) * eLpNorm (G S) 2 volume) := by
          rw [← mul_assoc, h4, one_mul]
      _ ≤ w₀ * (c * Cf) := mul_le_mul' le_rfl h3
      _ = c * Cf * w₀ := mul_comm _ _
  refine (add_le_add hL2 hend).trans_eq ?_
  ring

/-- **Section 10, the commutator estimate**: `[δ, i𝐃_t + 𝐃^j𝐃_j] (s^{1/2}𝐃)_J φ` in
`L²_{ds/s} L²_x`, and at `s = S`. -/
theorem commutator_diff {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (N : ℕ) {M : ℕ} (hM : 1 ≤ M)
    (n : ℕ) : ∃ C : ℝ≥0,
    ∀ (T : ℝ) (A A' : DConn) (φ φ' : DSpace → ℂ) (X X' : ℝ → ℝ → FEConfig)
    (t s₀ : ℝ) (J : Fin (n + 1) → Fin 2),
    IsSmoothDP lam T S A φ X → IsSmoothDP lam T S A' φ' X' →
    IsCaloricTemporal T S A → IsCaloricTemporal T S A' →
    (∀ x, A.divX 0 S x = 0) → (∀ x, A'.divX 0 S x = 0) →
    t ∈ Ioo 0 T → 0 < s₀ → s₀ < S / 1000 →
    scaleNorm (Ioo 0 S) 2 (fun s => ENNReal.ofReal (s ^ (((n : ℝ) + 1) / 2)) *
        eLpNorm (fun x => paraOp (A.atS s) (covPath A' φ' s (List.ofFn J)) (t, x) -
          paraOp (A'.atS s) (covPath A' φ' s (List.ofFn J)) (t, x)) 2 volume) +
      eLpNorm (fun x => paraOp (A.atS S) (covPath A' φ' S (List.ofFn J)) (t, x) -
          paraOp (A'.atS S) (covPath A' φ' S (List.ofFn J)) (t, x)) 2 volume ≤
      C * ENNReal.ofReal (1 + t) * ENNReal.ofReal (Real.log (S / s₀)) *
        (ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + distPathE0 N M S (X t 0) (X' t 0) (A.slice t)
          (A'.slice t) (dslice φ t) (dslice φ' t)) := by
  obtain ⟨Kat, hat⟩ := at_diff hlam hS N M
  obtain ⟨Ci, hinf⟩ := conn_diff_Linfty (S := S) hlam N hM
  obtain ⟨Kc, hunif⟩ := comm_pot_top hlam hS
  obtain ⟨Cf, hflow⟩ := comm_flow_bound hlam hS n
  set w₀ : ℝ≥0 := (S ^ (((n : ℝ) + 1) / 2))⁻¹.toNNReal with hw₀
  set K₀ : ℝ≥0 := Kat + 1 + Ci * (2 + 2 * Kc) with hK₀
  refine ⟨1 + K₀ * Cf * (1 + w₀), fun T A A' φ φ' X X' t s₀ J h h' hA hA' hdiv hdiv' ht hs₀
    hs₀S => ?_⟩
  have hT : 0 < T := ht.1.trans ht.2
  have ht' := Ioo_subset_Icc_self ht
  set D := distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t)
    (dslice φ' t) with hD
  set E := ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + D with hE
  set τ := ENNReal.ofReal (1 + t) with hτ
  set ℓ := Real.log (S / s₀) with hℓ
  have hℓ1 : 1 ≤ ℓ := comm_one_le_log hS hs₀ hs₀S
  set L := ENNReal.ofReal ℓ with hL
  have hL1 : 1 ≤ L := ENNReal.one_le_ofReal.2 hℓ1
  have hτ1 : 1 ≤ τ := ENNReal.one_le_ofReal.2 (by linarith [ht.1])
  -- Step 1: the case of infinite distance
  by_cases hEt : E = ⊤
  · have hC0 : ((1 + K₀ * Cf * (1 + w₀) : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
      rw [ENNReal.coe_ne_zero]
      exact (lt_of_lt_of_le zero_lt_one le_self_add).ne'
    have hτ0 : τ ≠ 0 := (lt_of_lt_of_le zero_lt_one hτ1).ne'
    have hL0 : L ≠ 0 := (lt_of_lt_of_le zero_lt_one hL1).ne'
    rw [hEt, ENNReal.mul_top (mul_ne_zero (mul_ne_zero hC0 hτ0) hL0)]
    exact le_top
  have htL : 1 ≤ τ * L := one_le_mul hτ1 hL1
  -- Step 2: the caloric extensions
  obtain ⟨B, ψ, hext, -, heq₀⟩ := h.exists_sliceGauge hlam hT hS ht'
  obtain ⟨B', ψ', hext', -, heq₀'⟩ := h'.exists_sliceGauge hlam hT hS ht'
  have heq := heq₀ hA.caloric
  have heq' := heq₀' hA'.caloric
  have hdist : distE0 N M S (X t 0) (X' t 0) B B' ψ ψ' = D := heq.distE0_eq heq' hS N M _ _
  have hpot : ∀ s ∈ Ioc 0 S, ∀ (j : Fin 2) (x : Plane),
      B (s, x) (ex j) - B' (s, x) (ex j) = A.pot t s j x - A'.pot t s j x := by
    intro s hs j x
    have h1 : sliceA B s x (e j) = B (s, x) (ex j) := rfl
    have h2 : sliceA B' s x (e j) = B' (s, x) (ex j) := rfl
    rw [← h1, ← h2, heq.eq_a s hs, heq'.eq_a s hs]
    rfl
  set c : ℝ≥0∞ := K₀ * τ * L * E with hc
  have hct : c ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    ENNReal.coe_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) hEt
  -- Step 3: the estimate at one heat-time
  have key : ∀ s ∈ Ioc 0 S, ENNReal.ofReal (s ^ (((n : ℝ) + 1) / 2)) *
      eLpNorm (commRHS A A' B' ψ' (List.ofFn J) t S s) 2 volume ≤ c * commWeight B' n ψ' s := by
    intro s hs
    have hsI : s ∈ Icc 0 S := ⟨hs.1.le, hs.2⟩
    -- the time component
    have hα : eLpNorm (fun x => A (s, (t, x)) dt - A' (s, (t, x)) dt) 2 volume ≤
        Kat * (τ * L) * E := by
      refine (hat T A A' φ φ' X X' t s s₀ h h' hA hA' ht hsI hs₀ hs₀S).trans ?_
      refine mul_le_mul' (mul_le_mul' le_rfl ?_) le_rfl
      refine (ENNReal.ofReal_le_ofReal ?_).trans (le_mul_of_one_le_left zero_le hτ1)
      exact (Real.rpow_le_rpow_of_exponent_le hℓ1 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _)
    -- the divergence
    have hβ : eLpNorm (fun x => A.divX t S x - A'.divX t S x) 2 volume ≤ 1 * (τ * L) * E := by
      rw [one_mul]
      exact ((comm_div_le h h' hS ht' N M).trans le_add_self).trans
        (le_mul_of_one_le_left zero_le htL)
    -- the spatial components
    have hγ : ∑ j, eLpNorm (fun x => A.pot t s j x - A'.pot t s j x) ⊤ volume ≤
        Ci * L * E := by
      have h1 := hinf (X t 0) (X' t 0) B B' ψ ψ' s₀ hext hext' hs₀ hs₀S
      rw [hdist] at h1
      have h2 := (le_supNorm (g := fun r => ∑ k, eLpNorm (fun x : Plane =>
        B (r, x) (ex k) - B' (r, x) (ex k)) ⊤ volume) (I := Ioc 0 S) hs).trans h1
      simp only [hpot s hs] at h2
      exact h2
    have hU : ∀ j, eLpNorm (fun x => A.pot t s j x - A'.pot t s j x) ⊤ volume ≤
        Kc * τ + Kc * τ := fun j =>
      (eLpNorm_sub_le le_top).trans (add_le_add (hunif T A φ X t h hA hdiv ht s hsI j)
        (hunif T A' φ' X' t h' hA' hdiv' ht s hsI j))
    have hcoef : (Kat : ℝ≥0∞) * (τ * L) * E + 1 * (τ * L) * E +
        Ci * L * E * (2 + (Kc * τ + Kc * τ)) ≤ c := by
      have h2 : (2 : ℝ≥0∞) + (Kc * τ + Kc * τ) ≤ (2 + 2 * Kc) * τ := by
        rw [add_mul, two_mul (Kc : ℝ≥0∞), add_mul (Kc : ℝ≥0∞)]
        exact add_le_add (le_mul_of_one_le_right zero_le hτ1) le_rfl
      refine (add_le_add le_rfl (mul_le_mul' le_rfl h2)).trans_eq ?_
      rw [hc, hK₀]
      push_cast
      ring
    exact comm_slice h h' hS ht' heq' hs J hα hβ hγ hU hcoef
  -- Step 4: integrate in `ds/s`
  obtain ⟨h1, h2⟩ := hflow (X' t 0) B' ψ' hext'
  have hform : ∀ s ∈ Ioc 0 S, (fun x => paraOp (A.atS s) (covPath A' φ' s (List.ofFn J)) (t, x) -
      paraOp (A'.atS s) (covPath A' φ' s (List.ofFn J)) (t, x)) =
        commRHS A A' B' ψ' (List.ofFn J) t S s := fun s hs =>
    comm_formula h h' hA hA' heq' hS ht hs _
  rw [hform S ⟨hS, le_rfl⟩, scaleNorm_Ioo_congr (g := fun s =>
    ENNReal.ofReal (s ^ (((n : ℝ) + 1) / 2)) *
      eLpNorm (commRHS A A' B' ψ' (List.ofFn J) t S s) 2 volume) fun s hs => by
        dsimp only
        rw [hform s (Ioo_subset_Ioc_self hs)]]
  refine (comm_conclude hS
    (comm_rhs_continuousOn h h' hS ht' (comm_word_continuousOn heq'.toIsSliceGauge) _)
    (comm_weight_aemeasurable heq'.toIsSliceGauge n) hct key h1 h2).trans ?_
  have e : c * Cf * (1 + w₀) = ((K₀ * Cf * (1 + w₀) : ℝ≥0) : ℝ≥0∞) * τ * L * E := by
    rw [hc]
    push_cast
    ring
  rw [← hw₀, e]
  exact mul_le_mul' (mul_le_mul' (mul_le_mul' (ENNReal.coe_le_coe.2 le_add_self) le_rfl) le_rfl)
    le_rfl

end Magnetic
