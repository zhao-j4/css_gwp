module

public import css_gwp.Gauge.Differences.Basic
import css_gwp.Picard.PathHelmholtz
import css_gwp.Picard.Energy.Basic
import css_gwp.Magnetic.Covariant.Iterated

/-!
# Proposition 7.6, (7.13): the time derivative of `‖∇δA_x(S)‖²_{H^M}`
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

open GaugeDiff

/-- The derivative of the squared `L²` norm of a real path in `C^∞_t H^∞_x`. -/
private theorem hasDerivAt_l2_sq {T : ℝ} (hT : 0 < T) {p : HPlane → ℝ} (hp : HinfPath T p)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ∃ d : ℝ,
      HasDerivAt (fun r => (eLpNorm (fun x => p (r, x)) 2 volume).toReal ^ 2) d t ∧
        ENNReal.ofReal |d| ≤ 2 * eLpNorm (fun x => p (t, x)) 2 volume *
          eLpNorm (fun x => tderiv T p (t, x)) 2 volume := by
  have htc := Ioo_subset_Icc_self ht
  have hmem : ∀ {q : HPlane → ℝ}, HinfPath T q → ∀ r ∈ Icc 0 T,
      MemLp (fun x => q (r, x)) 2 volume := fun hq r hr => (hq.slice hT r hr).2 []
  have hsq : ∀ r ∈ Icc 0 T, (eLpNorm (fun x => p (r, x)) 2 volume).toReal ^ 2 =
      ∫ x : Plane, ‖(p (r, x) : ℂ)‖ ^ 2 := by
    intro r hr
    have h := (hmem hp r hr).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
    have h0 : 0 ≤ ∫ x : Plane, ‖p (r, x)‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    rw [h, ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _), ← Real.rpow_natCast,
      ← Real.rpow_mul h0]
    norm_num
  have hd := (hp.clm Complex.ofRealCLM).hasDerivAt_sq hT t ht
  refine ⟨_, hd.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr using hsq r (Ioo_subset_Icc_self hr)
  have hz : ∀ x : Plane, ((t, x) : HPlane) ∈ slab T := fun x => ⟨ht, mem_univ x⟩
  have hint : ∀ x : Plane, (conj (Complex.ofRealCLM (p (t, x))) *
      fderiv ℝ (fun z => Complex.ofRealCLM (p z)) (t, x) es).re =
      p (t, x) * tderiv T p (t, x) := by
    intro x
    have hdp : DifferentiableAt ℝ p (t, x) :=
      (hp.1.contDiffAt (closedSlab_mem_nhds (hz x))).differentiableAt (by simp)
    have : fderiv ℝ (fun z => Complex.ofRealCLM (p z)) (t, x) =
        Complex.ofRealCLM.comp (fderiv ℝ p (t, x)) :=
      (Complex.ofRealCLM.hasFDerivAt.comp (t, x) hdp.hasFDerivAt).fderiv
    rw [this, tderiv_eq hp.1 _ (hz x)]
    simp
  simp only [hint]
  have h1 := hmem hp t htc
  have h2 := hmem (hp.tderiv hT) t htc
  have h2' : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
  rw [← ofReal_l2N h1, ← ofReal_l2N h2]
  conv_rhs => arg 1; arg 1; rw [h2']
  rw [← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (l2N_nonneg _))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_mul, abs_two, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine le_trans ?_ (integral_norm_mul_le_l2N h1 h2)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_mul]

/-- **Proposition 7.6, (7.13)** (`eq:Ax-diff-trans`). -/
theorem connEnergy_deriv {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (N M : ℕ) : ∃ K : ℝ≥0,
    ∀ (T : ℝ) (A A' : DConn) (φ φ' : DSpace → ℂ) (X X' : ℝ → ℝ → FEConfig) (t s₀ : ℝ),
    IsSmoothDP lam T S A φ X → IsSmoothDP lam T S A' φ' X' →
    IsCaloricTemporal T S A → IsCaloricTemporal T S A' → t ∈ Ioo 0 T → 0 < s₀ → s₀ < S / 1000 →
    DifferentiableAt ℝ (connEnergy M S A A') t ∧
      ENNReal.ofReal |deriv (connEnergy M S A A') t| ≤
        K * ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) * (ENNReal.ofReal s₀ +
          distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t)
            (dslice φ' t) ^ 2) := by
  choose C hC using fun n => elec_diff_end hlam hS n N M
  refine ⟨2 * ∑ m ∈ Finset.range (M + 1), ∑ _k : Fin 2, ∑ _J : Fin (m + 1) → Fin 2,
    2 * C (m + 1), fun T A A' φ φ' X X' t s₀ h h' hA hA' ht hs₀ hs₀S => ?_⟩
  have hT : 0 < T := ht.1.trans ht.2
  have htc := Ioo_subset_Icc_self ht
  set D := distPathE0 N M S (X t 0) (X' t 0) (A.slice t) (A'.slice t) (dslice φ t)
    (dslice φ' t) with hD
  set L := ENNReal.ofReal (Real.log (S / s₀) ^ (1 / 2 : ℝ)) with hL
  set E := ENNReal.ofReal (s₀ ^ (1 / 2 : ℝ)) + D with hE
  set δ : Fin 2 → ℝ → Plane → ℝ := fun k r x => A.pot r S k x - A'.pot r S k x with hδ
  -- the estimate for one derivative
  have key : ∀ (m : ℕ), m ∈ Finset.range (M + 1) → ∀ (k : Fin 2) (J : Fin (m + 1) → Fin 2),
      ∃ d : ℝ, HasDerivAt (fun r => (eLpNorm (iterD e (List.ofFn J) (δ k r)) 2 volume).toReal ^ 2)
        d t ∧ ENNReal.ofReal |d| ≤ (2 * C (m + 1) : ℝ≥0) * (L * (D * E)) := by
    intro m hm k J
    set l := List.ofFn (fun i : Fin m => J i.castSucc) with hl
    set j := J (Fin.last m) with hj
    have hJ : List.ofFn J = l ++ [j] := by
      rw [List.ofFn_succ', List.concat_eq_append]
    set P : HPlane → ℝ := fun w => topD T S A j k w - topD T S A' j k w with hP
    have hPh : HinfPath T P := (hinf_topD h hT hS j k).sub (hinf_topD h' hT hS j k)
    obtain ⟨p, hp, hpP⟩ := hasDerivWithinAt_iterD_slice hT hPh l
    have htop : ∀ {B : DConn} {ψ : DSpace → ℂ} {Y : ℝ → ℝ → FEConfig},
        IsSmoothDP lam T S B ψ Y → ∀ r ∈ Icc 0 T,
        ContDiff ℝ ∞ fun y : Plane => topPath S B k (r, y) :=
      fun hB r hr => contDiff_slice_closed (smooth_topPath hB hS k) hr
    have hslice : ∀ r ∈ Icc 0 T, iterD e (List.ofFn J) (δ k r) = fun x => p (r, x) := by
      intro r hr
      rw [(hpP r hr).1, hJ, iterD_append]
      refine congrArg _ (funext fun x => ?_)
      change fderiv ℝ (fun y => topPath S A k (r, y) - topPath S A' k (r, y)) x (e j) = P (r, x)
      rw [fderiv_fun_sub ((htop h r hr).differentiable (by simp) x)
        ((htop h' r hr).differentiable (by simp) x), sub_apply, hP]
      dsimp only
      rw [topD_eq h hS j k hr, topD_eq h' hS j k hr]
    have htd : (fun x => tderiv T p (t, x)) =
        iterD e (List.ofFn J) fun x => A.elec t S k x - A'.elec t S k x := by
      rw [(hpP t htc).2, hJ, iterD_append]
      refine congrArg _ (funext fun x => ?_)
      have hSI : S ∈ Icc 0 S := ⟨hS.le, le_rfl⟩
      change tderiv T P (t, x) = fderiv ℝ (fun y => A.elec t S k y - A'.elec t S k y) x (e j)
      rw [fderiv_fun_sub ((contDiff_elec h hT hS ht hSI k).differentiable (by simp) x)
        ((contDiff_elec h' hT hS ht hSI k).differentiable (by simp) x),
        sub_apply, ← tderiv_topD h hT hS hA j k ht x,
        ← tderiv_topD h' hT hS hA' j k ht x]
      have hz : ((t, x) : HPlane) ∈ slab T := ⟨ht, mem_univ x⟩
      have h1 := hinf_topD h hT hS j k
      have h2 := hinf_topD h' hT hS j k
      have hd : ∀ {q : HPlane → ℝ}, HinfPath T q → DifferentiableAt ℝ q (t, x) := fun hq =>
        (hq.1.contDiffAt (closedSlab_mem_nhds hz)).differentiableAt (by simp)
      rw [tderiv_eq hPh.1 _ hz, tderiv_eq h1.1 _ hz, tderiv_eq h2.1 _ hz, hP,
        fderiv_fun_sub (hd h1) (hd h2), sub_apply]
    obtain ⟨d, hd, hdb⟩ := hasDerivAt_l2_sq hT hp ht
    refine ⟨d, hd.congr_of_eventuallyEq ?_, hdb.trans ?_⟩
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      rw [hslice r (Ioo_subset_Icc_self hr)]
    have hb1 : eLpNorm (fun x => p (t, x)) 2 volume ≤ D := by
      rw [← hslice t htc]
      refine le_trans ?_ (gradNorm_le_distPathE0 N hm S (X t 0) (X' t 0) (A.slice t)
        (A'.slice t) (dslice φ t) (dslice φ' t) k)
      exact Finset.single_le_sum (f := fun J : Fin (m + 1) → Fin 2 =>
        eLpNorm (iterD e (List.ofFn J) (δ k t)) 2 volume) (fun _ _ => zero_le)
        (Finset.mem_univ J)
    have hb2 : eLpNorm (fun x => tderiv T p (t, x)) 2 volume ≤ C (m + 1) * L * E := by
      rw [htd]
      refine le_trans ?_ (hC (m + 1) T A A' φ φ' X X' t s₀ h h' hA.caloric hA'.caloric ht hs₀ hs₀S)
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun k => gradNorm (m + 1) 2 fun x => A.elec t S k x - A'.elec t S k x)
        (fun _ _ => zero_le) (Finset.mem_univ k))
      exact Finset.single_le_sum (f := fun J : Fin (m + 1) → Fin 2 =>
        eLpNorm (iterD e (List.ofFn J) fun x => A.elec t S k x - A'.elec t S k x) 2 volume)
        (fun _ _ => zero_le) (Finset.mem_univ J)
    refine (mul_le_mul' (mul_le_mul_right hb1 _) hb2).trans_eq ?_
    push_cast
    ring
  choose! d hd hdb using key
  have hsum : HasDerivAt (connEnergy M S A A') (∑ m ∈ Finset.range (M + 1), ∑ k : Fin 2,
      ∑ J : Fin (m + 1) → Fin 2, d m k J) t :=
    HasDerivAt.fun_sum fun m hm => HasDerivAt.fun_sum fun k _ =>
      HasDerivAt.fun_sum fun J _ => hd m hm k J
  refine ⟨hsum.differentiableAt, ?_⟩
  rw [hsum.deriv]
  have habs : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ),
      ENNReal.ofReal |∑ i ∈ s, f i| ≤ ∑ i ∈ s, ENNReal.ofReal |f i| := by
    intro ι s f
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
    exact ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
  have hb : ENNReal.ofReal |∑ m ∈ Finset.range (M + 1), ∑ k : Fin 2,
      ∑ J : Fin (m + 1) → Fin 2, d m k J| ≤
      (∑ m ∈ Finset.range (M + 1), ∑ _k : Fin 2, ∑ _J : Fin (m + 1) → Fin 2,
        ((2 * C (m + 1) : ℝ≥0) : ℝ≥0∞)) * (L * (D * E)) := by
    simp only [Finset.sum_mul]
    refine (habs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    refine (habs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    exact (habs _ _).trans (Finset.sum_le_sum fun J _ => hdb m hm k J)
  refine hb.trans ?_
  refine (mul_le_mul_right (mul_le_mul_right (mul_sqrt_add_le hs₀ D) L) _).trans_eq ?_
  push_cast
  ring

end Magnetic
