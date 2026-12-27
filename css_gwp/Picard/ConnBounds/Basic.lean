module

public import css_gwp.Picard.ExistsIterate.Basic
public import css_gwp.Picard.FixedPoint
public import css_gwp.Picard.Tame
public import css_gwp.Magnetic.Analysis.CovJet
public import css_gwp.Magnetic.Analysis.WeakDeriv.Basic
public import css_gwp.Configurations.MagneticSobolev
public import css_gwp.Picard.PathHelmholtz
public import css_gwp.Picard.Background
public import css_gwp.Caloric.DivCurl
import css_gwp.Magnetic.Covariant.IterD

/-!
# Elementary estimates on `ℝ²` and in time, used for the affine bounds of Appendix C

Gradient norms of smooth functions, the div-curl estimate at every order, interpolation, the sup
bound, and the `L²` norm in time.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic.AffineBounds

section Words

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Plane → F}

/-- One derivative in `L^p` is bounded by the gradient norm of the same order. -/
theorem term_le_gradNorm (L : List (Fin 2)) (p : ℝ≥0∞) (f : Plane → F) :
    eLpNorm (iterD e L f) p volume ≤ gradNorm L.length p f := by
  have h := Finset.single_le_sum
    (f := fun J : Fin L.length → Fin 2 => eLpNorm (iterD e (List.ofFn J) f) p volume)
    (fun _ _ => zero_le) (Finset.mem_univ L.get)
  simpa [gradNorm, List.ofFn_get] using h

/-- A bound of all derivatives of order `n` bounds the gradient norm. -/
theorem gradNorm_le_of_forall {n : ℕ} {p : ℝ≥0∞} {B : ℝ≥0∞}
    (h : ∀ L : List (Fin 2), L.length = n → eLpNorm (iterD e L f) p volume ≤ B) :
    gradNorm n p f ≤ 2 ^ n * B := by
  refine (Finset.sum_le_card_nsmul Finset.univ _ B fun J _ => h _ (by simp)).trans_eq ?_
  simp [nsmul_eq_mul]

/-- The gradient norm of order `0` is the `L^p` norm. -/
theorem gradNorm_zero_eq (p : ℝ≥0∞) (f : Plane → F) : gradNorm 0 p f = eLpNorm f p volume := by
  simp [gradNorm]

/-- Split off the first derivative of a word. -/
theorem gradNorm_succ_first (n : ℕ) (p : ℝ≥0∞) (f : Plane → F) :
    gradNorm (n + 1) p f = ∑ J : Fin n → Fin 2, ∑ j,
      eLpNorm (fun x => fderiv ℝ (iterD e (List.ofFn J) f) x (e j)) p volume := by
  unfold gradNorm
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin 2).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.consEquiv_apply, List.ofFn_cons]
  rfl

/-- Split off the last derivative of a word. -/
theorem gradNorm_succ_last (n : ℕ) (p : ℝ≥0∞) (f : Plane → F) :
    gradNorm (n + 1) p f = ∑ j, gradNorm n p (fun x => fderiv ℝ f x (e j)) := by
  unfold gradNorm
  rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => Fin 2).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun J _ => ?_
  have h : List.ofFn (Fin.snocEquiv (fun _ : Fin (n + 1) => Fin 2) (j, J)) =
      List.ofFn J ++ [j] := by
    rw [List.ofFn_succ', List.concat_eq_append]
    simp [Fin.snocEquiv]
  rw [h, iterD_concat]

/-- The gradient norm of a derivative. -/
theorem gradNorm_fderiv_le (n : ℕ) (p : ℝ≥0∞) (f : Plane → F) (j : Fin 2) :
    gradNorm n p (fun x => fderiv ℝ f x (e j)) ≤ gradNorm (n + 1) p f := by
  rw [gradNorm_succ_last]
  exact Finset.single_le_sum (f := fun j => gradNorm n p (fun x => fderiv ℝ f x (e j)))
    (fun _ _ => zero_le) (Finset.mem_univ j)

/-- `∂_J (T ∘ f) = T ∘ ∂_J f` for a continuous linear map `T`. -/
theorem iterD_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (hf : ContDiff ℝ ∞ f)
    (T : F →L[ℝ] G) (J : List (Fin 2)) :
    iterD e J (fun x => T (f x)) = fun x => T (iterD e J f x) :=
  funext fun x => iterD_clm_eqOn isOpen_univ hf.contDiffOn T J (mem_univ x)

/-- The triangle inequality for gradient norms. -/
theorem gradNorm_add_le (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) : gradNorm n p (fun x => f x + g x) ≤ gradNorm n p f + gradNorm n p g := by
  unfold gradNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun J _ => ?_
  rw [iterD_fun_add hf hg]
  exact eLpNorm_add_le hp

/-- The triangle inequality for gradient norms of a difference. -/
theorem gradNorm_sub_le (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) : gradNorm n p (fun x => f x - g x) ≤ gradNorm n p f + gradNorm n p g := by
  unfold gradNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun J _ => ?_
  rw [iterD_fun_sub hf hg]
  exact eLpNorm_sub_le hp

/-- `∂_J ∂_j f = ∂_j ∂_J f` for smooth `f`. -/
theorem iterD_fderiv_comm (hf : ContDiff ℝ ∞ f) (j : Fin 2) (J : List (Fin 2)) :
    iterD e J (fun x => fderiv ℝ f x (e j)) = fun x => fderiv ℝ (iterD e J f) x (e j) := by
  induction J with
  | nil => rfl
  | cons k J ih =>
    funext x
    rw [iterD_cons, ih]
    exact fderiv_apply_comm
      (((contDiff_iterD hf J).of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).contDiffAt) (e k)
      (e j)

end Words

/-! ### `H^∞` -/

section Hinf

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Plane → F}

/-- `H^∞` is closed under sums. -/
theorem hinf_add (hf : Hinf f) (hg : Hinf g) : Hinf fun x => f x + g x := by
  refine ⟨hf.1.add hg.1, fun J => ?_⟩
  rw [iterD_fun_add hf.1 hg.1]
  exact (hf.2 J).add (hg.2 J)

/-- `H^∞` is closed under differences. -/
theorem hinf_sub (hf : Hinf f) (hg : Hinf g) : Hinf fun x => f x - g x := by
  refine ⟨hf.1.sub hg.1, fun J => ?_⟩
  rw [iterD_fun_sub hf.1 hg.1]
  exact (hf.2 J).sub (hg.2 J)

/-- `H^∞` is stable under continuous linear maps. -/
theorem hinf_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (hf : Hinf f)
    (T : F →L[ℝ] G) : Hinf fun x => T (f x) := by
  refine ⟨T.contDiff.comp hf.1, fun J => ?_⟩
  rw [iterD_clm hf.1]
  exact T.comp_memLp' (hf.2 J)

/-- The gradient norms of an `H^∞` function are finite. -/
theorem hinf_gradNorm_lt_top (hf : Hinf f) (n : ℕ) : gradNorm n 2 f < ⊤ :=
  ENNReal.sum_lt_top.2 fun _ _ => (hf.2 _).eLpNorm_lt_top

end Hinf

/-! ### The div-curl estimate at every order -/

/-- `∑_k ‖∇^{n+1} v_k‖ ≤ C (‖∇^n curl v‖ + ‖∇^n div v‖)` for `v ∈ H^∞`. -/
theorem gradNorm_div_curl : ∃ C : ℝ≥0, ∀ (v : Fin 2 → Plane → ℝ), (∀ k, Hinf (v k)) → ∀ n,
    ∑ k, gradNorm (n + 1) 2 (v k) ≤
      C * (gradNorm n 2 (fun x => fderiv ℝ (v 1) x (e 0) - fderiv ℝ (v 0) x (e 1)) +
        gradNorm n 2 (fun x => fderiv ℝ (v 0) x (e 0) + fderiv ℝ (v 1) x (e 1))) := by
  obtain ⟨C, hC⟩ := eLpNorm_grad_le_div_curl
  refine ⟨C, fun v hv n => ?_⟩
  have key : ∀ (L : List (Fin 2)),
      ∑ k, ∑ j, eLpNorm (fun x => fderiv ℝ (iterD e L (v k)) x (e j)) 2 volume ≤
        (C : ℝ≥0∞) * (eLpNorm (iterD e L
            (fun x => fderiv ℝ (v 1) x (e 0) - fderiv ℝ (v 0) x (e 1))) 2 volume +
          eLpNorm (iterD e L
            (fun x => fderiv ℝ (v 0) x (e 0) + fderiv ℝ (v 1) x (e 1))) 2 volume) := by
    intro L
    have hH : ∀ k, Hinf (iterD e L (v k)) := fun k => (hv k).iterD L
    set a : Fin 2 → Plane → ℝ := fun k => iterD e L (v k) with ha
    set da : Fin 2 → Fin 2 → Plane → ℝ := fun j k x => fderiv ℝ (a k) x (e j) with hda
    have h4 : ∀ k, MemLp (a k) 4 volume := fun k => (hH k).memLp_four
    have hw : ∀ j k, HasWeakDeriv univ (e j) (a k) (da j k) := fun j k =>
      hasWeakDeriv_of_contDiffOn (Ω := univ) isOpen_univ
        ((hH k).1.of_le (m := 1) (WithTop.coe_le_coe.2 le_top)).contDiffOn (e j)
    have hcurl : (fun x => da 0 1 x - da 1 0 x) =
        iterD e L (fun x => fderiv ℝ (v 1) x (e 0) - fderiv ℝ (v 0) x (e 1)) := by
      rw [iterD_fun_sub ((hv 1).dirD 0).1 ((hv 0).dirD 1).1, iterD_fderiv_comm (hv 1).1,
        iterD_fderiv_comm (hv 0).1]
    have hdiv : (fun x => da 0 0 x + da 1 1 x) =
        iterD e L (fun x => fderiv ℝ (v 0) x (e 0) + fderiv ℝ (v 1) x (e 1)) := by
      rw [iterD_fun_add ((hv 0).dirD 0).1 ((hv 1).dirD 1).1, iterD_fderiv_comm (hv 0).1,
        iterD_fderiv_comm (hv 1).1]
    have h := hC a da h4 hw
    rw [hcurl, hdiv, Finset.sum_comm] at h
    exact h
  simp only [gradNorm_succ_first]
  rw [Finset.sum_comm]
  unfold gradNorm
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun J _ => key (List.ofFn J)

/-- The same for a field whose first derivatives belong to `H^∞`, from order two on. -/
theorem gradNorm_div_curl' : ∃ C : ℝ≥0, ∀ (a : Fin 2 → Plane → ℝ), (∀ k, ContDiff ℝ ∞ (a k)) →
    (∀ j k, Hinf fun x => fderiv ℝ (a k) x (e j)) → ∀ n,
    ∑ k, gradNorm (n + 2) 2 (a k) ≤
      C * (gradNorm (n + 1) 2 (fun x => fderiv ℝ (a 1) x (e 0) - fderiv ℝ (a 0) x (e 1)) +
        gradNorm (n + 1) 2 (fun x => fderiv ℝ (a 0) x (e 0) + fderiv ℝ (a 1) x (e 1))) := by
  obtain ⟨C, hC⟩ := gradNorm_div_curl
  refine ⟨C, fun a ha hv n => ?_⟩
  have hd : ∀ (k i : Fin 2), Differentiable ℝ fun x => fderiv ℝ (a k) x (e i) := fun k i =>
    (contDiff_dirD (ha k) (e i)).differentiable (by simp)
  have hsw : ∀ (k i j : Fin 2) (x : Plane),
      fderiv ℝ (fun y => fderiv ℝ (a k) y (e j)) x (e i) =
        fderiv ℝ (fun y => fderiv ℝ (a k) y (e i)) x (e j) := fun k i j x =>
    fderiv_apply_comm (((ha k).of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).contDiffAt)
      (e i) (e j)
  have h : ∀ j : Fin 2, ∑ k, gradNorm (n + 1) 2 (fun x => fderiv ℝ (a k) x (e j)) ≤
      C * (gradNorm n 2 (fun x => fderiv ℝ
          (fun y => fderiv ℝ (a 1) y (e 0) - fderiv ℝ (a 0) y (e 1)) x (e j)) +
        gradNorm n 2 (fun x => fderiv ℝ
          (fun y => fderiv ℝ (a 0) y (e 0) + fderiv ℝ (a 1) y (e 1)) x (e j))) := by
    intro j
    refine (hC (fun k x => fderiv ℝ (a k) x (e j)) (hv j) n).trans_eq ?_
    congr 3
    · funext x
      rw [fderiv_fun_sub (hd 1 0 x) (hd 0 1 x), sub_apply, hsw 1 0 j, hsw 0 1 j]
    · funext x
      rw [fderiv_fun_add (hd 0 0 x) (hd 1 1 x), add_apply, hsw 0 0 j, hsw 1 1 j]
  calc ∑ k, gradNorm (n + 2) 2 (a k)
      = ∑ j, ∑ k, gradNorm (n + 1) 2 (fun x => fderiv ℝ (a k) x (e j)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => gradNorm_succ_last _ _ _
    _ ≤ _ := Finset.sum_le_sum fun j _ => h j
    _ = _ := by
        rw [gradNorm_succ_last n 2 (fun x => fderiv ℝ (a 1) x (e 0) - fderiv ℝ (a 0) x (e 1)),
          gradNorm_succ_last n 2 (fun x => fderiv ℝ (a 0) x (e 0) + fderiv ℝ (a 1) x (e 1)),
          ← Finset.sum_add_distrib, Finset.mul_sum]

/-! ### Interpolation and the sup bound -/

private theorem complex_jet {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    IsCovJet (0 : Plane → Plane →L[ℝ] ℝ) n (fun x => (f x : ℂ))
        (fun J => iterD e J fun x => (f x : ℂ)) ∧
      ∀ m, jetNorm (fun J => iterD e J fun x => (f x : ℂ)) m 2 = gradNorm m 2 f := by
  have hc : ContDiff ℝ ∞ fun x => (f x : ℂ) := Complex.ofRealCLM.contDiff.comp hf
  refine ⟨?_, fun m => Finset.sum_congr rfl fun J _ => ?_⟩
  · have h := isCovJet_of_contDiff (A := (0 : Plane → Plane →L[ℝ] ℝ)) contDiff_const hc n
    simpa only [iterCovD_zero] using h
  · have h := iterD_clm hf Complex.ofRealCLM (List.ofFn J)
    simp only [Complex.ofRealCLM_apply] at h
    change eLpNorm (iterD e (List.ofFn J) fun x => (f x : ℂ)) 2 volume = _
    rw [h]
    exact eLpNorm_congr_norm_ae
      (Complex.ofRealCLM.continuous.comp
        (contDiff_iterD hf _).continuous).aestronglyMeasurable
      (contDiff_iterD hf _).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => by simp)

/-- Interpolation: `‖∇^j f‖ ≤ 2^j ‖f‖^{1-j/n} ‖∇^n f‖^{j/n}`. -/
theorem gradNorm_interpolation {f : Plane → ℝ} (hf : Hinf f) {j n : ℕ} (hj : j ≤ n) :
    gradNorm j 2 f ≤ 2 ^ j * eLpNorm f 2 volume ^ (1 - (j : ℝ) / n) *
      gradNorm n 2 f ^ ((j : ℝ) / n) := by
  obtain ⟨hjet, hn⟩ := complex_jet hf.1 n
  have h := magnetic_L2_interpolation (A := (0 : Plane → Plane →L[ℝ] ℝ)) (Φ := fun x => (f x : ℂ))
    hj (fun K _ => MemLp.zero) ⟨hjet, fun m _ => by rw [hn]; exact hinf_gradNorm_lt_top hf m⟩
  have h0 : eLpNorm (fun x => (f x : ℂ)) 2 volume = eLpNorm f 2 volume :=
    eLpNorm_congr_norm_ae
      (Complex.ofRealCLM.continuous.comp hf.1.continuous).aestronglyMeasurable
      hf.1.continuous.aestronglyMeasurable (Eventually.of_forall fun x => by simp)
  rwa [hn, hn, h0] at h

/-- The sup bound `‖f‖_∞ ≤ C (‖f‖_2 + ‖∇² f‖_2)`. -/
theorem sup_le_gradNorm : ∃ C : ℝ≥0, ∀ f : Plane → ℝ, Hinf f →
    eLpNorm f ⊤ volume ≤ C * (eLpNorm f 2 volume + gradNorm 2 2 f) := by
  obtain ⟨C, hC⟩ := magnetic_agmon
  refine ⟨C, fun f hf => ?_⟩
  obtain ⟨hjet, hn⟩ := complex_jet hf.1 2
  have h := hC (0 : Plane → Plane →L[ℝ] ℝ) (fun x => (f x : ℂ)) _ (fun K _ => MemLp.zero)
    ⟨hjet, fun m _ => by rw [hn]; exact hinf_gradNorm_lt_top hf m⟩
  have h0 : ∀ p, eLpNorm (fun x => (f x : ℂ)) p volume = eLpNorm f p volume := fun p =>
    eLpNorm_congr_norm_ae
      (Complex.ofRealCLM.continuous.comp hf.1.continuous).aestronglyMeasurable
      hf.1.continuous.aestronglyMeasurable (Eventually.of_forall fun x => by simp)
  rw [hn, h0, h0] at h
  refine h.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  set a := eLpNorm f 2 volume
  set b := gradNorm 2 2 f
  calc a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)
      ≤ (a + b) ^ (1 / 2 : ℝ) * (a + b) ^ (1 / 2 : ℝ) :=
        mul_le_mul' (ENNReal.rpow_le_rpow le_self_add (by norm_num))
          (ENNReal.rpow_le_rpow le_add_self (by norm_num))
    _ = a + b := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
        norm_num

/-! ### The `L²` norm in time -/

/-- `‖f‖_{L²(0, T)}` for a nonnegative function. -/
@[expose] noncomputable def tNorm (T : ℝ) (f : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ t in Ioo 0 T, f t ^ 2) ^ (1 / 2 : ℝ)

/-- Monotonicity on `(0, T)`. -/
theorem tNorm_mono {T : ℝ} {f g : ℝ → ℝ≥0∞} (h : ∀ t ∈ Ioo 0 T, f t ≤ g t) :
    tNorm T f ≤ tNorm T g :=
  ENNReal.rpow_le_rpow (setLIntegral_mono' measurableSet_Ioo fun t ht =>
    pow_le_pow_left' (h t ht) 2) (by norm_num)

/-- A square root of a square. -/
theorem sq_rpow_half (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- From squares to the numbers. -/
theorem le_of_sq_le_sq {x y : ℝ≥0∞} (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  have := ENNReal.rpow_le_rpow h (z := 1 / 2) (by norm_num)
  rwa [sq_rpow_half, sq_rpow_half] at this

/-- The norm in time of a constant. -/
theorem tNorm_const (T : ℝ) (c : ℝ≥0∞) :
    tNorm T (fun _ => c) = c * ENNReal.ofReal T ^ (1 / 2 : ℝ) := by
  unfold tNorm
  rw [setLIntegral_const, Real.volume_Ioo, sub_zero,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), sq_rpow_half]

/-- Minkowski's inequality in time. -/
theorem tNorm_add_le {T : ℝ} {f g : ℝ → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict (Ioo 0 T)))
    (hg : AEMeasurable g (volume.restrict (Ioo 0 T))) :
    tNorm T (fun t => f t + g t) ≤ tNorm T f + tNorm T g := by
  have h := ENNReal.lintegral_Lp_add_le hf hg (p := 2) one_le_two
  simp only [ENNReal.rpow_two, Pi.add_apply] at h
  exact h

/-- Minkowski's inequality in time, finite sums. -/
theorem tNorm_sum_le {ι : Type*} {T : ℝ} (s : Finset ι) {f : ι → ℝ → ℝ≥0∞}
    (hf : ∀ i ∈ s, AEMeasurable (f i) (volume.restrict (Ioo 0 T))) :
    tNorm T (fun t => ∑ i ∈ s, f i t) ≤ ∑ i ∈ s, tNorm T (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tNorm]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hs : AEMeasurable (fun t => ∑ i ∈ s, f i t) (volume.restrict (Ioo 0 T)) :=
      Finset.aemeasurable_fun_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (tNorm_add_le (hf a (Finset.mem_insert_self a s)) hs).trans
      (add_le_add le_rfl (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-! ### Paths -/

section Paths

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ}

/-- The `L²` norm of the slices of a path is measurable in time. -/
theorem aemeasurable_slice (hT : 0 < T) {f : HPlane → F} (hf : HinfPath T f) :
    AEMeasurable (fun t => eLpNorm (fun x : Plane => f (t, x)) 2 volume)
      (volume.restrict (Ioo 0 T)) := by
  obtain ⟨M, hM⟩ := hf.eLpNorm_sub_le hT
  have hfin : ∀ t ∈ Icc 0 T, eLpNorm (fun x : Plane => f (t, x)) 2 volume ≠ ⊤ := fun t ht =>
    ((hf.slice hT t ht).2 []).eLpNorm_lt_top.ne
  have hc : ContinuousOn (fun t => eLpNorm (fun x : Plane => f (t, x)) 2 volume) (Icc 0 T) := by
    intro s hs
    have h0 : Tendsto (fun t => (M : ℝ≥0∞) * ENNReal.ofReal |t - s|) (𝓝[Icc 0 T] s) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => ENNReal.ofReal |t - s|) (𝓝 s) (𝓝 0) := by
        have h2 : Continuous fun t : ℝ => ENNReal.ofReal |t - s| :=
          ENNReal.continuous_ofReal.comp (continuous_abs.comp (continuous_id.sub continuous_const))
        simpa using h2.tendsto s
      have h3 := ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.coe_ne_top (r := M)))
      rw [mul_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have hm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun x : Plane => f (t, x)) volume :=
      fun t ht => (hf.continuous_slice ht).aestronglyMeasurable
    have htri : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc 0 T,
        eLpNorm (fun x : Plane => f (t, x)) 2 volume ≤
          eLpNorm (fun x : Plane => f (r, x)) 2 volume + M * ENNReal.ofReal |t - r| := by
      intro t ht r hr
      have e1 : (fun x : Plane => f (t, x)) =
          fun x => f (r, x) + (f (t, x) - f (r, x)) := by
        funext x; abel
      calc eLpNorm (fun x : Plane => f (t, x)) 2 volume
          = eLpNorm (fun x : Plane => f (r, x) + (f (t, x) - f (r, x))) 2 volume := by rw [← e1]
        _ ≤ _ := (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl (hM r hr t ht))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun t => eLpNorm (fun x : Plane => f (s, x)) 2 volume -
        (M : ℝ≥0∞) * ENNReal.ofReal |t - s|)
      (h := fun t => eLpNorm (fun x : Plane => f (s, x)) 2 volume +
        (M : ℝ≥0∞) * ENNReal.ofReal |t - s|) ?_ ?_ ?_ ?_
    · have := ENNReal.Tendsto.sub
        (tendsto_const_nhds (x := eLpNorm (fun x : Plane => f (s, x)) 2 volume)) h0
        (Or.inl (hfin s hs))
      rwa [tsub_zero] at this
    · have := (tendsto_const_nhds (x := eLpNorm (fun x : Plane => f (s, x)) 2 volume)).add h0
      rwa [add_zero] at this
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [tsub_le_iff_right, abs_sub_comm]
      exact htri s hs t ht
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact htri t ht s hs
  exact (hc.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo

/-- `‖f(t) - f(0)‖ ≤ M t` if `‖∂_t f‖ ≤ M` in `L²`. -/
theorem slice_sub_le (hT : 0 < T) {f : HPlane → F} (hf : HinfPath T f) {M : ℝ≥0∞}
    (hM : ∀ r ∈ Ioo 0 T, eLpNorm (fun x : Plane => fderiv ℝ f (r, x) es) 2 volume ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    eLpNorm (fun x : Plane => f (t, x) - f (0, x)) 2 volume ≤ M * ENNReal.ofReal t := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hg := hf.tderiv hT
  have h := eLpNorm_two_le_of_le_lintegral (h := tderiv T f)
    (k := fun x : Plane => f (t, x) - f (0, x)) (a := 0) (b := t) (M := M)
    (hg.1.continuousOn.mono (prod_mono (Icc_subset_Icc le_rfl ht.2) Subset.rfl))
    ((hf.continuous_slice ht).sub (hf.continuous_slice h0)).aestronglyMeasurable
    (fun x => hf.enorm_sub_le_lintegral hT h0 ht ht.1 x) (fun r hr => by
      have hr' : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans_le ht.2⟩
      have e1 : (fun x : Plane => tderiv T f (r, x)) = fun x => fderiv ℝ f (r, x) es :=
        funext fun x => tderiv_eq hf.1 (r, x) ⟨hr', mem_univ x⟩
      rw [e1]
      exact hM r hr')
  rwa [sub_zero] at h

/-- Continuous functions on the closed slab which agree on the open slab agree everywhere. -/
theorem eqOn_closed {G : Type*} [TopologicalSpace G] [T2Space G] (hT : 0 < T) {f g : HPlane → G}
    (hf : ContinuousOn f (Icc 0 T ×ˢ univ)) (hg : ContinuousOn g (Icc 0 T ×ˢ univ))
    (h : EqOn f g (slab T)) : EqOn f g (Icc 0 T ×ˢ univ) := by
  refine h.of_subset_closure hf hg (slab_subset_closed T) (Eq.subset ?_)
  rw [slab, closure_prod_eq, closure_Ioo hT.ne, closure_univ]

/-- On the open slab the spatial derivatives of a smooth function are those of its slices. -/
theorem iterD_ex_slice {f : HPlane → F} (hf : ContDiffOn ℝ ∞ f (slab T)) {t : ℝ}
    (ht : t ∈ Ioo 0 T) (J : List (Fin 2)) :
    (fun x : Plane => iterD ex J f (t, x)) = iterD e J fun x => f (t, x) := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    funext x
    rw [iterD_cons, iterD_cons, ← ih]
    exact (fderiv_slice_slab (contDiffOn_iterD (isOpen_slab_picard T) hf ex J) ht x j).symm

end Paths

end Magnetic.AffineBounds
