module

public import css_gwp.Caloric.GaussDiff
public import css_gwp.Caloric.MetricEquivalence.Coulomb
public import css_gwp.Caloric.ExtensionMap.HeatLip
public import css_gwp.Caloric.ExtensionMap.PhiExtend
public import css_gwp.Caloric.TraceMap
public import css_gwp.Magnetic.HeatPropagator
public import css_gwp.Magnetic.Heat.Smoothing
public import css_gwp.Magnetic.Covariant.Iterated
public import css_gwp.Magnetic.Analysis.WeakPartial
import css_gwp.Magnetic.Analysis.SobolevScalar.Mollify

/-!
# Equivalence of the metrics on the extension space

`dist_{𝓔¹} ≲ dist_𝔈` (`distE1_le_distE`), `dist_𝔈 ≲ dist_{𝓔¹}` (`distE_le_distE1`), and in Coulomb
gauge `dist_{𝓔⁰} ≲ dist_{𝓔¹}` (`distE0_le_distE1`).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

open Heat

/-- `‖∂^{(m)} e^{SΔ} g‖_{L²}` for one word, `‖δ‖` form of parabolic smoothing. -/
private lemma me_word_le (m : ℕ) : ∃ C : ℝ≥0, ∀ (S : ℝ) (g : Plane → ℂ), 0 < S →
    MemLp g 2 volume → ∀ J : Fin m → Fin 2,
    eLpNorm (iterD e (List.ofFn J) (heat S g)) 2 volume ≤
      C * ENNReal.ofReal (S ^ (-((m : ℝ) / 2))) * eLpNorm g 2 volume := by
  obtain ⟨C, hC⟩ := heat_smoothing m
  refine ⟨C, fun S g hS hg J => ?_⟩
  have h1 := hC 2 2 g S one_le_two le_rfl hg hS
  rw [sub_self, zero_add] at h1
  have h2 : eLpNorm (iterD e (List.ofFn J) (heat S g)) 2 volume ≤ gradNorm m 2 (heat S g) :=
    Finset.single_le_sum (f := fun J : Fin m → Fin 2 =>
      eLpNorm (iterD e (List.ofFn J) (heat S g)) 2 volume) (fun _ _ => zero_le)
      (Finset.mem_univ J)
  have h3 : ENNReal.ofReal (S ^ (-((m : ℝ) / 2))) * ENNReal.ofReal (S ^ ((m : ℝ) / 2)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hS, neg_add_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  refine h2.trans ?_
  calc gradNorm m 2 (heat S g)
      = ENNReal.ofReal (S ^ (-((m : ℝ) / 2))) *
          (ENNReal.ofReal (S ^ ((m : ℝ) / 2)) * gradNorm m 2 (heat S g)) := by
        rw [← mul_assoc, h3, one_mul]
    _ ≤ ENNReal.ofReal (S ^ (-((m : ℝ) / 2))) * (C * eLpNorm g 2 volume) :=
        mul_le_mul_right h1 _
    _ = _ := by ring

/-- `‖δA(S)‖_{L⁴} + ‖∇δA(S)‖_{H^M}` is controlled by the data in Coulomb gauge. -/
private lemma me_distAS (M : ℕ) {S : ℝ} (hS : 0 < S) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
    ∀ (T : ℝ) (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ), S < T →
    IsCaloricFlow T X A φ → IsCaloricFlow T X' A' φ' → X.IsCoulomb → X'.IsCoulomb →
    distAS M S A A' ≤ K * distA X X' := by
  choose C hC using me_word_le
  set c : ℕ → ℝ≥0∞ := fun m => C m * ENNReal.ofReal (S ^ (-((m : ℝ) / 2))) with hc
  have hct : ∀ m, c m ≠ ⊤ := fun m =>
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  set K1 : ℝ≥0∞ := ∑ m ∈ Finset.range (M + 1), ∑ _k : Fin 2,
    ∑ _J : Fin (m + 1) → Fin 2, c m with hK1
  have hK1t : K1 ≠ ⊤ := ENNReal.sum_ne_top.2 fun m _ => ENNReal.sum_ne_top.2 fun _ _ =>
    ENNReal.sum_ne_top.2 fun _ _ => hct m
  refine ⟨1 + K1, ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hK1t⟩, ?_⟩
  intro T X X' A A' φ φ' hST h h' hco hco'
  have hsT : S ∈ Ioo 0 T := ⟨hS, hST⟩
  set b : Fin 2 → Plane → ℂ := fun k x => ((X.a k x - X'.a k x : ℝ) : ℂ) with hb
  set g : Fin 2 → Fin 2 → Plane → ℂ := fun j k x => ((X.da j k x - X'.da j k x : ℝ) : ℂ)
    with hg
  have hbm : ∀ k, MemLp (b k) 4 volume := fun k => ((X.memLp_a k).sub (X'.memLp_a k)).ofReal
  have hgm : ∀ j k, MemLp (g j k) 2 volume := fun j k =>
    ((X.memLp_da j k).sub (X'.memLp_da j k)).ofReal
  have hbadm : ∀ k, HeatAdm (b k) := fun k => heatAdm_of_memLp (by norm_num) (hbm k)
  have hgadm : ∀ j k, HeatAdm (g j k) := fun j k => heatAdm_of_memLp one_le_two (hgm j k)
  have hsl : ∀ k (x : Plane),
      ((A (S, x) (ex k) - A' (S, x) (ex k) : ℝ) : ℂ) = heat S (b k) x := by
    intro k x
    have hz : ((S, x) : HPlane) ∈ slab T := mem_slab.2 hsT
    have h1 := h.conn_eq_heat_of_coulomb hco k hz
    have h2 := h'.conn_eq_heat_of_coulomb hco' k hz
    have e : b k = fun y => (X.a k y : ℂ) - (X'.a k y : ℂ) := by
      funext y; simp [hb]
    have h3 : heat S (b k) x =
        heat S (fun y => (X.a k y : ℂ)) x - heat S (fun y => (X'.a k y : ℂ)) x := by
      rw [e]
      exact heat_sub (heatAdm_of_memLp (by norm_num) ((X.memLp_a k).ofReal (K := ℂ)))
        (heatAdm_of_memLp (by norm_num) ((X'.memLp_a k).ofReal (K := ℂ))) hS x
    rw [Complex.ofReal_sub, h1, h2, h3]
  have hbn : ∀ k, eLpNorm (b k) 4 volume = eLpNorm (fun x => X.a k x - X'.a k x) 4 volume :=
    fun k => eLpNorm_congr_norm_ae (hbm k).aestronglyMeasurable
      ((X.memLp_a k).sub (X'.memLp_a k)).aestronglyMeasurable
      (Eventually.of_forall fun y => Complex.norm_real _)
  have hgn : ∀ j k, eLpNorm (g j k) 2 volume =
      eLpNorm (fun x => X.da j k x - X'.da j k x) 2 volume :=
    fun j k => eLpNorm_congr_norm_ae (hgm j k).aestronglyMeasurable
      ((X.memLp_da j k).sub (X'.memLp_da j k)).aestronglyMeasurable
      (Eventually.of_forall fun y => Complex.norm_real _)
  -- the `L⁴` part
  have h4 : ∑ k, eLpNorm (fun x : Plane => A (S, x) (ex k) - A' (S, x) (ex k)) 4 volume ≤
      distA X X' := by
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) le_self_add
    have hcont : Continuous fun x : Plane => A (S, x) (ex k) - A' (S, x) (ex k) := by
      refine (continuous_slice_of_continuousOn_slab (f := fun z => A z (ex k))
        (h.ym.smooth.clm_apply contDiffOn_const).continuousOn hsT).sub ?_
      exact continuous_slice_of_continuousOn_slab (f := fun z => A' z (ex k))
        (h'.ym.smooth.clm_apply contDiffOn_const).continuousOn hsT
    have e1 : eLpNorm (fun x : Plane => A (S, x) (ex k) - A' (S, x) (ex k)) 4 volume =
        eLpNorm (heat S (b k)) 4 volume := by
      refine eLpNorm_congr_norm_ae hcont.aestronglyMeasurable
        (continuous_heat (hbadm k) hS).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [← hsl k x, Complex.norm_real]
    rw [e1, ← hbn]
    exact eLpNorm_heat_le_self (hbm k).aestronglyMeasurable hS (by norm_num)
  -- the derivatives
  have hword : ∀ (m : ℕ) (k : Fin 2) (J : Fin (m + 1) → Fin 2),
      eLpNorm (fun x : Plane => iterD ex (List.ofFn J) (fun z => A z (ex k) - A' z (ex k)) (S, x))
        2 volume ≤ c m * distA X X' := by
    intro m k J
    set f : HPlane → ℝ := fun z => A z (ex k) - A' z (ex k) with hf
    have hfs : ContDiffOn ℝ ∞ f (slab T) :=
      (h.ym.smooth.clm_apply contDiffOn_const).sub (h'.ym.smooth.clm_apply contDiffOn_const)
    have hfc : ContDiffOn ℝ ∞ (fun z => (f z : ℂ)) (slab T) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn hfs
    set J' : List (Fin 2) := List.ofFn fun i : Fin m => J i.castSucc with hJ'
    set j : Fin 2 := J (Fin.last m) with hj
    have hJ : List.ofFn J = J' ++ [j] := by
      rw [List.ofFn_succ', List.concat_eq_append]
    have hfun : (fun y => (f (S, y) : ℂ)) = heat S (b k) := funext fun y => hsl k y
    have hd : iterD e [j] (heat S (b k)) = heat S (g j k) := by
      funext x
      change fderiv ℝ (heat S (b k)) x (e j) = _
      refine fderiv_heat_of_hasWeakPartial (hbadm k) (hgadm j k) ?_ hS x
      refine SobolevScalar.hasWeakPartial_complex_ofReal ⟨?_, ?_, fun ψ hψ hψc hψs => ?_⟩
      · exact (X.weak_da j k).1.sub (X'.weak_da j k).1
      · exact (X.weak_da j k).2.1.sub (X'.weak_da j k).2.1
      · have k1 := (X.weak_da j k).2.2 ψ hψ hψc hψs
        have k2 := (X'.weak_da j k).2.2 ψ hψ hψc hψs
        have hψ1 : Continuous fun x => fderiv ℝ ψ x (e j) :=
          (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
        have hψ1c : HasCompactSupport fun x => fderiv ℝ ψ x (e j) :=
          hψc.fderiv_apply ℝ (e j)
        have i1 : ∀ (u : Plane → ℝ), LocallyIntegrableOn u univ →
            Integrable fun x => fderiv ℝ ψ x (e j) • u x := fun u hu =>
          (locallyIntegrableOn_univ.1 hu).integrable_smul_left_of_hasCompactSupport hψ1 hψ1c
        have i2 : ∀ (u : Plane → ℝ), LocallyIntegrableOn u univ →
            Integrable fun x => ψ x • u x := fun u hu =>
          (locallyIntegrableOn_univ.1 hu).integrable_smul_left_of_hasCompactSupport
            hψ.continuous hψc
        simp only [smul_sub]
        rw [integral_sub (i1 _ (X.weak_da j k).1) (i1 _ (X'.weak_da j k).1),
          integral_sub (i2 _ (X.weak_da j k).2.1) (i2 _ (X'.weak_da j k).2.1), k1, k2]
        ring
    have hpt : ∀ x : Plane, ((iterD ex (List.ofFn J) f (S, x) : ℝ) : ℂ) =
        iterD e J' (heat S (g j k)) x := by
      intro x
      have hz : ((S, x) : HPlane) ∈ slab T := mem_slab.2 hsT
      have h1 := iterD_ofReal (isOpen_slab T) hfs ex (List.ofFn J) hz
      have h2 := iterD_slice hfc hsT (List.ofFn J) x
      refine h1.symm.trans (h2.trans ?_)
      rw [hfun, hJ, Magnetic.iterD_append, hd]
    have hcont : Continuous (iterD e J' (heat S (g j k))) :=
      (contDiff_iterD_heat (hgadm j k) J' hS).continuous
    have hm : AEStronglyMeasurable (fun x : Plane => iterD ex (List.ofFn J) f (S, x)) volume := by
      refine ((Complex.continuous_re.comp hcont).congr fun x => ?_).aestronglyMeasurable
      rw [Function.comp_apply, ← hpt x, Complex.ofReal_re]
    have hpt' : ∀ x : Plane, ‖iterD ex (List.ofFn J) f (S, x)‖ =
        ‖iterD e J' (heat S (g j k)) x‖ := fun x => by rw [← hpt x, Complex.norm_real]
    rw [eLpNorm_congr_norm_ae hm hcont.aestronglyMeasurable (Eventually.of_forall hpt')]
    refine (hC m S (g j k) hS (hgm j k) _).trans (mul_le_mul_right ?_ _)
    rw [hgn]
    refine le_trans ?_ le_add_self
    exact (Finset.single_le_sum (f := fun k => eLpNorm (fun x => X.da j k x - X'.da j k x) 2
      volume) (fun _ _ => zero_le) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun j => ∑ k, eLpNorm (fun x => X.da j k x - X'.da j k x) 2
        volume) (fun _ _ => zero_le) (Finset.mem_univ j))
  rw [distAS, add_mul, one_mul]
  refine add_le_add h4 ?_
  rw [hK1, Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun J _ => hword m k J

/-- Two extensions live on a common longer slab, and `0 < S`. -/
private lemma me_flows {lam S : ℝ} (hlam : 0 < lam) {X X' : FEConfig} {A A' : HConn}
    {φ φ' : HPlane → ℂ} (h : IsSmoothExt lam S X A φ) (h' : IsSmoothExt lam S X' A' φ') :
    0 < S ∧ ∃ T, S < T ∧ IsCaloricFlow T X A φ ∧ IsCaloricFlow T X' A' φ' := by
  refine ⟨(h.basic hlam).1, ?_⟩
  obtain ⟨T, hT, hf⟩ := h.flow
  obtain ⟨T', hT', hf'⟩ := h'.flow
  exact ⟨min T T', lt_min hT hT', hf.mono (min_le_left _ _), hf'.mono (min_le_right _ _)⟩

/-- A constant which is finite can be taken in `ℝ≥0`. -/
private lemma me_const {K a b : ℝ≥0∞} (hK : K ≠ ⊤) (h : a ≤ K * b) : a ≤ (K.toNNReal : ℝ≥0∞) * b := by
  rwa [ENNReal.coe_toNNReal hK]

/-- The extension map is locally Lipschitz: `dist_{𝓔¹} ≲ dist_𝔈`. -/
theorem distE1_le_distE {lam S : ℝ} (hlam : 0 < lam) (K : ℝ≥0) (N M : ℕ) : ∃ C : ℝ≥0,
    ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ), IsSmoothExt lam S X A φ →
    IsSmoothExt lam S X' A' φ' →
    ∑ k, eLpNorm (X.a k) 4 volume + ∑ k, eLpNorm (X'.a k) 4 volume ≤ K →
    distE1 N M S X X' A A' φ φ' ≤ C * distE X X' := by
  choose Cl hCl using fun n => heat_lip (lam := lam) (S := S) hlam K n
  obtain ⟨Cp, hCp⟩ := phi_extend (S := S) hlam K
  set c : ℕ → ℝ≥0∞ := fun m =>
    (ENNReal.ofReal (S ^ (-(1 / 2) + ((m + 1 : ℕ) : ℝ) / 2)))⁻¹ * Cl m with hc
  set K1 : ℝ≥0∞ := ∑ m ∈ Finset.range (N + 1), (Cl m : ℝ≥0∞) with hK1
  set K2 : ℝ≥0∞ := ∑ m ∈ Finset.range (M + 1), c m with hK2
  by_cases hS : 0 < S
  swap
  · refine ⟨0, fun X X' A A' φ φ' h _ _ => absurd (h.basic hlam).1 hS⟩
  have hK1t : K1 ≠ ⊤ := ENNReal.sum_ne_top.2 fun _ _ => ENNReal.coe_ne_top
  have hK2t : K2 ≠ ⊤ := ENNReal.sum_ne_top.2 fun m _ => ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hS _)).ne')
    ENNReal.coe_ne_top
  have hKt : K1 + 1 + K2 + 1 + (Cp : ℝ≥0∞) ≠ ⊤ := by
    simp [hK1t, hK2t]
  refine ⟨(K1 + 1 + K2 + 1 + (Cp : ℝ≥0∞)).toNNReal, fun X X' A A' φ φ' h h' hK => ?_⟩
  refine me_const hKt ?_
  set D := distE X X' with hD
  have hD1 : distDφ X X' + distA X X' ≤ D := by
    rw [hD, distE]
    refine le_trans ?_ le_self_add
    exact add_le_add le_self_add le_rfl
  have hG : distG X X' ≤ D := by
    rw [hD, distE]
    exact le_trans (le_trans le_add_self le_self_add) le_self_add
  have hA : distA X X' ≤ D := le_add_self.trans hD1
  have hφ : normL2Linf (fun x => X.φ x - X'.φ x) + distA X X' ≤ D := by
    rw [hD, distE, add_comm]
    exact add_le_add (le_add_self) le_rfl
  have h1 : ∑ m ∈ Finset.range (N + 1),
      scaleNorm (Ioo 0 S) 2 (parNormDiff A A' (-(1 / 2)) (m + 2) 2 φ φ') ≤ K1 * D := by
    rw [hK1, Finset.sum_mul]
    refine Finset.sum_le_sum fun m _ => ?_
    exact le_add_self.trans ((hCl m X X' A A' φ φ' h h' hK).trans (mul_le_mul_right hD1 _))
  have h2 : ∑ m ∈ Finset.range (M + 1), jetDiff A A' (m + 1) 2 φ φ' S ≤ K2 * D := by
    rw [hK2, Finset.sum_mul]
    refine Finset.sum_le_sum fun m _ => ?_
    set w := ENNReal.ofReal (S ^ (-(1 / 2) + ((m + 1 : ℕ) : ℝ) / 2)) with hw
    have hw0 : w ≠ 0 := (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hS _)).ne'
    have hwt : w ≠ ⊤ := ENNReal.ofReal_ne_top
    have h3 : w * jetDiff A A' (m + 1) 2 φ φ' S ≤ Cl m * D := by
      have h4 : parNormDiff A A' (-(1 / 2)) (m + 1) 2 φ φ' S = w * jetDiff A A' (m + 1) 2 φ φ' S :=
        rfl
      rw [← h4]
      refine (le_supNorm (g := parNormDiff A A' (-(1 / 2)) (m + 1) 2 φ φ')
        (I := Ioc 0 S) ⟨hS, le_rfl⟩).trans ?_
      exact le_self_add.trans ((hCl m X X' A A' φ φ' h h' hK).trans (mul_le_mul_right hD1 _))
    calc jetDiff A A' (m + 1) 2 φ φ' S = w⁻¹ * (w * jetDiff A A' (m + 1) 2 φ φ' S) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hw0 hwt, one_mul]
      _ ≤ w⁻¹ * (Cl m * D) := mul_le_mul_right h3 _
      _ = c m * D := by rw [← mul_assoc]
  have h5 : eLpNorm (fun x : Plane => φ (S, x) - φ' (S, x)) ⊤ volume ≤ Cp * D :=
    (hCp X X' A A' φ φ' h h' hK).trans (mul_le_mul_right hφ _)
  rw [distE1, add_mul, add_mul, add_mul, add_mul, one_mul]
  exact add_le_add (add_le_add (add_le_add (add_le_add h1 hG) h2) hA) h5

/-- Each of the terms of `dist_{𝓔¹}` is bounded by `dist_{𝓔¹}`. -/
private lemma me_le_distE1 (N M : ℕ) (S : ℝ) (X X' : FEConfig) (A A' : HConn)
    (φ φ' : HPlane → ℂ) :
    (∑ m ∈ Finset.range (N + 1),
        scaleNorm (Ioo 0 S) 2 (parNormDiff A A' (-(1 / 2)) (m + 2) 2 φ φ') ≤
      distE1 N M S X X' A A' φ φ') ∧
    distG X X' ≤ distE1 N M S X X' A A' φ φ' ∧
    ∑ m ∈ Finset.range (M + 1), jetDiff A A' (m + 1) 2 φ φ' S ≤ distE1 N M S X X' A A' φ φ' ∧
    distA X X' ≤ distE1 N M S X X' A A' φ φ' ∧
    eLpNorm (fun x : Plane => φ (S, x) - φ' (S, x)) ⊤ volume ≤ distE1 N M S X X' A A' φ φ' ∧
    jetDiff A A' 1 2 φ φ' S ≤ distE1 N M S X X' A A' φ φ' := by
  set E := distE1 N M S X X' A A' φ φ' with hE
  set s1 := ∑ m ∈ Finset.range (N + 1),
      scaleNorm (Ioo 0 S) 2 (parNormDiff A A' (-(1 / 2)) (m + 2) 2 φ φ') with hs1
  have hs1E : s1 ≤ E := by
    rw [hE, distE1, ← hs1]
    exact le_trans (le_trans (le_trans le_self_add le_self_add) le_self_add) le_self_add
  have hGE : distG X X' ≤ E := by
    rw [hE, distE1]
    exact le_trans (le_trans (le_trans le_add_self le_self_add) le_self_add) le_self_add
  have hJE : ∑ m ∈ Finset.range (M + 1), jetDiff A A' (m + 1) 2 φ φ' S ≤ E := by
    rw [hE, distE1]
    exact le_trans (le_trans le_add_self le_self_add) le_self_add
  have hAE : distA X X' ≤ E := by
    rw [hE, distE1]
    exact le_trans le_add_self le_self_add
  have hφE : eLpNorm (fun x : Plane => φ (S, x) - φ' (S, x)) ⊤ volume ≤ E := by
    rw [hE, distE1]
    exact le_add_self
  have hj : jetDiff A A' 1 2 φ φ' S ≤ E :=
    (Finset.single_le_sum (f := fun m => jetDiff A A' (m + 1) 2 φ φ' S) (fun _ _ => zero_le)
      (Finset.mem_range.2 (Nat.succ_pos M))).trans hJE
  exact ⟨hs1E, hGE, hJE, hAE, hφE, hj⟩

/-- The trace map is Lipschitz: `dist_𝔈 ≲ dist_{𝓔¹}`. -/
theorem distE_le_distE1 {lam S : ℝ} (hlam : 0 < lam) {N : ℕ} (hN : 2 ≤ N) (M : ℕ) : ∃ C : ℝ≥0,
    ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ), IsSmoothExt lam S X A φ →
    IsSmoothExt lam S X' A' φ' →
    distE X X' ≤ C * distE1 N M S X X' A A' φ φ' := by
  obtain ⟨Ct, hCt⟩ := covD_diff_trace (S := S) hlam
  set w : ℝ≥0∞ := ENNReal.ofReal (S ^ (1 / 2 : ℝ)) with hw
  set K : ℝ≥0∞ := Ct * 3 + 1 + 1 + (1 + w) with hK
  have hKt : K ≠ ⊤ := by
    rw [hK, hw]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofNat_ne_top, ENNReal.one_ne_top⟩,
      ENNReal.one_ne_top⟩, ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩⟩
  refine ⟨K.toNNReal, fun X X' A A' φ φ' h h' => me_const hKt ?_⟩
  obtain ⟨hS, T, hST, hf, hf'⟩ := me_flows hlam h h'
  set E := distE1 N M S X X' A A' φ φ' with hE
  set s1 := ∑ m ∈ Finset.range (N + 1),
      scaleNorm (Ioo 0 S) 2 (parNormDiff A A' (-(1 / 2)) (m + 2) 2 φ φ') with hs1
  obtain ⟨hs1E, hGE, hJE, hAE, hφE, hj⟩ :
      s1 ≤ E ∧ distG X X' ≤ E ∧ ∑ m ∈ Finset.range (M + 1), jetDiff A A' (m + 1) 2 φ φ' S ≤ E ∧
      distA X X' ≤ E ∧ eLpNorm (fun x : Plane => φ (S, x) - φ' (S, x)) ⊤ volume ≤ E ∧
      jetDiff A A' 1 2 φ φ' S ≤ E := me_le_distE1 N M S X X' A A' φ φ'
  have h3 : ∑ m ∈ Finset.range 3,
      scaleNorm (Ioo 0 S) 2 (parNormDiff A A' (-(1 / 2)) (m + 2) 2 φ φ') ≤ E :=
    (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))).trans hs1E
  have h0 : scaleNorm (Ioo 0 S) 2 (parNormDiff A A' (-(1 / 2)) 2 2 φ φ') ≤ E :=
    (Finset.single_le_sum (f := fun m =>
      scaleNorm (Ioo 0 S) 2 (parNormDiff A A' (-(1 / 2)) (m + 2) 2 φ φ')) (fun _ _ => zero_le)
      (Finset.mem_range.2 (Nat.succ_pos N))).trans hs1E
  have hD : distDφ X X' ≤ (Ct * 3) * E := by
    refine (hCt X X' A A' φ φ' h h').trans ?_
    rw [mul_assoc]
    refine mul_le_mul_right ?_ _
    refine (add_le_add (add_le_add hAE hj) h3).trans_eq ?_
    ring
  have hφ : normL2Linf (fun x => X.φ x - X'.φ x) ≤ (1 + w) * E := by
    refine (phi_trace hS hST hf hf').trans ?_
    rw [add_mul, one_mul]
    exact add_le_add hφE (mul_le_mul_right h0 _)
  rw [distE, hK, add_mul, add_mul, add_mul _ (1 : ℝ≥0∞), one_mul]
  exact add_le_add (add_le_add (add_le_add hD hGE) hAE) hφ

/-- The distance `dist_{𝓔⁰}` is weaker than `dist_{𝓔¹}` on configurations in Coulomb gauge. -/
theorem distE0_le_distE1 {lam S : ℝ} (hlam : 0 < lam) {N : ℕ} (hN : 1 ≤ N) (M : ℕ) : ∃ C : ℝ≥0,
    ∀ (X X' : FEConfig) (A A' : HConn) (φ φ' : HPlane → ℂ), IsSmoothExt lam S X A φ →
    IsSmoothExt lam S X' A' φ' → X.IsCoulomb → X'.IsCoulomb →
    distE0 N M S X X' A A' φ φ' ≤ C * distE1 N M S X X' A A' φ φ' := by
  by_cases hS : 0 < S
  swap
  · exact ⟨0, fun X X' A A' φ φ' h _ _ _ => absurd (h.basic hlam).1 hS⟩
  obtain ⟨Cg, hCg⟩ := covD_diff_log
  obtain ⟨KA, hKA, hAS⟩ := me_distAS M hS
  set k : ℝ := 4 * S ^ (1 / 4 : ℝ) with hk
  have hk0 : 0 ≤ k := by positivity
  set W : ℝ≥0∞ := scaleNorm (Ioo 0 S) 2 (fun s => ENNReal.ofReal (s ^ (1 / 4 : ℝ))) with hW
  have hWm : AEMeasurable (fun s : ℝ => ENNReal.ofReal (s ^ (1 / 4 : ℝ)))
      (volume.restrict (Ioo 0 S)) :=
    ((Real.continuous_rpow_const (by norm_num)).measurable.ennreal_ofReal).aemeasurable
  have hWt : W ≠ ⊤ := by
    rw [hW, scaleNorm_two_eq hWm]
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_
    have hint : IntegrableOn (fun r : ℝ => r ^ (-(1 / 2) : ℝ)) (Ioo 0 S) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff hS).2 (by norm_num)
    refine ne_top_of_le_ne_top hint.lintegral_lt_top.ne
      (setLIntegral_mono' measurableSet_Ioo fun s hs => le_of_eq ?_)
    have hs0 : 0 < s := hs.1
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul hs0.le, ← Real.rpow_neg_one, ← Real.rpow_add hs0]
    norm_num
  set w : ℝ≥0∞ := ENNReal.ofReal (S ^ (1 / 2 : ℝ)) with hw
  set K1 : ℝ≥0∞ := (∑ _m ∈ Finset.range (N + 1), w) + ENNReal.ofReal k * Cg * 3 * W with hK1
  have hK1t : K1 ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top, ?_⟩
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.coe_ne_top) ENNReal.ofNat_ne_top) hWt
  have hKt : K1 + 1 + 1 + KA + 1 ≠ ⊤ := by
    simp [hK1t, hKA]
  refine ⟨(K1 + 1 + 1 + KA + 1).toNNReal, fun X X' A A' φ φ' h h' hco hco' => me_const hKt ?_⟩
  obtain ⟨-, T, hST, hf, hf'⟩ := me_flows hlam h h'
  set E := distE1 N M S X X' A A' φ φ' with hE
  set s1 := ∑ m ∈ Finset.range (N + 1),
      scaleNorm (Ioo 0 S) 2 (parNormDiff A A' (-(1 / 2)) (m + 2) 2 φ φ') with hs1
  obtain ⟨hs1E, hGE, hJE, hAE, hφE, hj⟩ :
      s1 ≤ E ∧ distG X X' ≤ E ∧ ∑ m ∈ Finset.range (M + 1), jetDiff A A' (m + 1) 2 φ φ' S ≤ E ∧
      distA X X' ≤ E ∧ eLpNorm (fun x : Plane => φ (S, x) - φ' (S, x)) ⊤ volume ≤ E ∧
      jetDiff A A' 1 2 φ φ' S ≤ E := me_le_distE1 N M S X X' A A' φ φ'
  have hterm : ∀ m < N + 1,
      scaleNorm (Ioo 0 S) 2 (parNormDiff A A' (-(1 / 2)) (m + 2) 2 φ φ') ≤ E := fun m hm =>
    (Finset.single_le_sum (f := fun m =>
      scaleNorm (Ioo 0 S) 2 (parNormDiff A A' (-(1 / 2)) (m + 2) 2 φ φ')) (fun _ _ => zero_le)
      (Finset.mem_range.2 hm)).trans hs1E
  have hFE : eLpNorm (fun x => X.F x - X'.F x) 2 volume ≤ E := by
    refine le_trans ?_ hAE
    have e : (fun x => X.F x - X'.F x) =
        (fun x => X.da 0 1 x - X'.da 0 1 x) - fun x => X.da 1 0 x - X'.da 1 0 x := by
      funext x
      simp only [FEConfig.F, Pi.sub_apply]
      ring
    rw [e, distA]
    refine (eLpNorm_sub_le one_le_two).trans (le_trans ?_ le_add_self)
    simp only [Fin.sum_univ_two]
    exact add_le_add le_add_self le_self_add
  -- order one
  have hone : scaleNorm (Ioo 0 S) 2 (parNormDiff A A' 0 1 2 φ φ') ≤
      ENNReal.ofReal k * Cg * 3 * W * E := by
    have hm := aemeasurable_parNormDiff (S := T) hf.ym.smooth hf'.ym.smooth hf.smooth hf'.smooth
      0 1 2
    have hm' : AEMeasurable (parNormDiff A A' 0 1 2 φ φ') (volume.restrict (Ioo 0 S)) :=
      hm.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hST.le) le_rfl)
    set c : ℝ≥0∞ := ENNReal.ofReal k * Cg * E with hc
    have hpt : ∀ s ∈ Ioo 0 S, parNormDiff A A' 0 1 2 φ φ' s ≤
        c * ENNReal.ofReal (s ^ (1 / 4 : ℝ)) := by
      intro s hs
      have hs0 : 0 < s := hs.1
      have h1 := hCg lam S X X' A A' φ φ' s hlam h h' ⟨hs.1, hs.2.le⟩
      set L := Real.log (S / s) ^ (1 / 2 : ℝ) with hL
      have hx : 1 ≤ S / s := (one_le_div hs0).2 hs.2.le
      have hlog0 : 0 ≤ Real.log (S / s) := Real.log_nonneg hx
      have hL0 : 0 ≤ L := Real.rpow_nonneg hlog0 _
      have h2 : jetDiff A A' 1 2 φ φ' s ≤ Cg * (ENNReal.ofReal (2 + L) * E) := by
        refine h1.trans (mul_le_mul_right ?_ _)
        have h3 : scaleNorm (Ioo s S) 2 (parNormDiff A A' (-(1 / 2)) 3 2 φ φ') ≤ E :=
          (scaleNorm_mono_set (Ioo_subset_Ioo_left hs0.le) _ _).trans
            (hterm 1 (by omega))
        refine (add_le_add (add_le_add hj (mul_le_mul_right h3 _)) hFE).trans_eq ?_
        rw [ENNReal.ofReal_add zero_le_two hL0, ENNReal.ofReal_ofNat]
        ring
      have hLle : L ≤ 2 * (S / s) ^ (1 / 4 : ℝ) := by
        have h4 := Real.log_le_rpow_div (zero_le_one.trans hx) (ε := 1 / 2) (by norm_num)
        have h5 : Real.log (S / s) ≤ (2 * (S / s) ^ (1 / 4 : ℝ)) ^ 2 := by
          refine h4.trans ?_
          have h6 : ((S / s) ^ (1 / 4 : ℝ)) ^ 2 = (S / s) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hx)]
            norm_num
          have h7 := Real.rpow_nonneg (zero_le_one.trans hx) (1 / 2 : ℝ)
          rw [mul_pow, h6]
          linarith only [h7]
        rw [hL, ← Real.sqrt_eq_rpow]
        exact (Real.sqrt_le_left (by positivity)).2 h5
      have hreal : s ^ (1 / 2 : ℝ) * (2 + L) ≤ k * s ^ (1 / 4 : ℝ) := by
        have h4 : s ^ (1 / 2 : ℝ) = s ^ (1 / 4 : ℝ) * s ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add hs0]; norm_num
        have h5 : s ^ (1 / 4 : ℝ) ≤ S ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow hs0.le hs.2.le (by norm_num)
        have h6 : s ^ (1 / 4 : ℝ) * L ≤ 2 * S ^ (1 / 4 : ℝ) := by
          refine (mul_le_mul_of_nonneg_left hLle (Real.rpow_nonneg hs0.le _)).trans_eq ?_
          rw [Real.div_rpow hS.le hs0.le]
          have : s ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
          field_simp
        have h7 := Real.rpow_nonneg hs0.le (1 / 4 : ℝ)
        rw [h4, hk]
        nlinarith only [h5, h6, h7]
      have h8 : parNormDiff A A' 0 1 2 φ φ' s =
          ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * jetDiff A A' 1 2 φ φ' s := by
        rw [parNormDiff, jetDiff, zero_add, Nat.cast_one]
      rw [h8]
      refine (mul_le_mul_right h2 _).trans ?_
      calc ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * (Cg * (ENNReal.ofReal (2 + L) * E))
          = ENNReal.ofReal (s ^ (1 / 2 : ℝ) * (2 + L)) * (Cg * E) := by
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _)]; ring
        _ ≤ ENNReal.ofReal (k * s ^ (1 / 4 : ℝ)) * (Cg * E) :=
            mul_le_mul_left (ENNReal.ofReal_le_ofReal hreal) _
        _ = c * ENNReal.ofReal (s ^ (1 / 4 : ℝ)) := by
            rw [ENNReal.ofReal_mul hk0, hc]; ring
    by_cases hEt : E = ⊤
    · have h3 : ENNReal.ofReal k * Cg * 3 * W * E = ⊤ ∨ Cg = 0 ∨ W = 0 := by
        by_cases h4 : (Cg : ℝ≥0∞) = 0
        · exact Or.inr (Or.inl (by exact_mod_cast h4))
        by_cases h5 : W = 0
        · exact Or.inr (Or.inr h5)
        refine Or.inl ?_
        rw [hEt]
        refine ENNReal.mul_top (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ h4) three_ne_zero) h5)
        exact (ENNReal.ofReal_pos.2 (by rw [hk]; positivity)).ne'
      rcases h3 with h3 | h3 | h3
      · rw [h3]; exact le_top
      · have h6 : ∀ s ∈ Ioo 0 S, parNormDiff A A' 0 1 2 φ φ' s ≤ 0 := fun s hs => by
          simpa [hc, h3] using hpt s hs
        refine (scaleNorm_mono measurableSet_Ioo hm' h6).trans ?_
        simp [scaleNorm]
      · exfalso
        have h6 : W ≠ 0 := by
          rw [hW, scaleNorm_two_eq hWm]
          refine (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 fun h7 => ?_)
            (by norm_num)).ne'
          have h8 : AEMeasurable (fun s : ℝ => ENNReal.ofReal (s ^ (1 / 4 : ℝ)) ^ 2 *
              ENNReal.ofReal s⁻¹) (volume.restrict (Ioo 0 S)) :=
            (hWm.pow_const 2).mul (measurable_inv.ennreal_ofReal).aemeasurable
          rw [lintegral_eq_zero_iff' h8] at h7
          have h9 : ∀ᵐ s ∂volume.restrict (Ioo 0 S), False := by
            filter_upwards [h7, ae_restrict_mem measurableSet_Ioo] with s hs hs'
            have hs0 : 0 < s := hs'.1
            simp only [Pi.zero_apply, mul_eq_zero, pow_eq_zero_iff two_ne_zero,
              ENNReal.ofReal_eq_zero] at hs
            rcases hs with hs | hs
            · exact absurd hs (not_le.2 (Real.rpow_pos_of_pos hs0 _))
            · exact absurd hs (not_le.2 (inv_pos.2 hs0))
          rw [eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero,
            Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at h9
          exact absurd h9 (not_le.2 hS)
        exact h6 h3
    · have hct : c ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ENNReal.coe_ne_top) hEt
      refine (scaleNorm_mono measurableSet_Ioo hm' hpt).trans ?_
      have h3 := scaleNorm_const_mul_le (I := Ioo 0 S) (q := 2) c.toNNReal hWm
      rw [ENNReal.coe_toNNReal hct, ← hW] at h3
      refine h3.trans ?_
      calc c * W = c * W * 1 := (mul_one _).symm
        _ ≤ c * W * 3 := mul_le_mul_right (by norm_num) _
        _ = ENNReal.ofReal k * Cg * 3 * W * E := by rw [hc]; ring
  -- the higher orders
  have hhigh : ∀ m < N + 1,
      scaleNorm (Ioo 0 S) 2 (parNormDiff A A' 0 (m + 1 + 1) 2 φ φ') ≤ w * E := by
    intro m hm
    have hmm := (aemeasurable_parNormDiff (S := T) hf.ym.smooth hf'.ym.smooth hf.smooth hf'.smooth
      (-(1 / 2)) (m + 2) 2).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right hST.le) le_rfl)
    have hmm0 := (aemeasurable_parNormDiff (S := T) hf.ym.smooth hf'.ym.smooth hf.smooth
      hf'.smooth 0 (m + 2) 2).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right hST.le) le_rfl)
    have hpt : ∀ s ∈ Ioo 0 S, parNormDiff A A' 0 (m + 2) 2 φ φ' s ≤
        w * parNormDiff A A' (-(1 / 2)) (m + 2) 2 φ φ' s := by
      intro s hs
      have hs0 : 0 < s := hs.1
      rw [parNormDiff, parNormDiff, ← mul_assoc, hw, ← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have h1 : s ^ ((0 : ℝ) + ((m + 2 : ℕ) : ℝ) / 2) =
          s ^ (1 / 2 : ℝ) * s ^ (-(1 / 2) + ((m + 2 : ℕ) : ℝ) / 2) := by
        rw [← Real.rpow_add hs0]; congr 1; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs0.le hs.2.le (by norm_num))
        (Real.rpow_nonneg hs0.le _)
    refine (scaleNorm_mono measurableSet_Ioo hmm0 hpt).trans ?_
    have h3 := scaleNorm_const_mul_le (I := Ioo 0 S) (q := 2) w.toNNReal hmm
    rw [ENNReal.coe_toNNReal (by rw [hw]; exact ENNReal.ofReal_ne_top)] at h3
    exact h3.trans (mul_le_mul_right (hterm m hm) _)
  have h1 : ∑ m ∈ Finset.range (N + 2),
      scaleNorm (Ioo 0 S) 2 (parNormDiff A A' 0 (m + 1) 2 φ φ') ≤ K1 * E := by
    rw [Finset.sum_range_succ', hK1, add_mul, Finset.sum_mul]
    exact add_le_add (Finset.sum_le_sum fun m hm => hhigh m (Finset.mem_range.1 hm)) hone
  have h2 : eLpNorm (fun x => X.G x - X'.G x) 2 volume ≤ E :=
    le_trans le_self_add hGE
  have h4 : distAS M S A A' ≤ KA * E :=
    (hAS T X X' A A' φ φ' hST hf hf' hco hco').trans (mul_le_mul_right hAE _)
  rw [distE0, add_mul, add_mul, add_mul, add_mul, one_mul]
  exact add_le_add (add_le_add (add_le_add (add_le_add h1 h2) hJE) h4) hφE

end Magnetic
