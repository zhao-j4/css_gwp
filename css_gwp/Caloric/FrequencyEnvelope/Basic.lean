module

public import css_gwp.Caloric.MetricDefs
public import css_gwp.Caloric.FrequencyEnvelope.Fields
public import css_gwp.Caloric.FrequencyEnvelope.Phi
public import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Caloric.SmoothExt
import css_gwp.Caloric.TraceMap
import css_gwp.Caloric.GaussTension.Derivative
import css_gwp.Magnetic.Covariant.Iterated

/-!
# Elementary lemmas for the frequency envelope

The components of the energy profile and elementary inequalities.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

namespace FreqEnv

/-! ### Elementary inequalities -/

/-- `(∑ f_i)² ≤ #ι ∑ f_i²`. -/
theorem sq_sum_le {ι : Type*} [Fintype ι] (f : ι → ℝ≥0∞) :
    (∑ i, f i) ^ 2 ≤ Fintype.card ι * ∑ i, f i ^ 2 := by
  have h := ENNReal.rpow_sum_le_const_mul_sum_rpow Finset.univ f (p := 2) one_le_two
  norm_num at h
  exact h

/-- `(a + b)² ≤ 2 (a² + b²)`. -/
theorem sq_add_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  have h := sq_sum_le ![a, b]
  simpa [Fin.sum_univ_two] using h

/-- `(a²)^{1/2} = a`. -/
theorem sq_rpow_half (a : ℝ≥0∞) : (a ^ 2) ^ (1 / 2 : ℝ) = a := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

/-- `(a^{1/2})² = a`. -/
theorem rpow_half_sq (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

/-- `ℓ²` norm of a perturbation. -/
theorem sqrt_sum_sq_le {n : ℕ} {f g h : Fin n → ℝ≥0∞} (hf : ∀ i, f i ≤ g i + h i) :
    (∑ i, f i ^ 2) ^ (1 / 2 : ℝ) ≤ (∑ i, g i ^ 2) ^ (1 / 2 : ℝ) + ∑ i, h i := by
  have h1 := ENNReal.Lp_add_le Finset.univ g h (p := 2) one_le_two
  simp only [ENNReal.rpow_two] at h1
  have h2 : (∑ i, h i ^ 2) ^ (1 / 2 : ℝ) ≤ ∑ i, h i := by
    refine (Finset.le_sum_of_subadditive (fun x : ℝ≥0∞ => x ^ (1 / 2 : ℝ))
      (ENNReal.zero_rpow_of_pos (by norm_num)).le
      (fun a b => ENNReal.rpow_add_le_add_rpow a b (by norm_num) (by norm_num))
      Finset.univ fun i => h i ^ 2).trans_eq ?_
    exact Finset.sum_congr rfl fun i _ => sq_rpow_half _
  refine le_trans (ENNReal.rpow_le_rpow ?_ (by norm_num)) (h1.trans (add_le_add le_rfl h2))
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left' (hf i) 2

/-- `∫_0^S (s/S)^a ds/s = 1/a`. -/
theorem lintegral_weight {S a : ℝ} (hS : 0 < S) (ha : 0 < a) :
    ∫⁻ s in Ioo 0 S, ENNReal.ofReal ((s / S) ^ a) * ENNReal.ofReal s⁻¹ =
      ENNReal.ofReal a⁻¹ := by
  have hint : IntegrableOn (fun s : ℝ => s ^ (a - 1)) (Ioo 0 S) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hS).2 (by linarith only [ha])
  have h1 : ∀ s ∈ Ioo 0 S, ENNReal.ofReal ((s / S) ^ a) * ENNReal.ofReal s⁻¹ =
      ENNReal.ofReal ((S ^ a)⁻¹) * ENNReal.ofReal (s ^ (a - 1)) := by
    intro s hs
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (div_pos hs.1 hS).le _),
      ← ENNReal.ofReal_mul (inv_nonneg.2 (Real.rpow_nonneg hS.le _)),
      Real.div_rpow hs.1.le hS.le, Real.rpow_sub_one hs.1.ne']
    congr 1
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioo h1,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => Real.rpow_nonneg hs.1.le _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hS.le,
    integral_rpow (Or.inl (by linarith only [ha])), sub_add_cancel,
    Real.zero_rpow ha.ne', sub_zero, ← ENNReal.ofReal_mul
      (inv_nonneg.2 (Real.rpow_nonneg hS.le _))]
  congr 1
  have : S ^ a ≠ 0 := (Real.rpow_pos_of_pos hS _).ne'
  field_simp

/-- The square of an `L²_{ds/s}` bound. -/
theorem lintegral_sq_le_of_scaleNorm {I : Set ℝ} {F : ℝ → ℝ≥0∞} {B : ℝ≥0∞}
    (hF : AEMeasurable F (volume.restrict I)) (h : scaleNorm I 2 F ≤ B) :
    ∫⁻ s in I, F s ^ 2 * ENNReal.ofReal s⁻¹ ≤ B ^ 2 := by
  rw [scaleNorm_two_eq hF] at h
  have h2 := pow_le_pow_left' h 2
  rwa [rpow_half_sq] at h2

/-! ### The components of the energy profile -/

/-- The data `∂_b Ḡ`. -/
@[expose] noncomputable def gd (X : FEConfig) (b : Fin 2) (x : Plane) : ℂ := (X.dG b x : ℂ)

/-- The data `∂_b Ḡ` are in `L²`. -/
theorem memLp_gd (X : FEConfig) (b : Fin 2) : MemLp (gd X b) 2 volume :=
  (X.memLp_dG b).ofReal

/-- The norm of the complex data `∂_b Ḡ`. -/
theorem eLpNorm_gd (X : FEConfig) (b : Fin 2) :
    eLpNorm (gd X b) 2 volume = eLpNorm (X.dG b) 2 volume :=
  eLpNorm_congr_norm_ae (memLp_gd X b).aestronglyMeasurable (X.memLp_dG b).aestronglyMeasurable
    (Eventually.of_forall fun _ => Complex.norm_real _)

/-- The components of `s^{1/2} ∇^{(2)} e^{sΔ} Ḡ` and `s^{1/2} 𝐃^{(2)} φ`. -/
@[expose] noncomputable def fam (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) :
    (Fin 2 → Fin 2) ⊕ (Fin 2 → Fin 2) → HPlane → ℂ :=
  Sum.elim (fun J => gU (gd X (J 1)) (J 0)) (fun J => pU A φ J)

/-- The components of the energy profile are smooth. -/
theorem contDiffOn_fam {T : ℝ} {X : FEConfig} {A : HConn} {φ : HPlane → ℂ}
    (h : IsCaloricFlow T X A φ) (i) : ContDiffOn ℝ ∞ (fam X A φ i) (slab T) := by
  rcases i with J | J
  exacts [contDiffOn_gU (memLp_gd X _) T _, contDiffOn_pU h J]

/-- The Gauss part of the energy profile. -/
theorem gauss_part (X : FEConfig) {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (s ^ (1 / 2 : ℝ)) * gradNorm 2 2 (heat s X.G) =
      ∑ J : Fin 2 → Fin 2,
        eLpNorm (fun x : Plane => gU (gd X (J 1)) (J 0) (s, x)) 2 volume := by
  have hG2 : MemLp (fun x => (X.G x : ℂ)) ⊤ volume := X.memLp_G.ofReal
  have hG : MemLp X.G ⊤ volume := X.memLp_G
  have hadm := Heat.heatAdm_of_memLp le_top hG
  have hadmc := Heat.heatAdm_of_memLp le_top hG2
  have hsm : ContDiff ℝ ∞ (heat s X.G) := Heat.contDiff_heat hadm hs
  have hc : heat s (fun x => (X.G x : ℂ)) = fun x => ((heat s X.G x : ℝ) : ℂ) := by
    funext x
    exact Heat.heat_clm hadm Complex.ofRealCLM hs x
  rw [gradNorm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  have hJ : List.ofFn J = [J 0, J 1] := by simp [List.ofFn_succ]
  rw [eLpNorm_gU (memLp_gd X _) _ hs, hJ]
  congr 1
  have h1 : iterD e [J 1] (heat s (fun x => (X.G x : ℂ))) = heat s (gd X (J 1)) := by
    funext x
    exact Heat.fderiv_heat_of_hasWeakPartial hadmc
      (Heat.heatAdm_of_memLp one_le_two (memLp_gd X _))
      (hasWeakPartial_gauss_data X (J 1)) hs x
  have h2 : iterD e [J 0] (heat s (gd X (J 1))) =
      fun x => ((iterD e [J 0, J 1] (heat s X.G) x : ℝ) : ℂ) := by
    have h3 : iterD e [J 0, J 1] (heat s (fun x => (X.G x : ℂ))) =
        iterD e [J 0] (heat s (gd X (J 1))) := by
      rw [← h1]
      rfl
    rw [← h3, hc]
    funext x
    exact iterD_ofReal isOpen_univ hsm.contDiffOn e [J 0, J 1] (mem_univ x)
  rw [h2]
  have hm : Continuous (iterD e [J 0, J 1] (heat s X.G)) :=
    (contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ hsm.contDiffOn e [J 0, J 1])).continuous
  exact eLpNorm_congr_norm_ae hm.aestronglyMeasurable
    (Complex.continuous_ofReal.comp hm).aestronglyMeasurable
    (Eventually.of_forall fun _ => (Complex.norm_real _).symm)

/-- The energy profile in terms of its components. -/
theorem energyProfile_eq (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) {s : ℝ}
    (hs : 0 < s) : energyProfile X A φ s =
      (∑ J : Fin 2 → Fin 2,
          eLpNorm (fun x : Plane => gU (gd X (J 1)) (J 0) (s, x)) 2 volume) ^ 2 +
        (∑ J : Fin 2 → Fin 2, eLpNorm (fun x : Plane => pU A φ J (s, x)) 2 volume) ^ 2 := by
  rw [energyProfile, gauss_part X hs, sum_eLpNorm_pU hs]

/-- `√(Σ ‖u_i(s)‖²)`. -/
@[expose] noncomputable def vnorm {ι : Type} [Fintype ι] (u : ι → HPlane → ℂ) (s : ℝ) : ℝ≥0∞ :=
  (∑ i, eLpNorm (fun x : Plane => u i (s, x)) 2 volume ^ 2) ^ (1 / 2 : ℝ)

/-- `√𝚎¹` is bounded by the `ℓ²` norm of the components. -/
theorem rootProfile_le (X : FEConfig) (A : HConn) (φ : HPlane → ℂ) {s : ℝ} (hs : 0 < s) :
    rootProfile X A φ s ≤ 2 * vnorm (fam X A φ) s := by
  have h2 : (2 : ℝ≥0∞) * vnorm (fam X A φ) s =
      (4 * ∑ i, eLpNorm (fun x : Plane => fam X A φ i (s, x)) 2 volume ^ 2) ^ (1 / 2 : ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), vnorm,
      show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, sq_rpow_half]
  rw [h2, rootProfile, energyProfile_eq X A φ hs, Fintype.sum_sum_type, mul_add]
  refine ENNReal.rpow_le_rpow (add_le_add ?_ ?_) (by norm_num)
  · refine (sq_sum_le _).trans_eq ?_
    norm_num [fam]
  · refine (sq_sum_le _).trans_eq ?_
    norm_num [fam]

/-- Measurability of a sum of slice norms. -/
theorem aemeasurable_sum_slice {S : ℝ} {ι : Type*} [Fintype ι] {u : ι → HPlane → ℂ}
    (hu : ∀ i, ContDiffOn ℝ ∞ (u i) (slab S)) :
    AEMeasurable (fun s => ∑ i, eLpNorm (fun x : Plane => u i (s, x)) 2 volume)
      (volume.restrict (Ioo 0 S)) :=
  Finset.aemeasurable_fun_sum _ fun i _ => aemeasurable_sliceNorm (hu i).continuousOn 2

/-- Sublinearity of the envelope. -/
theorem maxEnv_le_mul_add {S s : ℝ} {f g h : ℝ → ℝ≥0∞} {c : ℝ≥0∞}
    (hf : ∀ r ∈ Ioc 0 S, f r ≤ g r + c * h r) :
    maxEnv S f s ≤ maxEnv S g s + c * maxEnv S h s := by
  refine iSup₂_le fun r hr => ?_
  refine (mul_le_mul' le_rfl (hf r hr)).trans ?_
  rw [mul_add, mul_left_comm _ c]
  refine add_le_add ?_ (mul_le_mul' le_rfl ?_)
  · exact le_iSup₂ (f := fun r (_ : r ∈ Ioc 0 S) =>
      ENNReal.ofReal (min ((r / s) ^ (1 / 1000 : ℝ)) ((s / r) ^ (1 / 1000 : ℝ))) * g r) r hr
  · exact le_iSup₂ (f := fun r (_ : r ∈ Ioc 0 S) =>
      ENNReal.ofReal (min ((r / s) ^ (1 / 1000 : ℝ)) ((s / r) ^ (1 / 1000 : ℝ))) * h r) r hr

end FreqEnv

end Magnetic
