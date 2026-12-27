module

public import css_gwp.Caloric.Existence.SourceBounds

/-!
# The first estimate of the lower order terms in `L⁴ + L²`
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic.Existence

open Magnetic.Heat

variable {X : FEConfig} {S : ℝ} {u₀ v₀ : Plane → ℂ} {u v : HPlane → ℂ} {B : ℝ≥0∞}

/-- The terms `|A|² U` in `L²`. -/
theorem eLpNorm_sq_mul_le (hA : ∀ k, eLpNorm (X.a k) 4 volume ≤ B)
    (hu : LinSol X.a S ⊤ u₀ B u) (hv : LinSol X.a S 4 v₀ B v) (k : Fin 2) {r : ℝ}
    (hr : r ∈ Ioo 0 S) :
    eLpNorm (fun x => (hc X k (r, x) : ℂ) * (hc X k (r, x) : ℂ) * u (r, x)) 2 volume ≤
        B * B * B ∧
      eLpNorm (fun x => (hc X k (r, x) : ℂ) * (hc X k (r, x) : ℂ) * v (r, x)) 2 volume ≤
        ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) * B * B * B := by
  have ham : AEStronglyMeasurable (fun x => (hc X k (r, x) : ℂ)) volume :=
    aestronglyMeasurable_hc k hr
  have ha4 : eLpNorm (fun x => (hc X k (r, x) : ℂ)) 4 volume ≤ B :=
    eLpNorm_hc_le_of_bound hA k hr.1
  have hum := hu.aestronglyMeasurable_slice hr
  have hvm := hv.aestronglyMeasurable_slice hr
  constructor
  · have h1 : eLpNorm (fun x => (hc X k (r, x) : ℂ) * (hc X k (r, x) : ℂ)) 2 volume ≤ B * B :=
      (eLpNorm_mul_four ham ham).trans
        (mul_le_mul' ha4 ha4)
    rw [eLpNorm_congr_ae (g := fun x => u (r, x) * ((hc X k (r, x) : ℂ) * (hc X k (r, x) : ℂ)))
      (Eventually.of_forall fun x => mul_comm _ _)]
    refine (eLpNorm_mul_bdd hum (ham.mul ham)
      (Eventually.of_forall (hu.enorm_le hr))).trans ((mul_le_mul_right h1 _).trans_eq (by ring))
  · have h1 : eLpNorm (fun x => (hc X k (r, x) : ℂ) * v (r, x)) 2 volume ≤ B * B :=
      (eLpNorm_mul_four ham hvm).trans
        (mul_le_mul' ha4 (hv.bound r hr))
    rw [eLpNorm_congr_ae (g := fun x => (hc X k (r, x) : ℂ) * ((hc X k (r, x) : ℂ) * v (r, x)))
      (Eventually.of_forall fun x => mul_assoc _ _ _)]
    refine (eLpNorm_mul_bdd ham (ham.mul hvm)
      (Eventually.of_forall (enorm_hc_le_of_bound hA k hr.1))).trans
      ((mul_le_mul_right h1 _).trans_eq (by ring))

/-- The first splitting of the lower order terms: each part is `O(r^{-1/2})`. -/
theorem eLpNorm_first_pass (hB1 : 1 ≤ B) (hA : ∀ k, eLpNorm (X.a k) 4 volume ≤ B)
    (hu : LinSol X.a S ⊤ u₀ B u) (hv : LinSol X.a S 4 v₀ B v) {r : ℝ} (hr : r ∈ Ioo 0 S) :
    eLpNorm (fun x => ∑ k, (‖(hc X k (r, x) : ℂ) * fderiv ℝ u (r, x) (ex k)‖ₑ +
        ‖(hc X k (r, x) : ℂ) * fderiv ℝ u (r, x) (ex k)‖ₑ)) 4 volume ≤
      8 * (ENNReal.ofReal (max 1 S) * ENNReal.ofReal (max 1 S) * B * B * B) *
        ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) ∧
    eLpNorm (fun x => ∑ k, (‖(hc X k (r, x) : ℂ) * (hc X k (r, x) : ℂ) * u (r, x)‖ₑ +
        (‖(hc X k (r, x) : ℂ) * fderiv ℝ v (r, x) (ex k)‖ₑ +
          ‖(hc X k (r, x) : ℂ) * fderiv ℝ v (r, x) (ex k)‖ₑ) +
        ‖(hc X k (r, x) : ℂ) * (hc X k (r, x) : ℂ) * v (r, x)‖ₑ)) 2 volume ≤
      8 * (ENNReal.ofReal (max 1 S) * ENNReal.ofReal (max 1 S) * B * B * B) *
        ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) := by
  have h14 : (1 : ℝ≥0∞) ≤ 4 := by norm_num
  set c : ℝ≥0∞ := ENNReal.ofReal (max 1 S) with hcdef
  have hc1 : 1 ≤ c := one_le_ofReal_max_one S
  set a : Fin 2 → HPlane → ℂ := fun k z => (hc X k z : ℂ) with ha
  have ham : ∀ k, ∀ r ∈ Ioo 0 S, AEStronglyMeasurable (fun x => a k (r, x)) volume :=
    fun k r hr => aestronglyMeasurable_hc k hr
  have ha4 : ∀ k, ∀ r ∈ Ioo 0 S, eLpNorm (fun x => a k (r, x)) 4 volume ≤ B :=
    fun k r hr => eLpNorm_hc_le_of_bound hA k hr.1
  have hai : ∀ k, ∀ r ∈ Ioo 0 S, ∀ x, ‖a k (r, x)‖ₑ ≤
      ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) * B :=
    fun k r hr x => enorm_hc_le_of_bound hA k hr.1 x
  have hui : ∀ r ∈ Ioo 0 S, ∀ x, ‖u (r, x)‖ₑ ≤ B := fun r hr x => hu.enorm_le hr x
  have hum : ∀ r ∈ Ioo 0 S, AEStronglyMeasurable (fun x => u (r, x)) volume := fun r hr =>
    hu.aestronglyMeasurable_slice hr
  have hvm : ∀ r ∈ Ioo 0 S, AEStronglyMeasurable (fun x => v (r, x)) volume := fun r hr =>
    hv.aestronglyMeasurable_slice hr
  set P : ℝ → ℝ → ℝ≥0∞ := fun r α => ENNReal.ofReal (r ^ (-α)) with hP
  have hpow : ∀ r ∈ Ioo 0 S, ∀ α β : ℝ, α ≤ β → β - α ≤ 1 → P r α ≤ c * P r β :=
    fun r hr α β h h' => rpow_le_max hr h h'
  have hdui : ∀ k, ∀ r ∈ Ioo 0 S, ∀ x, ‖fderiv ℝ u (r, x) (ex k)‖ₑ ≤
      B * ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) := fun k r hr x => hu.enorm_dir_le k hr x
  have hdum : ∀ k, ∀ r ∈ Ioo 0 S,
      AEStronglyMeasurable (fun x => fderiv ℝ u (r, x) (ex k)) volume := fun k r hr =>
    hu.aestronglyMeasurable_dir_slice k hr
  have hdvm : ∀ k, ∀ r ∈ Ioo 0 S,
      AEStronglyMeasurable (fun x => fderiv ℝ v (r, x) (ex k)) volume := fun k r hr =>
    hv.aestronglyMeasurable_dir_slice k hr
  have haav : ∀ k, ∀ r ∈ Ioo 0 S,
      eLpNorm (fun x => a k (r, x) * a k (r, x) * u (r, x)) 2 volume ≤ B * B * B ∧
      eLpNorm (fun x => a k (r, x) * a k (r, x) * v (r, x)) 2 volume ≤
        P r (1 / 4) * B * B * B :=
    fun k r hr => eLpNorm_sq_mul_le hA hu hv k hr
  have hac : ∀ k, ContinuousOn (a k) (slab S) := fun k =>
    Complex.continuous_ofReal.comp_continuousOn (hc_smooth X k S).continuousOn
  set T1u : Fin 2 → HPlane → ℂ := fun k z => a k z * fderiv ℝ u z (ex k) with hT1u
  set T1v : Fin 2 → HPlane → ℂ := fun k z => a k z * fderiv ℝ v z (ex k) with hT1v
  set T2u : Fin 2 → HPlane → ℂ := fun k z => a k z * a k z * u z with hT2u
  set T2v : Fin 2 → HPlane → ℂ := fun k z => a k z * a k z * v z with hT2v
  have c1u : ∀ k, ContinuousOn (T1u k) (slab S) := fun k => (hac k).mul (hu.continuousOn_dir k)
  have c1v : ∀ k, ContinuousOn (T1v k) (slab S) := fun k => (hac k).mul (hv.continuousOn_dir k)
  have c2u : ∀ k, ContinuousOn (T2u k) (slab S) := fun k =>
    ((hac k).mul (hac k)).mul hu.smooth.continuousOn
  have c2v : ∀ k, ContinuousOn (T2v k) (slab S) := fun k =>
    ((hac k).mul (hac k)).mul hv.smooth.continuousOn
  set M0 : ℝ≥0∞ := 8 * (c * c * B * B * B) with hM0
  have hsumeq : ∀ (f : Fin 2 → Plane → ℝ≥0∞), (fun x => ∑ k, f k x) = f 0 + f 1 := fun f =>
    funext fun x => Fin.sum_univ_two _
  change eLpNorm (fun x => ∑ k, (‖T1u k (r, x)‖ₑ + ‖T1u k (r, x)‖ₑ)) 4 volume ≤ M0 * P r (1 / 2) ∧
    eLpNorm (fun x => ∑ k, (‖T2u k (r, x)‖ₑ + (‖T1v k (r, x)‖ₑ + ‖T1v k (r, x)‖ₑ) +
      ‖T2v k (r, x)‖ₑ)) 2 volume ≤ M0 * P r (1 / 2)
  have m : ∀ (f : HPlane → ℂ), ContinuousOn f (slab S) →
      AEStronglyMeasurable (fun x => f (r, x)) volume := fun f hf =>
    (continuous_slice_of_continuousOn_slab hf hr).aestronglyMeasurable
  have hq : (1 : ℝ≥0∞) ≤ c * P r (1 / 2) := by
    have h := hpow r hr 0 (1 / 2) (by norm_num) (by norm_num)
    simpa [hP] using h
  have hq4 : P r (1 / 4) ≤ c * P r (1 / 2) := hpow r hr _ _ (by norm_num) (by norm_num)
  constructor
  · have hk : ∀ k, eLpNorm (fun x => ‖T1u k (r, x)‖ₑ) 4 volume ≤
        (c * c * B * B * B) * P r (1 / 2) := by
      intro k
      rw [eLpNorm_eNorm _ (m _ (c1u k))]
      rw [eLpNorm_congr_ae (g := fun x => fderiv ℝ u (r, x) (ex k) * a k (r, x))
        (Eventually.of_forall fun x => mul_comm _ _)]
      refine (eLpNorm_mul_bdd (hdum k r hr) (ham k r hr)
        (Eventually.of_forall (hdui k r hr))).trans ((mul_le_mul_right (ha4 k r hr) _).trans ?_)
      change B * P r (1 / 2) * B ≤ _
      calc B * P r (1 / 2) * B = (1 * 1 * B * B * 1) * P r (1 / 2) := by ring
        _ ≤ _ := by gcongr
    have mk : ∀ k, AEStronglyMeasurable (fun x => ‖T1u k (r, x)‖ₑ) volume := fun k =>
      (m _ (c1u k)).eNorm.aestronglyMeasurable
    rw [hsumeq]
    refine (eLpNorm_add_le h14).trans ((add_le_add
      ((eLpNorm_add_le h14).trans (add_le_add (hk 0) (hk 0)))
      ((eLpNorm_add_le h14).trans (add_le_add (hk 1) (hk 1)))).trans ?_)
    rw [hM0]
    calc _ = 4 * ((c * c * B * B * B) * P r (1 / 2)) := by ring
      _ ≤ 8 * ((c * c * B * B * B) * P r (1 / 2)) := by
        gcongr; norm_num
      _ = _ := by ring
  · have hk : ∀ k, eLpNorm (fun x => ‖T2u k (r, x)‖ₑ + (‖T1v k (r, x)‖ₑ + ‖T1v k (r, x)‖ₑ) +
        ‖T2v k (r, x)‖ₑ) 2 volume ≤ 4 * ((c * c * B * B * B) * P r (1 / 2)) := by
      intro k
      have h1 : eLpNorm (fun x => ‖T2u k (r, x)‖ₑ) 2 volume ≤
          (c * c * B * B * B) * P r (1 / 2) := by
        rw [eLpNorm_eNorm _ (m _ (c2u k))]
        refine (haav k r hr).1.trans ?_
        calc B * B * B = 1 * B * B * B * 1 := by ring
          _ ≤ 1 * B * B * B * (c * P r (1 / 2)) := by gcongr
          _ = (1 * c * B * B * B) * P r (1 / 2) := by ring
          _ ≤ _ := by gcongr
      have h3 : eLpNorm (fun x => ‖T1v k (r, x)‖ₑ) 2 volume ≤
          (c * c * B * B * B) * P r (1 / 2) := by
        rw [eLpNorm_eNorm _ (m _ (c1v k))]
        refine (eLpNorm_mul_four (ham k r hr) (hdvm k r hr)).trans
          ((mul_le_mul' (ha4 k r hr) (hv.grad r hr k)).trans ?_)
        change B * (B * P r (1 / 2)) ≤ _
        calc B * (B * P r (1 / 2)) = (1 * 1 * B * B * 1) * P r (1 / 2) := by ring
          _ ≤ _ := by gcongr
      have h5 : eLpNorm (fun x => ‖T2v k (r, x)‖ₑ) 2 volume ≤
          (c * c * B * B * B) * P r (1 / 2) := by
        rw [eLpNorm_eNorm _ (m _ (c2v k))]
        refine (haav k r hr).2.trans ?_
        calc P r (1 / 4) * B * B * B ≤ (c * P r (1 / 2)) * B * B * B := by gcongr
          _ = (1 * c * B * B * B) * P r (1 / 2) := by ring
          _ ≤ _ := by gcongr
      have mk : ∀ f : HPlane → ℂ, ContinuousOn f (slab S) →
          AEStronglyMeasurable (fun x => ‖f (r, x)‖ₑ) volume := fun f hf =>
        (m f hf).eNorm.aestronglyMeasurable
      refine (eLpNorm_add_le one_le_two).trans ((add_le_add ((eLpNorm_add_le one_le_two).trans
        (add_le_add h1 ((eLpNorm_add_le one_le_two).trans (add_le_add h3 h3))))
        h5).trans_eq ?_)
      ring
    rw [hsumeq]
    refine (eLpNorm_add_le one_le_two).trans ((add_le_add (hk 0) (hk 1)).trans_eq ?_)
    rw [hM0]
    ring

end Magnetic.Existence
