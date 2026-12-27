module

public import css_gwp.Strichartz.Defs
public import css_gwp.Tension.Main.FieldBounds
public import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Caloric.Energy

/-!
# `L^∞` bounds of the fields by the control parameter

Section 8 of the paper. For a smooth solution of (dP-CSS), the derivatives of `F₁₂(t, s)` and
`F_{tj}(t, s)` are bounded in `L^∞_x` by the control parameter `𝒞^♯(t, s)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

variable {lam T S s : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}

/-- The connection at a fixed heat-time is smooth on the open slab. -/
theorem IsSmoothDP.contDiffOn_atS (h : IsSmoothDP lam T S A φ X) (hs : s ∈ Icc 0 S) :
    ContDiffOn ℝ ∞ (A.atS s) (slab T) := by
  have h1 : ContDiffOn ℝ ∞ (fun z : HPlane => A (s, z)) (slab T) :=
    h.smooth_A.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun z hz => ⟨hs, Ioo_subset_Icc_self hz.1, mem_univ _⟩
  exact h1.clm_comp contDiffOn_const

/-- The magnetic field of `A.atS s` restricts on time slices to `F₁₂(t, s)`. -/
private theorem magField_slice (h : IsSmoothDP lam T S A φ X) (hs : s ∈ Icc 0 S) {t : ℝ}
    (ht : t ∈ Ioo 0 T) :
    (fun x : Plane => curv (A.atS s) (ex 0) (ex 1) (t, x)) = A.mag t s := by
  funext x
  have hz : ((t, x) : HPlane) ∈ slab T := ⟨ht, mem_univ x⟩
  have hA : DifferentiableAt ℝ (A.atS s) (t, x) :=
    ((h.contDiffOn_atS hs).contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz)).differentiableAt
      (by simp)
  have key : ∀ (v w : Plane), fderiv ℝ (fun y => A.atS s y (0, w)) (t, x) (0, v) =
      fderiv ℝ (fun y => sliceA (A.atS s) t y w) x v := by
    intro v w
    rw [← fderiv_slice (f := fun y => A.atS s y (0, w))
      (hA.clm_apply (differentiableAt_const _))]
    simp only [sliceA_apply]
  change _ = curv (sliceA (A.atS s) t) (e 0) (e 1) x
  unfold curv
  rw [show ex 0 = ((0, e 0) : HPlane) from rfl, show ex 1 = ((0, e 1) : HPlane) from rfl,
    key, key]

/-- A word of derivatives of the curvature, on a time slice. -/
theorem iterD_curv_slice (h : IsSmoothDP lam T S A φ X) (hs : s ∈ Icc 0 S) {t : ℝ}
    (ht : t ∈ Ioo 0 T) (v w : HPlane) (K : List (Fin 2)) :
    (fun x : Plane => iterD ex K (fun z => (curv (A.atS s) v w z : ℂ)) (t, x)) =
      fun x => ((iterD e K (fun y => curv (A.atS s) v w (t, y)) x : ℝ) : ℂ) := by
  funext x
  have hΩ : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hc := contDiffOn_curv hΩ (h.contDiffOn_atS hs) v w
  exact (iterD_ofReal hΩ hc ex K (show ((t, x) : HPlane) ∈ slab T from ⟨ht, mem_univ x⟩)).trans
    (congrArg _ (iterD_slice hc ht K x))

/-- A word of derivatives of `F₁₂`, on a time slice. -/
theorem iterD_mag_slice (h : IsSmoothDP lam T S A φ X) (hs : s ∈ Icc 0 S) {t : ℝ}
    (ht : t ∈ Ioo 0 T) (K : List (Fin 2)) :
    (fun x : Plane => iterD ex K (fun z => (curv (A.atS s) (ex 0) (ex 1) z : ℂ)) (t, x)) =
      fun x => ((iterD e K (A.mag t s) x : ℝ) : ℂ) := by
  rw [iterD_curv_slice h hs ht, magField_slice h hs ht]

/-- A word of derivatives of `F_{tj}`, on a time slice. -/
theorem iterD_elec_slice (h : IsSmoothDP lam T S A φ X) (hs : s ∈ Icc 0 S) {t : ℝ}
    (ht : t ∈ Ioo 0 T) (j : Fin 2) (K : List (Fin 2)) :
    (fun x : Plane => iterD ex K (fun z => (curv (A.atS s) es (ex j) z : ℂ)) (t, x)) =
      fun x => ((iterD e K (A.elec t s j) x : ℝ) : ℂ) :=
  iterD_curv_slice h hs ht es (ex j) K

private theorem eLpNorm_iterD_le_gradNorm (K : List (Fin 2)) (f : Plane → ℝ) :
    eLpNorm (iterD e K f) ⊤ volume ≤ gradNorm K.length ⊤ f := by
  have := Finset.single_le_sum (f := fun J : Fin K.length → Fin 2 =>
    eLpNorm (iterD e (List.ofFn J) f) ⊤ volume) (fun _ _ => zero_le) (Finset.mem_univ K.get)
  simpa [gradNorm, List.ofFn_get] using this

/-- `s^{|K|/2} ‖∂_K F₁₂(t, s)‖_∞ ≤ C 𝒞^♯(t, s)`. -/
theorem exists_mag_bound_cSharp (hlam : 0 < lam) (m : ℕ) : ∃ C : ℝ≥0, ∀ (T S : ℝ) (A : DConn)
    (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (t s : ℝ) (K : List (Fin 2)), K.length = m →
    0 < S → IsSmoothDP lam T S A φ X → t ∈ Ioo 0 T → s ∈ Ioc 0 S →
    ENNReal.ofReal (s ^ ((m : ℝ) / 2)) * eLpNorm (iterD e K (A.mag t s)) ⊤ volume ≤
      C * cSharp S X φ t s := by
  obtain ⟨C, hC⟩ := magField_uniform m
  refine ⟨C, fun T S A φ X t s K hK hS h ht hs => ?_⟩
  have h1 := hC lam T S A φ X t s hlam (ht.1.trans ht.2) hS h (Ioo_subset_Icc_self ht) hs
  subst hK
  refine (mul_le_mul_right (eLpNorm_iterD_le_gradNorm K _) _).trans (h1.trans ?_)
  refine mul_le_mul_right ?_ _
  unfold cSharp
  rw [add_comm (eLpNorm (X t 0).G ⊤ volume)]
  gcongr
  exact min_le_right _ _

/-- `s^{(|K|+1)/2} ‖∂_K F_{tj}(t, s)‖_∞ ≤ C 𝒞^♯(t, s)`. -/
theorem exists_elec_bound_cSharp (hlam : 0 < lam) (m : ℕ) : ∃ C : ℝ≥0, ∀ (T S : ℝ) (A : DConn)
    (φ : DSpace → ℂ) (X : ℝ → ℝ → FEConfig) (t s : ℝ) (j : Fin 2) (K : List (Fin 2)),
    K.length = m → 0 < S → IsSmoothDP lam T S A φ X → t ∈ Ioo 0 T → s ∈ Ioc 0 S →
    ENNReal.ofReal (s ^ (((m : ℝ) + 1) / 2)) * eLpNorm (iterD e K (A.elec t s j)) ⊤ volume ≤
      C * cSharp S X φ t s := by
  obtain ⟨C, hC⟩ := elec_Lp hlam m
  refine ⟨C * 2, fun T S A φ X t s j K hK hS h ht hs => ?_⟩
  rw [ENNReal.coe_mul, ENNReal.coe_ofNat, mul_assoc]
  have h1 := hC T S A φ X t s ⊤ hS h ht hs le_top
  have he : (1 : ℝ) / 2 - ((⊤ : ℝ≥0∞)⁻¹).toReal + m / 2 = ((m : ℝ) + 1) / 2 := by
    rw [ENNReal.inv_top, ENNReal.toReal_zero]
    ring
  rw [he] at h1
  subst hK
  have h2 : eLpNorm (iterD e K (A.elec t s j)) ⊤ volume ≤
      ∑ j, gradNorm K.length ⊤ (A.elec t s j) :=
    (eLpNorm_iterD_le_gradNorm K _).trans (Finset.single_le_sum
      (f := fun j => gradNorm K.length ⊤ (A.elec t s j)) (fun _ _ => zero_le) (Finset.mem_univ j))
  refine (mul_le_mul_right h2 _).trans (h1.trans (mul_le_mul_right ?_ _))
  obtain ⟨a, ha⟩ : ∃ a, a = eLpNorm (dslice φ t s) ⊤ volume := ⟨_, rfl⟩
  rw [← ha]
  obtain ⟨b, hb⟩ : ∃ b, b = ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) := ⟨_, rfl⟩
  have hD := (MemE.bounds (le_refl _) hlam hS (h.mem t (Ioo_subset_Icc_self ht))).2.2.1
  have hb2 : b ^ 2 = ENNReal.ofReal S⁻¹ := by
    rw [hb, ← ENNReal.ofReal_pow (Real.rpow_nonneg hS.le _), ← Real.rpow_natCast,
      ← Real.rpow_mul hS.le]
    norm_num [Real.rpow_neg_one]
  have h3 : a * ∑ j, eLpNorm ((X t 0).Dφ j) 2 volume ≤ a ^ 2 + ENNReal.ofReal S⁻¹ := by
    refine (mul_le_mul_right (Finset.sum_le_sum fun j _ => hD j) a).trans ?_
    rw [Fin.sum_univ_two, ← hb2, ← hb, ← two_mul]
    rcases eq_or_ne a ⊤ with htop | htop
    · simp [htop]
    have hbtop : b ≠ ⊤ := hb ▸ ENNReal.ofReal_ne_top
    lift a to ℝ≥0 using htop
    lift b to ℝ≥0 using hbtop
    have := two_mul_le_add_sq (a : ℝ) (b : ℝ)
    have h4 : 2 * a * b ≤ a ^ 2 + b ^ 2 := by exact_mod_cast this
    exact_mod_cast (show a * (2 * b) ≤ a ^ 2 + b ^ 2 by rw [← mul_assoc, mul_comm a 2]; exact h4)
  calc _ ≤ (a ^ 2 + ENNReal.ofReal S⁻¹) + ENNReal.ofReal S⁻¹ := add_le_add h3 le_rfl
    _ ≤ 2 * cSharp S X φ t s := by
      unfold cSharp
      rw [← ha, two_mul]
      exact add_le_add (add_le_add le_add_self le_rfl) le_add_self

end Magnetic
