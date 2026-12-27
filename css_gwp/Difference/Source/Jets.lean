module

public import css_gwp.Difference.Source.Algebra
public import css_gwp.Paradifferential.Defs
public import css_gwp.Tension.Defs
import css_gwp.Energy.Nonlinear.Terms
import css_gwp.Strichartz.LowHigh.Fields
import css_gwp.Tension.Main.Slices
import css_gwp.Tension.Schrodinger.Leibniz
import css_gwp.Magnetic.Covariant.Iterated

/-!
# Section 10: the weighted jets of a smooth solution

The factors of the source on one time and heat-time slice, and the expansion of
`s^{(n+1)/2} wordSource` in them.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

/-- `(s^{1/2}𝐃)_w φ(t, s)`. -/
@[expose] noncomputable def uJet (A : DConn) (φ : DSpace → ℂ) (t s : ℝ) (w : List (Fin 2))
    (x : Plane) : ℂ :=
  ((s ^ ((w.length : ℝ) / 2) : ℝ) : ℂ) * iterCovD (A.slice t s) e w (dslice φ t s) x

/-- `s^{1/2} (s^{1/2}∇)_K F_{tj}(t, s)`. -/
@[expose] noncomputable def eJet (A : DConn) (t s : ℝ) (j : Fin 2) (K : List (Fin 2))
    (x : Plane) : ℂ :=
  ((s ^ (((K.length : ℝ) + 1) / 2) : ℝ) : ℂ) * ((iterD e K (A.elec t s j) x : ℝ) : ℂ)

/-- `(s^{1/2}∇)_K F₁₂(t, s)`. -/
@[expose] noncomputable def mJet (A : DConn) (t s : ℝ) (K : List (Fin 2)) (x : Plane) : ℂ :=
  ((s ^ ((K.length : ℝ) / 2) : ℝ) : ℂ) * ((iterD e K (A.mag t s) x : ℝ) : ℂ)

/-- `(s^{1/2}𝐃)_J CSS(t, s)`. -/
@[expose] noncomputable def cJet (lam : ℝ) (A : DConn) (φ : DSpace → ℂ) (t s : ℝ)
    (J : List (Fin 2)) (x : Plane) : ℂ :=
  ((s ^ ((J.length : ℝ) / 2) : ℝ) : ℂ) *
    iterCovD (A.slice t s) e J (schrSlice lam A φ t s) x

variable {lam T S t s : ℝ} {A : DConn} {φ : DSpace → ℂ} {X : ℝ → ℝ → FEConfig}

/-- The jets of `φ` are continuous. -/
theorem IsSmoothDP.continuous_uJet (h : IsSmoothDP lam T S A φ X) (ht : t ∈ Icc 0 T)
    (hs : s ∈ Icc 0 S) (w : List (Fin 2)) : Continuous (uJet A φ t s w) :=
  continuous_const.mul (contDiff_iterCovD_plane (h.contDiff_connSlice hs ht)
    (h.contDiff_dslice hs ht) w).continuous

private theorem continuous_iterD_plane {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (K : List (Fin 2)) :
    Continuous (iterD e K f) :=
  (contDiffOn_univ.1 (contDiffOn_iterD isOpen_univ hf.contDiffOn e K)).continuous

/-- The electric field on a slice is smooth. -/
theorem IsSmoothDP.contDiff_elec_slice (h : IsSmoothDP lam T S A φ X) (ht : t ∈ Ioo 0 T)
    (hs : s ∈ Icc 0 S) (j : Fin 2) : ContDiff ℝ ∞ (A.elec t s j) :=
  contDiff_slice (contDiffOn_curv (isOpen_Ioo.prod isOpen_univ) (h.contDiffOn_atS hs) es (ex j))
    ht

/-- The magnetic field on a slice is smooth. -/
theorem IsSmoothDP.contDiff_mag_slice (h : IsSmoothDP lam T S A φ X) (ht : t ∈ Icc 0 T)
    (hs : s ∈ Icc 0 S) : ContDiff ℝ ∞ (A.mag t s) :=
  contDiffOn_univ.1
    (contDiffOn_curv isOpen_univ (h.contDiff_connSlice hs ht).contDiffOn (e 0) (e 1))

/-- The jets of the electric field are continuous. -/
theorem IsSmoothDP.continuous_eJet (h : IsSmoothDP lam T S A φ X) (ht : t ∈ Ioo 0 T)
    (hs : s ∈ Icc 0 S) (j : Fin 2) (K : List (Fin 2)) : Continuous (eJet A t s j K) :=
  continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_iterD_plane (h.contDiff_elec_slice ht hs j) K))

/-- The jets of the magnetic field are continuous. -/
theorem IsSmoothDP.continuous_mJet (h : IsSmoothDP lam T S A φ X) (ht : t ∈ Icc 0 T)
    (hs : s ∈ Icc 0 S) (K : List (Fin 2)) : Continuous (mJet A t s K) :=
  continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_iterD_plane (h.contDiff_mag_slice ht hs) K))

private theorem contDiffOn_schr {T : ℝ} {Af : HConn} {Φ : HPlane → ℂ}
    (hAf : ContDiffOn ℝ ∞ Af (slab T)) (hΦ : ContDiffOn ℝ ∞ Φ (slab T)) :
    ContDiffOn ℝ ∞ (schrTension lam Af es ex Φ) (slab T) := by
  have hΩ : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have h1 : ContDiffOn ℝ ∞ (fun w => ((lam / 2 * (1 - ‖Φ w‖ ^ 2) : ℝ) : ℂ)) (slab T) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (contDiffOn_const.mul (contDiffOn_const.sub (hΦ.norm_sq ℝ)))
  exact ((contDiffOn_const.mul (contDiffOn_covD hΩ hAf hΦ es)).add
    (contDiffOn_covLap hΩ hAf hΦ ex)).add (h1.mul hΦ)

/-- `𝐃_J ((1 - |Φ|²) Φ) = 𝐃_J Φ - ∑ conj(𝐃Φ) 𝐃Φ 𝐃Φ`. -/
private theorem iterCovD_potential {T : ℝ} {Af : HConn} {Φ : HPlane → ℂ}
    (hAf : ContDiffOn ℝ ∞ Af (slab T)) (hΦ : ContDiffOn ℝ ∞ Φ (slab T)) (J : List (Fin 2))
    {z : HPlane} (hz : z ∈ slab T) :
    iterCovD Af ex J (fun w => ((1 - ‖Φ w‖ ^ 2 : ℝ) : ℂ) * Φ w) z =
      iterCovD Af ex J Φ z - ((tripleSplits J).map fun q =>
        conj (iterCovD Af ex q.1 Φ z) * iterCovD Af ex q.2.1 Φ z *
          iterCovD Af ex q.2.2 Φ z).sum := by
  have hΩ : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  set F : HPlane → ℂ := fun w => ((1 - ‖Φ w‖ ^ 2 : ℝ) : ℂ) * Φ w with hF
  set W : HPlane → ℂ := fun w => conj (Φ w) * Φ w * Φ w with hW
  have hWs : ContDiffOn ℝ ∞ W (slab T) :=
    ((Complex.conjCLE.contDiff.comp_contDiffOn hΦ).mul hΦ).mul hΦ
  have hFs : ContDiffOn ℝ ∞ F (slab T) := by
    have h1 : ContDiffOn ℝ ∞ (fun w => ((1 - ‖Φ w‖ ^ 2 : ℝ) : ℂ)) (slab T) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.sub (hΦ.norm_sq ℝ))
    exact h1.mul hΦ
  have e1 : Φ = fun w => F w + W w := by
    funext w
    have h2 : conj (Φ w) * Φ w = ((‖Φ w‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; push_cast; ring
    simp only [hF, hW, h2]
    push_cast
    ring
  have h3 := iterCovD_add_of_contDiffOn (d := ex) hΩ hAf hFs hWs J hz
  rw [← e1] at h3
  have h4 := iterCovD_conj_mul_mul hAf hΦ hΦ hΦ J hz
  rw [eq_sub_iff_add_eq, h3]
  exact congrArg _ h4.symm

private theorem rpow_cast_add {s : ℝ} (hs : 0 < s) {m p q : ℝ} (h : m = p + q) :
    ((s ^ m : ℝ) : ℂ) = ((s ^ p : ℝ) : ℂ) * ((s ^ q : ℝ) : ℂ) := by
  rw [h, Real.rpow_add hs, Complex.ofReal_mul]

/-- **The expansion of `s^{(n+1)/2} wordSource` in weighted jets.** -/
theorem IsSmoothDP.rpow_mul_wordSource (h : IsSmoothDP lam T S A φ X) (ht : t ∈ Ioo 0 T)
    (hs : s ∈ Ioc 0 S) (n : ℕ) (c : List (Fin 2) → List (Fin 2) → Fin 2 → ℂ)
    (d : List (Fin 2) → List (Fin 2) → ℂ) {J : List (Fin 2)} (hJ : J.length = n + 1)
    (x : Plane) :
    ((s ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ) * wordSource lam n c d J A φ s (t, x) =
      srcSum lam n c d J (eJet A t s) (mJet A t s) (uJet A φ t s) x + cJet lam A φ t s J x := by
  have hs0 : 0 < s := hs.1
  have hsI : s ∈ Icc 0 S := Ioc_subset_Icc_self hs
  have hΩ : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  have hAf : ContDiffOn ℝ ∞ (A.atS s) (slab T) := h.contDiffOn_atS hsI
  have hΦ : ContDiffOn ℝ ∞ (fun w : HPlane => φ (s, w)) (slab T) :=
    h.smooth_φ.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun y hy => ⟨hsI, Ioo_subset_Icc_self hy.1, mem_univ _⟩
  have hz : ((t, x) : HPlane) ∈ slab T := ⟨ht, mem_univ x⟩
  have eΦ : ∀ L : List (Fin 2), iterCovD (A.atS s) ex L (fun w => φ (s, w)) (t, x) =
      iterCovD (A.slice t s) e L (dslice φ t s) x := fun L => iterCovD_slice hAf hΦ ht L x
  have ecov : ∀ L : List (Fin 2), covPath A φ s L (t, x) =
      iterCovD (A.slice t s) e L (dslice φ t s) x := fun _ => rfl
  have eE : ∀ (j : Fin 2) (K : List (Fin 2)),
      iterD ex K (fun w => (curv (A.atS s) es (ex j) w : ℂ)) (t, x) =
        ((iterD e K (A.elec t s j) x : ℝ) : ℂ) := fun j K =>
    congrFun (iterD_elec_slice h hsI ht j K) x
  have eF : ∀ K : List (Fin 2),
      iterD ex K (fun w => (curv (A.atS s) (ex 0) (ex 1) w : ℂ)) (t, x) =
        ((iterD e K (A.mag t s) x : ℝ) : ℂ) := fun K =>
    congrFun (iterD_mag_slice h hsI ht K) x
  have eS : iterCovD (A.atS s) ex J (schrTension lam (A.atS s) es ex fun w => φ (s, w)) (t, x) =
      iterCovD (A.slice t s) e J (schrSlice lam A φ t s) x :=
    iterCovD_slice hAf (contDiffOn_schr (lam := lam) hAf hΦ) ht J x
  have eP := iterCovD_potential hAf hΦ J hz
  simp only [eΦ] at eP
  unfold wordSource
  simp only [ecov, eE, eF, eS, eP]
  unfold srcSum cJet
  set w : ℂ := ((s ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ) with hw
  have eJ : ((s ^ ((J.length : ℝ) / 2) : ℝ) : ℂ) = w := by
    rw [hw, hJ]
    push_cast
    rfl
  have t1 : w * (∑ m ∈ Finset.antidiagonal n, ∑ K : Fin m.1 → Fin 2, ∑ L : Fin m.2 → Fin 2, ∑ j,
        c (List.ofFn K) (List.ofFn L) j * ((iterD e (List.ofFn K) (A.elec t s j) x : ℝ) : ℂ) *
          iterCovD (A.slice t s) e (List.ofFn L) (dslice φ t s) x) =
      ∑ m ∈ Finset.antidiagonal n, ∑ K : Fin m.1 → Fin 2, ∑ L : Fin m.2 → Fin 2, ∑ j,
        c (List.ofFn K) (List.ofFn L) j * eJet A t s j (List.ofFn K) x *
          uJet A φ t s (List.ofFn L) x := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun K _ =>
      Finset.sum_congr rfl fun L _ => Finset.sum_congr rfl fun j _ => ?_
    have hm' := Finset.mem_antidiagonal.1 hm
    have e1 : w = ((s ^ ((((List.ofFn K).length : ℝ) + 1) / 2) : ℝ) : ℂ) *
        ((s ^ (((List.ofFn L).length : ℝ) / 2) : ℝ) : ℂ) := by
      refine rpow_cast_add hs0 ?_
      rw [List.length_ofFn, List.length_ofFn, ← hm']
      push_cast
      ring
    rw [e1]
    unfold eJet uJet
    ring
  have t2 : w * (∑ m ∈ Finset.antidiagonal (n + 1), ∑ K : Fin m.1 → Fin 2,
        ∑ L : Fin m.2 → Fin 2, d (List.ofFn K) (List.ofFn L) *
          ((iterD e (List.ofFn K) (A.mag t s) x : ℝ) : ℂ) *
            iterCovD (A.slice t s) e (List.ofFn L) (dslice φ t s) x) =
      ∑ m ∈ Finset.antidiagonal (n + 1), ∑ K : Fin m.1 → Fin 2, ∑ L : Fin m.2 → Fin 2,
        d (List.ofFn K) (List.ofFn L) * mJet A t s (List.ofFn K) x *
          uJet A φ t s (List.ofFn L) x := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun K _ =>
      Finset.sum_congr rfl fun L _ => ?_
    have hm' := Finset.mem_antidiagonal.1 hm
    have e1 : w = ((s ^ (((List.ofFn K).length : ℝ) / 2) : ℝ) : ℂ) *
        ((s ^ (((List.ofFn L).length : ℝ) / 2) : ℝ) : ℂ) := by
      refine rpow_cast_add hs0 ?_
      have : (m.1 : ℝ) + m.2 = n + 1 := by exact_mod_cast hm'
      rw [List.length_ofFn, List.length_ofFn]
      linarith
    rw [e1]
    unfold mJet uJet
    ring
  have t3 : w * ((tripleSplits J).map fun q =>
        conj (iterCovD (A.slice t s) e q.1 (dslice φ t s) x) *
          iterCovD (A.slice t s) e q.2.1 (dslice φ t s) x *
            iterCovD (A.slice t s) e q.2.2 (dslice φ t s) x).sum =
      ((tripleSplits J).map fun q => conj (uJet A φ t s q.1 x) * uJet A φ t s q.2.1 x *
        uJet A φ t s q.2.2 x).sum := by
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
    have hl := length_of_mem_tripleSplits J q hq
    have e1 : w = ((s ^ ((q.1.length : ℝ) / 2) : ℝ) : ℂ) *
        ((s ^ ((q.2.1.length : ℝ) / 2) : ℝ) : ℂ) *
          ((s ^ ((q.2.2.length : ℝ) / 2) : ℝ) : ℂ) := by
      have : (q.1.length : ℝ) + q.2.1.length + q.2.2.length = n + 1 := by
        rw [hJ] at hl
        exact_mod_cast hl
      rw [hw, ← this]
      simp only [add_div, Real.rpow_add hs0, Complex.ofReal_mul]
    rw [e1]
    unfold uJet
    rw [map_mul, Complex.conj_ofReal]
    ring
  have eu : uJet A φ t s J x = w * iterCovD (A.slice t s) e J (dslice φ t s) x := by
    unfold uJet
    rw [eJ]
  rw [eu, eJ, ← t1, ← t2, ← t3]
  ring

end Magnetic
