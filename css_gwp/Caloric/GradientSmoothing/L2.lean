module

public import css_gwp.Caloric.Defs
public import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Caloric.GradientSmoothing.Tools
import css_gwp.Caloric.Gronwall
import css_gwp.Caloric.Equations
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Magnetic.Parabolic.Words
import css_gwp.Magnetic.ParabolicEnergy
import css_gwp.Magnetic.ParabolicSmoothing
import css_gwp.Magnetic.MagneticFieldSmoothing
import css_gwp.Magnetic.Covariant.IterD

/-!
# Smoothing estimates for `𝐃φ` in `L²`

For a solution of the covariant heat equation in caloric gauge with `‖F₀‖₂ ≤ S^{-1/2}`, all
covariant derivatives of `U_j = 𝐃_j φ` are controlled in `L^∞_s L²_x` and `L²_{ds/s} L²_x` by the
`L²` norm of the data of `𝐃φ`. The source `N_j = -2i F_{jl} U_l` is treated by Grönwall's
inequality at order zero, and by induction on the order afterwards.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

variable {S : ℝ} {X : FEConfig} {A : HPlane → HPlane →L[ℝ] ℝ} {φ : HPlane → ℂ}

private theorem contDiffOn_U (h : IsCaloricFlow S X A φ) (j : Fin 2) :
    ContDiffOn ℝ ∞ (covD A (ex j) φ) (slab S) :=
  contDiffOn_covD (isOpen_slab S) h.ym.smooth h.smooth (ex j)

private theorem contDiffOn_N (h : IsCaloricFlow S X A φ) (j : Fin 2) :
    ContDiffOn ℝ ∞ (parOp A (covD A (ex j) φ)) (slab S) :=
  contDiffOn_parOp (isOpen_slab S) h.ym.smooth (contDiffOn_U h j)

private theorem slab_mono {T S : ℝ} (hT : T ≤ S) : slab T ⊆ slab S :=
  prod_mono (Ioo_subset_Ioo_right hT) Subset.rfl

/-- `𝐃_j φ` is square integrable on the slab. -/
private theorem memLp_U (h : IsCaloricFlow S X A φ) (j : Fin 2) :
    MemLp (covD A (ex j) φ) 2 (volume.restrict (slab S)) := by
  have hm : AEStronglyMeasurable (covD A (ex j) φ) (volume.restrict (slab S)) :=
    aestronglyMeasurable_of_continuousOn_slab (contDiffOn_U h j).continuousOn
  obtain ⟨M, hM, hb⟩ := h.bound_Dφ
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  have key : ∫⁻ z in slab S, ‖covD A (ex j) φ z‖ₑ ^ 2 ≤ M ^ 2 * ENNReal.ofReal S := by
    rw [volume_restrict_slab, lintegral_prod _ (by
      rw [← volume_restrict_slab]
      exact hm.eNorm.pow_const _)]
    calc ∫⁻ s in Ioo 0 S, ∫⁻ x, ‖covD A (ex j) φ (s, x)‖ₑ ^ 2
        ≤ ∫⁻ _ in Ioo 0 S, M ^ 2 := by
          refine setLIntegral_mono measurable_const fun s hs => ?_
          rw [← eLpNorm_two_sq (continuous_slice_of_continuousOn_slab
            (contDiffOn_U h j).continuousOn hs).aestronglyMeasurable]
          exact pow_le_pow_left' (hb s hs j) 2
      _ = M ^ 2 * ENNReal.ofReal S := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
  have h2 : eLpNorm (covD A (ex j) φ) 2 (volume.restrict (slab S)) ^ 2 < ⊤ := by
    rw [eLpNorm_two_sq hm]
    exact key.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top hM.lt_top) ENNReal.ofReal_lt_top)
  exact lt_top_iff_ne_top.2 fun htop => by
    rw [htop, ENNReal.top_pow two_ne_zero] at h2
    exact lt_irrefl _ h2

/-! ### Bounds for the curvature -/

private theorem magField_bound (n : ℕ) : ∃ C : ℝ≥0, ∀ (S : ℝ) (X : FEConfig)
    (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ), IsCaloricFlow S X A φ →
    ∀ s ∈ Ioo 0 S, ∀ a : List (Fin 2), a.length = n → ∀ x : Plane,
      ‖iterD ex a (magField A) (s, x)‖ₑ ≤
        C * eLpNorm X.F 2 volume * ENNReal.ofReal (s ^ (-((1 + n) / 2) : ℝ)) := by
  obtain ⟨C, hC⟩ := magField_smoothing n
  refine ⟨C, fun S X A φ h s hs a ha x => ?_⟩
  have h1 := hC ⊤ S A X.F le_top h.ym h.mag
  rw [show (1 : ℝ) / 2 - ((⊤ : ℝ≥0∞)⁻¹).toReal = 1 / 2 by simp] at h1
  have hsm : ContDiffOn ℝ ∞ (magField A) (slab S) := contDiffOn_magField (isOpen_slab S) h.ym.smooth
  have hsmC : ContDiffOn ℝ ∞ (fun z => (magField A z : ℂ)) (slab S) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hsm
  subst ha
  have h2 := (eLpNorm_iterCovD_le_parNorm 0 (1 / 2) ⊤ (fun z => (magField A z : ℂ)) s a).trans
    ((le_supNorm hs).trans h1)
  have heq : (fun y : Plane => iterCovD 0 ex a (fun z => (magField A z : ℂ)) (s, y)) =
      fun y => ((iterD ex a (magField A) (s, y) : ℝ) : ℂ) := by
    funext y
    rw [iterCovD_zero]
    exact iterD_ofReal (isOpen_slab S) hsm ex a (mem_slab.2 hs)
  have hcont : Continuous fun y : Plane => iterD ex a (magField A) (s, y) :=
    continuous_slice_of_continuousOn_slab
      (contDiffOn_iterD (isOpen_slab S) hsm ex a).continuousOn hs
  have h3 := eNorm_le_eLpNorm_top_of_continuous (Complex.continuous_ofReal.comp hcont) x
  rw [heq] at h2
  have h4 : ‖((iterD ex a (magField A) (s, x) : ℝ) : ℂ)‖ₑ = ‖iterD ex a (magField A) (s, x)‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
  rw [Function.comp_apply, h4] at h3
  set b : ℝ := 1 / 2 + (a.length : ℝ) / 2 with hb
  rw [show (-((1 + a.length) / 2) : ℝ) = -b by rw [hb]; ring]
  have h5 : ENNReal.ofReal (s ^ (-b)) * ENNReal.ofReal (s ^ b) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _), ← Real.rpow_add hs.1, neg_add_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  calc ‖iterD ex a (magField A) (s, x)‖ₑ
      = ENNReal.ofReal (s ^ (-b)) * (ENNReal.ofReal (s ^ b) * ‖iterD ex a (magField A) (s, x)‖ₑ) := by
        rw [← mul_assoc, h5, one_mul]
    _ ≤ ENNReal.ofReal (s ^ (-b)) * (C * eLpNorm X.F 2 volume) :=
        mul_le_mul_right ((mul_le_mul_right h3 _).trans h2) _
    _ = _ := by rw [mul_comm]

private theorem curv_bound (n : ℕ) : ∃ C : ℝ≥0, ∀ (S : ℝ) (X : FEConfig)
    (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ), IsCaloricFlow S X A φ →
    ∀ s ∈ Ioo 0 S, ∀ a : List (Fin 2), a.length = n → ∀ (j l : Fin 2) (x : Plane),
      ‖iterD ex a (curv A (ex j) (ex l)) (s, x)‖ₑ ≤
        C * eLpNorm X.F 2 volume * ENNReal.ofReal (s ^ (-((1 + n) / 2) : ℝ)) := by
  obtain ⟨C, hC⟩ := magField_bound n
  refine ⟨C, fun S X A φ h s hs a ha j l x => ?_⟩
  have h01 : curv A (ex 0) (ex 1) = magField A := rfl
  have h10 : curv A (ex 1) (ex 0) = fun z => -magField A z := curv_antisymm A (ex 1) (ex 0)
  have hd : ∀ i : Fin 2, curv A (ex i) (ex i) = fun _ => 0 := fun i => by
    funext z
    simp [curv_apply]
  have hm := hC S X A φ h s hs a ha x
  fin_cases j <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [hd, iterD_fun_zero]; simp
  · rwa [h01]
  · rw [h10, iterD_fun_neg]; simpa using hm
  · rw [hd, iterD_fun_zero]; simp

/-! ### The source term -/

/-- `Σ_l ‖(s^{1/2}𝐃)^{(b)} 𝐃_l φ(s)‖₂`. -/
private noncomputable def gU (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ) (b : ℕ) (s : ℝ) :
    ℝ≥0∞ :=
  ∑ l, parNorm A 0 b 2 (covD A (ex l) φ) s

private theorem eLpNorm_list_sum_le {β : Type*} (g : β → Plane → ℂ) (B : ℝ≥0∞) :
    ∀ L : List β, (∀ b ∈ L, Continuous (g b)) → (∀ b ∈ L, eLpNorm (g b) 2 volume ≤ B) →
      Continuous (fun x => (L.map fun b => g b x).sum) ∧
      eLpNorm (fun x => (L.map fun b => g b x).sum) 2 volume ≤ L.length * B
  | [], _, _ => by
      simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, zero_mul]
      exact ⟨continuous_const, by simp⟩
  | b :: L, hc, hb => by
      have ih := eLpNorm_list_sum_le g B L (fun c hc' => hc c (List.mem_cons_of_mem _ hc'))
        (fun c hc' => hb c (List.mem_cons_of_mem _ hc'))
      have hcb := hc b (List.mem_cons_self ..)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      refine ⟨hcb.add ih.1, (eLpNorm_add_le one_le_two).trans ?_⟩
      rw [add_mul, one_mul, add_comm ((L.length : ℝ≥0∞) * B)]
      exact add_le_add (hb b (List.mem_cons_self ..)) ih.2

private theorem source_bound (m : ℕ) : ∃ C : ℝ≥0, ∀ (S : ℝ) (X : FEConfig)
    (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ), IsCaloricFlow S X A φ →
    ∀ s ∈ Ioo 0 S, ∀ j : Fin 2, parNorm A 1 m 2 (parOp A (covD A (ex j) φ)) s ≤
      C * eLpNorm X.F 2 volume *
        (ENNReal.ofReal (√s) * ∑ b ∈ Finset.range (m + 1), gU A φ b s) := by
  choose Ca hCa using curv_bound
  set Cm : ℝ≥0 := ∑ a ∈ Finset.range (m + 1), Ca a with hCm
  set Λ : ℕ := ∑ J : Fin m → Fin 2, (wordSplits (List.ofFn J)).length with hΛ
  refine ⟨4 * Cm * Λ, fun S X A φ h s hs j => ?_⟩
  set M := eLpNorm X.F 2 volume with hM
  set G := ∑ b ∈ Finset.range (m + 1), gU A φ b s with hG
  have hs0 : 0 < s := hs.1
  have hslab := isOpen_slab S
  have hA := h.ym.smooth
  set Q : ℝ≥0∞ := Cm * M * (ENNReal.ofReal (√s) * G) with hQ
  have key : ∀ J : Fin m → Fin 2, ENNReal.ofReal (s ^ (1 + (m : ℝ) / 2)) *
      eLpNorm (fun x => iterCovD A ex (List.ofFn J) (parOp A (covD A (ex j) φ)) (s, x)) 2 volume ≤
        4 * ((wordSplits (List.ofFn J)).length * Q) := by
    intro J
    set W := List.ofFn J with hW
    set c : ℝ≥0∞ := ENNReal.ofReal (s ^ (1 + (m : ℝ) / 2)) with hc
    have hcurv : ∀ l : Fin 2, ContDiffOn ℝ ∞ (curv A (ex j) (ex l)) (slab S) := fun l =>
      contDiffOn_curv hslab hA _ _
    set T : Fin 2 → List (Fin 2) × List (Fin 2) → Plane → ℂ := fun l ab x =>
      ((iterD ex ab.1 (curv A (ex j) (ex l)) (s, x) : ℝ) : ℂ) *
        iterCovD A ex ab.2 (covD A (ex l) φ) (s, x) with hT
    have hTc : ∀ l ab, Continuous (T l ab) := fun l ab =>
      (Complex.continuous_ofReal.comp (continuous_slice_of_continuousOn_slab
        (contDiffOn_iterD hslab (hcurv l) ex ab.1).continuousOn hs)).mul
      (continuous_slice_of_continuousOn_slab
        (contDiffOn_iterCovD hslab hA (contDiffOn_U h l) ex ab.2).continuousOn hs)
    have heq : (fun x => iterCovD A ex W (parOp A (covD A (ex j) φ)) (s, x)) =
        (-2 * Complex.I) • ∑ l, fun x => ((wordSplits W).map fun ab => T l ab x).sum := by
      funext x
      have hz : ((s, x) : HPlane) ∈ slab S := mem_slab.2 hs
      have h1 : EqOn (parOp A (covD A (ex j) φ)) (fun z => -2 * Complex.I *
          ∑ l, (curv A (ex j) (ex l) z : ℂ) * covD A (ex l) φ z) (slab S) := fun z hz =>
        parOp_covD h.ym h.smooth h.eq hz j
      have hg : ∀ l : Fin 2, ContDiffOn ℝ ∞
          (fun z => (curv A (ex j) (ex l) z : ℂ) * covD A (ex l) φ z) (slab S) := fun l =>
        (Complex.ofRealCLM.contDiff.comp_contDiffOn (hcurv l)).mul (contDiffOn_U h l)
      rw [iterCovD_congr hslab h1 W hz, iterCovD_const_mul_sum hslab hA _ hg W hz]
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl fun l _ =>
        iterCovD_ofReal_mul hslab hA (hcurv l) (contDiffOn_U h l) W hz
    have hterm : ∀ l, ∀ ab ∈ wordSplits W, c * eLpNorm (T l ab) 2 volume ≤ Q := by
      intro l ab hab
      have hlen : ab.1.length + ab.2.length = m := by
        rw [length_of_mem_wordSplits W ab hab, hW, List.length_ofFn]
      set a := ab.1.length with ha
      set b := ab.2.length with hb
      set V := iterCovD A ex ab.2 (covD A (ex l) φ) with hV
      set d : ℝ≥0∞ := Ca a * M * ENNReal.ofReal (s ^ (-((1 + a) / 2) : ℝ)) with hd
      have h1 : eLpNorm (T l ab) 2 volume ≤ d * eLpNorm (fun x => V (s, x)) 2 volume := by
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2
          (hTc l ab).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
        rw [hT]
        dsimp only
        rw [eNorm_mul]
        refine mul_le_mul_left ?_ _
        have h2 := hCa a S X A φ h s hs ab.1 ha.symm j l x
        have h3 : ‖((iterD ex ab.1 (curv A (ex j) (ex l)) (s, x) : ℝ) : ℂ)‖ₑ =
            ‖iterD ex ab.1 (curv A (ex j) (ex l)) (s, x)‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
        rw [h3]
        exact h2
      have h4 : c * ENNReal.ofReal (s ^ (-((1 + a) / 2) : ℝ)) =
          ENNReal.ofReal (√s) * ENNReal.ofReal (s ^ (0 + (b : ℝ) / 2)) := by
        rw [hc, Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _), ← Real.rpow_add hs0,
          ← Real.rpow_add hs0]
        congr 2
        rw [← hlen]; push_cast; ring
      have h5 : ENNReal.ofReal (s ^ (0 + (b : ℝ) / 2)) * eLpNorm (fun x => V (s, x)) 2 volume ≤
          G := by
        refine (eLpNorm_iterCovD_le_parNorm A 0 2 (covD A (ex l) φ) s ab.2).trans ?_
        have h6 : parNorm A 0 b 2 (covD A (ex l) φ) s ≤ gU A φ b s :=
          Finset.single_le_sum (f := fun l => parNorm A 0 b 2 (covD A (ex l) φ) s)
            (fun _ _ => zero_le) (Finset.mem_univ l)
        exact h6.trans (Finset.single_le_sum (f := fun b => gU A φ b s) (fun _ _ => zero_le)
          (Finset.mem_range.2 (by omega)))
      have h7 : (Ca a : ℝ≥0∞) ≤ Cm := by
        exact_mod_cast Finset.single_le_sum (f := Ca) (fun _ _ => zero_le)
          (Finset.mem_range.2 (by omega : a < m + 1))
      calc c * eLpNorm (T l ab) 2 volume
          ≤ c * (d * eLpNorm (fun x => V (s, x)) 2 volume) := mul_le_mul_right h1 _
        _ = Ca a * M * ((c * ENNReal.ofReal (s ^ (-((1 + a) / 2) : ℝ))) *
              eLpNorm (fun x => V (s, x)) 2 volume) := by rw [hd]; ring
        _ = Ca a * M * (ENNReal.ofReal (√s) *
              (ENNReal.ofReal (s ^ (0 + (b : ℝ) / 2)) * eLpNorm (fun x => V (s, x)) 2 volume)) := by
            rw [h4, mul_assoc (ENNReal.ofReal (√s))]
        _ ≤ Q := by
            rw [hQ]
            exact mul_le_mul' (mul_le_mul_left h7 _) (mul_le_mul_right h5 _)
    have hcne : c ≠ 0 := by
      rw [hc]
      exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hs0 _)).ne'
    have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
    have hl : ∀ l, Continuous (fun x => ((wordSplits W).map fun ab => T l ab x).sum) ∧
        eLpNorm (fun x => ((wordSplits W).map fun ab => T l ab x).sum) 2 volume ≤
          (wordSplits W).length * (Q / c) := fun l =>
      eLpNorm_list_sum_le (T l) (Q / c) (wordSplits W) (fun ab _ => hTc l ab) fun ab hab => by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hcne) (Or.inl hct), mul_comm]
        exact hterm l ab hab
    have h2I : ‖(-2 * Complex.I : ℂ)‖ₑ = 2 := by
      rw [← ofReal_norm]
      simp
    have hsum : eLpNorm (∑ l, fun x => ((wordSplits W).map fun ab => T l ab x).sum) 2 volume ≤
        2 * ((wordSplits W).length * (Q / c)) := by
      refine (eLpNorm_sum_le one_le_two).trans ?_
      refine (Finset.sum_le_sum fun l _ => (hl l).2).trans_eq ?_
      rw [Fin.sum_univ_two, two_mul]
    rw [heq, eLpNorm_const_smul, h2I]
    calc c * (2 * eLpNorm (∑ l, fun x => ((wordSplits W).map fun ab => T l ab x).sum) 2 volume)
        ≤ c * (2 * (2 * ((wordSplits W).length * (Q / c)))) :=
          mul_le_mul_right (mul_le_mul_right hsum _) _
      _ = 4 * ((wordSplits W).length * (c * (Q / c))) := by ring
      _ = 4 * ((wordSplits W).length * Q) := by rw [ENNReal.mul_div_cancel hcne hct]
  unfold parNorm
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun J _ => key J).trans_eq ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← Nat.cast_sum, ← hΛ, hQ]
  push_cast
  ring

/-! ### Order zero: Grönwall -/

private theorem gU_zero (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ) (s : ℝ) :
    gU A φ 0 s = ∑ l : Fin 2, eLpNorm (fun x => covD A (ex l) φ (s, x)) 2 volume := by
  simp [gU, parNorm]

private theorem aemeasurable_gU (h : IsCaloricFlow S X A φ) (b : ℕ) :
    AEMeasurable (gU A φ b) (volume.restrict (Ioo 0 S)) :=
  Finset.aemeasurable_fun_sum _ fun l _ =>
    aemeasurable_parNorm h.ym.smooth (contDiffOn_U h l) 0 b 2

private theorem order_zero : ∃ C : ℝ≥0, ∀ (S : ℝ) (X : FEConfig)
    (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ), 0 < S → IsCaloricFlow S X A φ →
    eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) →
    ∀ s ∈ Ioo 0 S, gU A φ 0 s ≤ C * ∑ j, eLpNorm (X.Dφ j) 2 volume := by
  obtain ⟨Ce, hCe⟩ := parabolic_energy
  obtain ⟨CN, hCN⟩ := source_bound 0
  refine ⟨(2 * Real.exp (8 * Ce * CN)).toNNReal * Ce, fun S X A φ hS h hF s hs => ?_⟩
  set D := ∑ j, eLpNorm (X.Dφ j) 2 volume with hD
  set M := eLpNorm X.F 2 volume with hMdef
  have hMt : M ≠ ⊤ := (hF.trans_lt ENNReal.ofReal_lt_top).ne
  set m := M.toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hmS : m ≤ S ^ (-(1 / 2) : ℝ) := ENNReal.toReal_le_of_le_ofReal (by positivity) hF
  set k : ℝ := 2 * Ce * CN * m with hk
  have hk0 : 0 ≤ k := by positivity
  obtain ⟨Mb, hMb, hb⟩ := h.bound_Dφ
  have hbound : ∀ r ∈ Ioo 0 S, gU A φ 0 r ≤ Mb + Mb := fun r hr => by
    rw [gU_zero, Fin.sum_univ_two]
    exact add_le_add (hb r hr 0) (hb r hr 1)
  refine (gronwall_sqrt (S := S) (k := k) hk0 (a := Ce * D) (M := Mb + Mb)
    (ENNReal.add_ne_top.2 ⟨hMb, hMb⟩) hbound (fun s hs => ?_) s hs).trans ?_
  swap
  · have h1 : k * S ^ (1 / 2 : ℝ) ≤ 2 * Ce * CN := by
      have h2 : m * S ^ (1 / 2 : ℝ) ≤ 1 := by
        refine (mul_le_mul_of_nonneg_right hmS (by positivity)).trans_eq ?_
        rw [← Real.rpow_add hS, neg_add_cancel, Real.rpow_zero]
      calc k * S ^ (1 / 2 : ℝ) = 2 * Ce * CN * (m * S ^ (1 / 2 : ℝ)) := by rw [hk]; ring
        _ ≤ 2 * Ce * CN * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := mul_one _
    have h3 : 2 * Real.exp (4 * k * S ^ (1 / 2 : ℝ)) ≤ 2 * Real.exp (8 * Ce * CN) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
      rw [mul_assoc]
      linarith
    rw [ENNReal.coe_mul, ← mul_assoc]
    exact mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal h3) _) _
  set f : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (k * r ^ (-(1 / 2) : ℝ)) * gU A φ 0 r with hf
  have key : ∀ T ∈ Ioo s S, gU A φ 0 s ≤ Ce * D + ∫⁻ r in Ioo 0 T, f r := by
    intro T hT
    have hTS : T ≤ S := hT.2.le
    have hsT : s ∈ Ioo 0 T := ⟨hs.1, hT.1⟩
    have hsub := slab_mono hTS
    set I : ℝ≥0∞ := ∫⁻ r in Ioo 0 T, ENNReal.ofReal (CN * m * r ^ (-(1 / 2) : ℝ)) * gU A φ 0 r
      with hI
    have h1 : ∀ j : Fin 2, eLpNorm (fun x => covD A (ex j) φ (s, x)) 2 volume ≤
        Ce * (eLpNorm (X.Dφ j) 2 volume + I) := by
      intro j
      have hE := hCe T A (covD A (ex j) φ) (parOp A (covD A (ex j) φ)) (X.Dφ j)
        (h.ym.smooth.mono hsub) ((contDiffOn_U h j).mono hsub) (fun _ _ => rfl)
        ((memLp_U h j).mono_measure (Measure.restrict_mono hsub le_rfl)) (h.trace_Dφ j)
      have h2 : eLpNorm (fun x => covD A (ex j) φ (s, x)) 2 volume =
          parNorm A 0 0 2 (covD A (ex j) φ) s := by
        simp [parNorm]
      rw [h2]
      refine ((le_supNorm hsT).trans le_self_add).trans (hE.trans (mul_le_mul_right
        (add_le_add_right ?_ _) _))
      rw [scaleNorm_one_eq (aemeasurable_parNorm (h.ym.smooth.mono hsub)
        ((contDiffOn_N h j).mono hsub) 1 0 2)]
      refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
      have hrS : r ∈ Ioo 0 S := ⟨hr.1, hr.2.trans_le hTS⟩
      have h3 := hCN S X A φ h r hrS j
      rw [zero_add, Finset.sum_range_one, ← hMdef] at h3
      refine (mul_le_mul_left h3 _).trans_eq ?_
      have h4 : (CN : ℝ≥0∞) * M * ENNReal.ofReal (√r) * ENNReal.ofReal r⁻¹ =
          ENNReal.ofReal (CN * m * r ^ (-(1 / 2) : ℝ)) := by
        have h5 : √r * r⁻¹ = r ^ (-(1 / 2) : ℝ) := by
          rw [Real.rpow_neg hr.1.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
            Real.sqrt_div_self]
        rw [← h5, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_coe_nnreal, hm,
          ENNReal.ofReal_toReal hMt]
        ring
      rw [← h4]
      ring
    have h6 : ∫⁻ r in Ioo 0 T, f r = (Ce : ℝ≥0∞) * (I + I) := by
      have h7 : ∀ r, f r = (2 * (Ce : ℝ≥0∞)) *
          (ENNReal.ofReal (CN * m * r ^ (-(1 / 2) : ℝ)) * gU A φ 0 r) := by
        intro r
        simp only [hf]
        rw [← mul_assoc, show k * r ^ (-(1 / 2) : ℝ) =
          (2 * Ce) * (CN * m * r ^ (-(1 / 2) : ℝ)) by rw [hk]; ring,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
      rw [lintegral_congr h7, lintegral_const_mul' _ _
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top), ← hI]
      ring
    rw [h6, gU_zero, Fin.sum_univ_two, hD, Fin.sum_univ_two]
    refine (add_le_add (h1 0) (h1 1)).trans_eq ?_
    ring
  -- let `T` decrease to `s`
  set R : ℝ≥0∞ := ENNReal.ofReal (k * s ^ (-(1 / 2) : ℝ)) * (Mb + Mb) with hR
  have hRt : R ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hMb, hMb⟩)
  have h8 : ∀ T ∈ Ioo s S, gU A φ 0 s ≤
      Ce * D + (∫⁻ r in Ioo 0 s, f r) + R * ENNReal.ofReal (T - s) := by
    intro T hT
    refine (key T hT).trans ?_
    rw [add_assoc]
    refine add_le_add_right ?_ _
    rw [← Ioc_union_Ioo_eq_Ioo hs.1.le hT.1]
    refine (lintegral_union_le _ _ _).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm]
    · refine (setLIntegral_mono measurable_const (g := fun _ => R) fun r hr => ?_).trans_eq ?_
      · refine mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hk0))
          (hbound r ⟨hs.1.trans hr.1, hr.2.trans hT.2⟩)
        exact Real.rpow_le_rpow_of_nonpos hs.1 hr.1.le (by norm_num)
      · rw [setLIntegral_const, Real.volume_Ioo]
  have hlim : Tendsto (fun T => Ce * D + (∫⁻ r in Ioo 0 s, f r) + R * ENNReal.ofReal (T - s))
      (𝓝[>] s) (𝓝 (Ce * D + ∫⁻ r in Ioo 0 s, f r)) := by
    have h9 : Tendsto (fun T => ENNReal.ofReal (T - s)) (𝓝[>] s) (𝓝 0) := by
      have : Tendsto (fun T => ENNReal.ofReal (T - s)) (𝓝 s) (𝓝 (ENNReal.ofReal (s - s))) :=
        ENNReal.tendsto_ofReal (tendsto_id.sub_const s)
      rw [sub_self, ENNReal.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.add (ENNReal.Tendsto.const_mul h9 (Or.inr hRt))
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hs.2] with T hT using h8 T hT

/-- The source `N_j = (𝐃_s - 𝐃^ℓ𝐃_ℓ) 𝐃_j φ` satisfies `‖N_j(s)‖₂ ≤ C s^{-1/2} ‖F₀‖₂ ‖𝐃φ̄‖₂`. -/
theorem eLpNorm_parOp_covD_le : ∃ C : ℝ≥0, ∀ (S : ℝ) (X : FEConfig)
    (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ), 0 < S → IsCaloricFlow S X A φ →
    eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) → ∀ s ∈ Ioo 0 S, ∀ j : Fin 2,
    eLpNorm (fun x => parOp A (covD A (ex j) φ) (s, x)) 2 volume ≤
      C * eLpNorm X.F 2 volume * (∑ i, eLpNorm (X.Dφ i) 2 volume) *
        ENNReal.ofReal (s ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨C0, hC0⟩ := order_zero
  obtain ⟨CN, hCN⟩ := source_bound 0
  refine ⟨CN * C0, fun S X A φ hS h hF s hs j => ?_⟩
  have h1 := hCN S X A φ h s hs j
  rw [zero_add, Finset.sum_range_one] at h1
  have h2 : parNorm A 1 0 2 (parOp A (covD A (ex j) φ)) s =
      ENNReal.ofReal s * eLpNorm (fun x => parOp A (covD A (ex j) φ) (s, x)) 2 volume := by
    simp [parNorm]
  have h3 : ENNReal.ofReal s⁻¹ * ENNReal.ofReal s = 1 := by
    rw [← ENNReal.ofReal_mul (by exact (inv_pos.2 hs.1).le), inv_mul_cancel₀ hs.1.ne',
      ENNReal.ofReal_one]
  have h4 : ENNReal.ofReal s⁻¹ * ENNReal.ofReal (√s) = ENNReal.ofReal (s ^ (-(1 / 2) : ℝ)) := by
    rw [← ENNReal.ofReal_mul (by exact (inv_pos.2 hs.1).le), Real.rpow_neg hs.1.le,
      ← Real.sqrt_eq_rpow, inv_mul_eq_div, Real.sqrt_div_self]
  rw [h2] at h1
  calc eLpNorm (fun x => parOp A (covD A (ex j) φ) (s, x)) 2 volume
      = ENNReal.ofReal s⁻¹ * (ENNReal.ofReal s *
          eLpNorm (fun x => parOp A (covD A (ex j) φ) (s, x)) 2 volume) := by
        rw [← mul_assoc, h3, one_mul]
    _ ≤ ENNReal.ofReal s⁻¹ * (CN * eLpNorm X.F 2 volume * (ENNReal.ofReal (√s) *
          (C0 * ∑ i, eLpNorm (X.Dφ i) 2 volume))) :=
        mul_le_mul_right (h1.trans (mul_le_mul_right
          (mul_le_mul_right (hC0 S X A φ hS h hF s hs) _) _)) _
    _ = _ := by rw [← h4, ENNReal.coe_mul]; ring

/-! ### All orders -/

/-- **Smoothing for `𝐃φ` in `L²`**: all covariant derivatives of `𝐃_j φ` are bounded in
`L^∞_s L²_x` and `L²_{ds/s} L²_x` by the data. -/
theorem covD_smoothing_two (n : ℕ) : ∃ C : ℝ≥0, ∀ (S : ℝ) (X : FEConfig)
    (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ), 0 < S → IsCaloricFlow S X A φ →
    eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) → ∀ j : Fin 2,
    supNorm (Ioo 0 S) (parNorm A 0 n 2 (covD A (ex j) φ)) ≤
        C * ∑ i, eLpNorm (X.Dφ i) 2 volume ∧
      scaleNorm (Ioo 0 S) 2 (parNorm A 0 (n + 1) 2 (covD A (ex j) φ)) ≤
        C * ∑ i, eLpNorm (X.Dφ i) 2 volume := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  obtain ⟨C0, hC0⟩ := order_zero
  obtain ⟨Cs, hCs⟩ := parabolic_smoothing n
  choose CN hCN using source_bound
  choose! Ci hCi using ih
  set K : ℕ → ℝ≥0 := fun b => if b = 0 then 2 * C0 else 2 * Ci (b - 1) with hK
  set L : ℝ≥0 := ∑ m ∈ Finset.range (n + 1), CN m * ∑ b ∈ Finset.range (m + 1), K b with hL
  refine ⟨Cs * (1 + L), fun S X A φ hS h hF j => ?_⟩
  set D := ∑ i, eLpNorm (X.Dφ i) 2 volume with hD
  set M := eLpNorm X.F 2 volume with hMdef
  have hMS : M * ENNReal.ofReal (√S) ≤ 1 := by
    refine (mul_le_mul_left hF _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_add hS,
      neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  have hint : ∀ b ≤ n, ∫⁻ s in Ioo 0 S, ENNReal.ofReal (√s) * gU A φ b s * ENNReal.ofReal s⁻¹ ≤
      K b * ENNReal.ofReal (√S) * D := by
    intro b hb
    by_cases hb0 : b = 0
    · subst hb0
      have h1 : ∀ s ∈ Ioo 0 S, ENNReal.ofReal (√s) * gU A φ 0 s * ENNReal.ofReal s⁻¹ ≤
          (C0 * D) * ENNReal.ofReal (s ^ (-(1 / 2) : ℝ)) := by
        intro s hs
        have h2 : √s * s⁻¹ = s ^ (-(1 / 2) : ℝ) := by
          rw [Real.rpow_neg hs.1.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, Real.sqrt_div_self]
        rw [← h2, ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_right_comm,
          mul_comm (C0 * D : ℝ≥0∞)]
        exact mul_le_mul_right (hC0 S X A φ hS h hF s hs) _
      refine (setLIntegral_mono' measurableSet_Ioo h1).trans_eq ?_
      rw [lintegral_const_mul _ (by fun_prop), lintegral_Ioo_rpow_neg hS.le (by norm_num)]
      have h3 : S ^ (1 - 1 / 2 : ℝ) / (1 - 1 / 2) = 2 * √S := by
        rw [Real.sqrt_eq_rpow]; norm_num; ring
      rw [h3, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, hK]
      simp only [ite_true, ENNReal.coe_mul, ENNReal.coe_ofNat]
      ring
    · obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
      refine (lintegral_sqrt_mul_le hS.le (aemeasurable_gU h _)).trans ?_
      have h1 : scaleNorm (Ioo 0 S) 2 (gU A φ (c + 1)) ≤ 2 * Ci c * D := by
        have h2 : gU A φ (c + 1) = ∑ l, parNorm A 0 (c + 1) 2 (covD A (ex l) φ) := by
          funext s
          simp [gU]
        unfold scaleNorm
        rw [h2]
        refine (eLpNorm_sum_le one_le_two).trans ?_
        refine (Finset.sum_le_sum fun l _ =>
          (hCi c (by omega) S X A φ hS h hF l).2).trans_eq ?_
        rw [Fin.sum_univ_two, ← hD]
        ring
      refine (mul_le_mul_right h1 _).trans_eq ?_
      rw [hK]
      simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, ENNReal.coe_mul,
        ENNReal.coe_ofNat]
      ring
  have hsrc : ∀ m ∈ Finset.range (n + 1),
      scaleNorm (Ioo 0 S) 1 (parNorm A 1 m 2 (parOp A (covD A (ex j) φ))) ≤
        ((CN m * ∑ b ∈ Finset.range (m + 1), K b : ℝ≥0) : ℝ≥0∞) * D := by
    intro m hm
    rw [Finset.mem_range] at hm
    rw [scaleNorm_one_eq (aemeasurable_parNorm h.ym.smooth (contDiffOn_N h j) 1 m 2)]
    have hMt : M ≠ ⊤ := (hF.trans_lt ENNReal.ofReal_lt_top).ne
    have h1 : ∀ s ∈ Ioo 0 S,
        parNorm A 1 m 2 (parOp A (covD A (ex j) φ)) s * ENNReal.ofReal s⁻¹ ≤
          (CN m * M) * ∑ b ∈ Finset.range (m + 1),
            ENNReal.ofReal (√s) * gU A φ b s * ENNReal.ofReal s⁻¹ := by
      intro s hs
      refine (mul_le_mul_left (hCN m S X A φ h s hs j) _).trans_eq ?_
      rw [← hMdef, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    have hmeas : ∀ b, AEMeasurable
        (fun s => ENNReal.ofReal (√s) * gU A φ b s * ENNReal.ofReal s⁻¹)
        (volume.restrict (Ioo 0 S)) := fun b =>
      ((show AEMeasurable (fun s : ℝ => ENNReal.ofReal (√s)) (volume.restrict (Ioo 0 S)) by
        fun_prop).mul (aemeasurable_gU h b)).mul (by fun_prop)
    refine (setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall h1)).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.coe_ne_top hMt),
      lintegral_finsetSum' _ fun b _ => hmeas b]
    refine (mul_le_mul_right (Finset.sum_le_sum fun b hb => hint b (by
      rw [Finset.mem_range] at hb; omega)) _).trans ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← ENNReal.ofNNReal_finsetSum]
    calc (CN m : ℝ≥0∞) * M *
          (((∑ b ∈ Finset.range (m + 1), K b : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (√S) * D)
        = ((CN m * ∑ b ∈ Finset.range (m + 1), K b : ℝ≥0) : ℝ≥0∞) *
            (M * ENNReal.ofReal (√S)) * D := by
          rw [ENNReal.coe_mul]; ring
      _ ≤ ((CN m * ∑ b ∈ Finset.range (m + 1), K b : ℝ≥0) : ℝ≥0∞) * 1 * D :=
          mul_le_mul_left (mul_le_mul_right hMS _) _
      _ = _ := by rw [mul_one]
  have hmain := hCs S A X.F (covD A (ex j) φ) (parOp A (covD A (ex j) φ)) (X.Dφ j) hS h.ym h.mag
    hF (contDiffOn_U h j) (fun _ _ => rfl) (memLp_U h j) (h.trace_Dφ j)
  have htot : supNorm (Ioo 0 S) (parNorm A 0 n 2 (covD A (ex j) φ)) +
      scaleNorm (Ioo 0 S) 2 (parNorm A 0 (n + 1) 2 (covD A (ex j) φ)) ≤
        (Cs * (1 + L) : ℝ≥0) * D := by
    refine hmain.trans ?_
    rw [ENNReal.coe_mul, mul_assoc, ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
    refine mul_le_mul_right (add_le_add ?_ ?_) _
    · exact Finset.single_le_sum (f := fun i => eLpNorm (X.Dφ i) 2 volume) (fun _ _ => zero_le)
        (Finset.mem_univ j)
    · refine (Finset.sum_le_sum hsrc).trans_eq ?_
      rw [← Finset.sum_mul, ← ENNReal.ofNNReal_finsetSum]
  exact ⟨le_self_add.trans htot, le_add_self.trans htot⟩

end Magnetic
