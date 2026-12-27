module

public import css_gwp.Caloric.GaussTension.Duhamel
public import css_gwp.Caloric.GradientSmoothing.Tools
public import css_gwp.Magnetic.ParabolicSmoothing
public import css_gwp.Magnetic.ParabolicInterpolation
public import css_gwp.Magnetic.CovariantIdentities
public import css_gwp.Magnetic.Parabolic.Words

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace Magnetic

open Heat

variable {S : ℝ} {X : FEConfig} {A : HPlane → HPlane →L[ℝ] ℝ} {φ : HPlane → ℂ}

/-! ### The source `|𝐃φ|²` and its spatial derivatives -/

private theorem fderiv_list_sum {E β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : β → E → ℂ) (v : E) {x : E} :
    ∀ L : List β, (∀ b ∈ L, DifferentiableAt ℝ (g b) x) →
      DifferentiableAt ℝ (fun y => (L.map fun b => g b y).sum) x ∧
      fderiv ℝ (fun y => (L.map fun b => g b y).sum) x v =
        (L.map fun b => fderiv ℝ (g b) x v).sum
  | [], _ => by simp
  | b :: L, h => by
      have hb := h b (List.mem_cons_self ..)
      have hL := fderiv_list_sum g v L fun c hc => h c (List.mem_cons_of_mem _ hc)
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons]
        exact hb.add hL.1
      · simp only [List.map_cons, List.sum_cons]
        rw [fderiv_fun_add hb hL.1, add_apply, hL.2]

/-- **Leibniz rule** `∂_J (conj U V) = Σ conj (𝐃_a U) 𝐃_b V` over the splittings `(a, b)`. -/
theorem iterD_conj_mul (hA : ContDiffOn ℝ ∞ A (slab S)) {U V : HPlane → ℂ}
    (hU : ContDiffOn ℝ ∞ U (slab S)) (hV : ContDiffOn ℝ ∞ V (slab S)) (J : List (Fin 2)) :
    EqOn (iterD ex J (fun z => conj (U z) * V z))
      (fun z => ((wordSplits J).map fun ab =>
        conj (iterCovD A ex ab.1 U z) * iterCovD A ex ab.2 V z).sum) (slab S) := by
  induction J with
  | nil => intro x _; simp [wordSplits, iterD, iterCovD]
  | cons j J ih =>
    intro x hx
    have hΩ := isOpen_slab S
    have hxn := hΩ.mem_nhds hx
    have hda : ∀ a : List (Fin 2), DifferentiableAt ℝ (iterCovD A ex a U) x := fun a =>
      ((contDiffOn_iterCovD hΩ hA hU ex a).contDiffAt hxn).differentiableAt (by simp)
    have hdb : ∀ b : List (Fin 2), DifferentiableAt ℝ (iterCovD A ex b V) x := fun b =>
      ((contDiffOn_iterCovD hΩ hA hV ex b).contDiffAt hxn).differentiableAt (by simp)
    have hdc : ∀ a : List (Fin 2), DifferentiableAt ℝ (fun y => conj (iterCovD A ex a U y)) x :=
      fun a => (Complex.conjCLE.differentiableAt.comp x (hda a) :)
    change fderiv ℝ (iterD ex J fun z => conj (U z) * V z) x (ex j) = _
    rw [(ih.eventuallyEq_of_mem hxn).fderiv_eq,
      (fderiv_list_sum (fun (ab : List (Fin 2) × List (Fin 2)) z =>
        conj (iterCovD A ex ab.1 U z) * iterCovD A ex ab.2 V z) (ex j) (wordSplits J)
        fun ab _ => (hdc ab.1).mul (hdb ab.2)).2]
    dsimp only
    rw [sum_map_wordSplits_cons_eq]
    congr 1
    refine List.map_congr_left fun ab _ => ?_
    rw [covD_product_rule (A := A) (hda ab.1) (hdb ab.2)]
    rfl

private theorem length_wordSplits (J : List (Fin 2)) : (wordSplits J).length = 2 ^ J.length := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    have : ∀ L : List (List (Fin 2) × List (Fin 2)),
        (L.flatMap fun ab => [(j :: ab.1, ab.2), (ab.1, j :: ab.2)]).length = 2 * L.length := by
      intro L
      induction L with
      | nil => rfl
      | cons a L ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons,
          List.length_nil]; omega
    rw [wordSplits, this, ih, List.length_cons, pow_succ, mul_comm]

theorem eLpNorm_list_map_sum_le {β : Type*} (g : β → Plane → ℂ) (B : ℝ≥0∞) :
    ∀ L : List β, (∀ b ∈ L, eLpNorm (g b) 2 volume ≤ B) →
      eLpNorm (fun x => (L.map fun b => g b x).sum) 2 volume ≤ L.length * B
  | [], _ => by simp
  | b :: L, h => by
      have hL := eLpNorm_list_map_sum_le g B L fun c hc => h c (List.mem_cons_of_mem _ hc)
      have hb := h b (List.mem_cons_self ..)
      have e1 : (fun x => ((b :: L).map fun b => g b x).sum) =
          g b + fun x => (L.map fun b => g b x).sum := by
        funext x; simp
      rw [e1, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (_ * _)]
      exact (eLpNorm_add_le one_le_two).trans (add_le_add hb hL)

/-- The `L^∞` norms `s^{1/2} (s^{1/2}𝐃)^{(α)} 𝐃φ`, `α ≤ m`. -/
@[expose] noncomputable def srcP (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ) (m : ℕ)
    (s : ℝ) : ℝ≥0∞ :=
  ∑ α ∈ Finset.range (m + 1), parNorm A 0 (α + 1) ⊤ φ s

/-- The `L²` norms `(s^{1/2}𝐃)^{(β+1)} 𝐃φ`, `β ≤ m`. -/
@[expose] noncomputable def srcQ (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ) (m : ℕ)
    (s : ℝ) : ℝ≥0∞ :=
  ∑ β ∈ Finset.range (m + 1), parNorm A (-(1 / 2)) (β + 2) 2 φ s

private theorem term_le (hA : ContDiffOn ℝ ∞ A (slab S)) (hφ : ContDiffOn ℝ ∞ φ (slab S))
    {m : ℕ} {r : ℝ} (hr : r ∈ Ioo 0 S) (u v : List (Fin 2)) (α β : ℕ)
    (hu : u.length = α + 1) (hv : v.length = β + 2) (h : α + β = m) :
    ENNReal.ofReal (r ^ (1 + (m : ℝ) / 2)) *
        eLpNorm (fun x => ‖iterCovD A ex u φ (r, x)‖ * ‖iterCovD A ex v φ (r, x)‖) 2 volume ≤
      srcP A φ m r * srcQ A φ m r := by
  have hr0 : 0 < r := hr.1
  have hc : ∀ w, Continuous fun x => iterCovD A ex w φ (r, x) := fun w =>
    continuous_slice_of_continuousOn_slab
      (contDiffOn_iterCovD (isOpen_slab S) hA hφ ex w).continuousOn hr
  have h1 : eLpNorm (fun x => ‖iterCovD A ex u φ (r, x)‖ * ‖iterCovD A ex v φ (r, x)‖) 2 volume ≤
      eLpNorm (fun x => iterCovD A ex u φ (r, x)) ⊤ volume *
        eLpNorm (fun x => iterCovD A ex v φ (r, x)) 2 volume := by
    have := eLpNorm_smul_le_mul_eLpNorm (p := ⊤) (q := 2) (r := 2) (μ := (volume : Measure Plane))
      (φ := fun x => ‖iterCovD A ex u φ (r, x)‖) (f := fun x => ‖iterCovD A ex v φ (r, x)‖)
      (hc u).norm.aestronglyMeasurable (hc v).norm.aestronglyMeasurable
    rwa [eLpNorm_norm _ (hc u).aestronglyMeasurable,
      eLpNorm_norm _ (hc v).aestronglyMeasurable] at this
  have he : r ^ (1 + (m : ℝ) / 2) =
      r ^ (0 + (u.length : ℝ) / 2) * r ^ (-(1 / 2) + (v.length : ℝ) / 2) := by
    rw [← Real.rpow_add hr0]
    congr 1
    rw [hu, hv, ← h]
    push_cast
    ring
  rw [he, ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _)]
  refine (mul_le_mul_right h1 _).trans ?_
  rw [mul_mul_mul_comm]
  refine mul_le_mul' ?_ ?_
  · refine (eLpNorm_iterCovD_le_parNorm A 0 ⊤ φ r u).trans ?_
    rw [hu]
    exact Finset.single_le_sum (f := fun α => parNorm A 0 (α + 1) ⊤ φ r) (fun _ _ => zero_le)
      (Finset.mem_range.2 (by omega))
  · refine (eLpNorm_iterCovD_le_parNorm A (-(1 / 2)) 2 φ r v).trans ?_
    rw [hv]
    exact Finset.single_le_sum (f := fun β => parNorm A (-(1 / 2)) (β + 2) 2 φ r)
      (fun _ _ => zero_le) (Finset.mem_range.2 (by omega))

/-- `s^{1+m/2} ‖∂_J |𝐃φ|²‖₂ ≤ c_m P Q` for words of length `m + 1`. -/
theorem iterD_gaussSource_le (h : IsCaloricFlow S X A φ) {m : ℕ} {r : ℝ} (hr : r ∈ Ioo 0 S)
    (J : List (Fin 2)) (hJ : J.length = m + 1) :
    ENNReal.ofReal (r ^ (1 + (m : ℝ) / 2)) *
        eLpNorm (fun x => iterD ex J (gaussSource A φ) (r, x)) 2 volume ≤
      (2 * 2 ^ (m + 1) : ℕ) * (srcP A φ m r * srcQ A φ m r) := by
  set U : Fin 2 → HPlane → ℂ := fun k => covD A (ex k) φ with hU
  have hUs : ∀ k, ContDiffOn ℝ ∞ (U k) (slab S) := contDiffOn_covD_flow h
  have hΩ := isOpen_slab S
  have hA := h.ym.smooth
  have hsrc : gaussSource A φ = fun z => conj (U 0 z) * U 0 z + conj (U 1 z) * U 1 z := by
    funext z
    rw [gaussSource, Fin.sum_univ_two, Complex.conj_mul', Complex.conj_mul']
    push_cast
    rfl
  have hprod : ∀ k, ContDiffOn ℝ ∞ (fun z => conj (U k z) * U k z) (slab S) := fun k =>
    (Complex.conjCLE.contDiff.comp_contDiffOn (hUs k) :
      ContDiffOn ℝ ∞ (fun z => conj (U k z)) (slab S)).mul (hUs k)
  have hadd : ∀ J : List (Fin 2), EqOn (iterD ex J (gaussSource A φ))
      (fun z => iterD ex J (fun z => conj (U 0 z) * U 0 z) z +
        iterD ex J (fun z => conj (U 1 z) * U 1 z) z) (slab S) := by
    intro J
    induction J with
    | nil => intro z _; simp only [iterD, hsrc]
    | cons j J ih =>
      intro z hz
      have hzn := hΩ.mem_nhds hz
      have hd : ∀ k, DifferentiableAt ℝ (iterD ex J (fun z => conj (U k z) * U k z)) z := fun k =>
        ((contDiffOn_iterD hΩ (hprod k) ex J).contDiffAt hzn).differentiableAt (by simp)
      change fderiv ℝ (iterD ex J (gaussSource A φ)) z (ex j) = _
      rw [(ih.eventuallyEq_of_mem hzn).fderiv_eq, fderiv_fun_add (hd 0) (hd 1), add_apply]
      rfl
  set B : ℝ≥0∞ := ENNReal.ofReal (r ^ (1 + (m : ℝ) / 2)) with hB
  have hB0 : B ≠ 0 := by
    rw [hB, Ne, ENNReal.ofReal_eq_zero, not_le]
    exact Real.rpow_pos_of_pos hr.1 _
  have hBt : B ≠ ⊤ := ENNReal.ofReal_ne_top
  set R := srcP A φ m r * srcQ A φ m r with hR
  have hk : ∀ k, eLpNorm (fun x => iterD ex J (fun z => conj (U k z) * U k z) (r, x)) 2 volume ≤
      (2 ^ (m + 1) : ℕ) * (B⁻¹ * R) := by
    intro k
    have e1 : (fun x => iterD ex J (fun z => conj (U k z) * U k z) (r, x)) = fun x =>
        ((wordSplits J).map fun ab =>
          conj (iterCovD A ex ab.1 (U k) (r, x)) * iterCovD A ex ab.2 (U k) (r, x)).sum :=
      funext fun x => iterD_conj_mul hA (hUs k) (hUs k) J ⟨hr, mem_univ _⟩
    rw [e1, ← hJ, ← length_wordSplits J]
    refine eLpNorm_list_map_sum_le (fun (ab : List (Fin 2) × List (Fin 2)) x =>
      conj (iterCovD A ex ab.1 (U k) (r, x)) * iterCovD A ex ab.2 (U k) (r, x)) _ _ fun ab hab => ?_
    have hlen := length_of_mem_wordSplits J ab hab
    have happ : ∀ a : List (Fin 2), iterCovD A ex a (U k) = iterCovD A ex (a ++ [k]) φ :=
      fun a => (iterCovD_append A ex a [k] φ).symm
    have hc : ∀ w, Continuous fun x => iterCovD A ex w φ (r, x) := fun w =>
      continuous_slice_of_continuousOn_slab
        (contDiffOn_iterCovD hΩ hA h.smooth ex w).continuousOn hr
    have key : ∀ x y : ℝ≥0∞, B * x ≤ y → x ≤ B⁻¹ * y := fun x y hxy => by
      refine le_of_eq_of_le ?_ (mul_le_mul_right hxy B⁻¹)
      rw [← mul_assoc, ENNReal.inv_mul_cancel hB0 hBt, one_mul]
    refine key _ _ ?_
    rw [happ, happ]
    have hm : AEStronglyMeasurable (fun x =>
        conj (iterCovD A ex (ab.1 ++ [k]) φ (r, x)) * iterCovD A ex (ab.2 ++ [k]) φ (r, x))
        volume :=
      ((Complex.continuous_conj.comp (hc _)).mul (hc _)).aestronglyMeasurable
    rcases Nat.eq_zero_or_pos ab.2.length with h0 | h0
    · rw [eLpNorm_congr_norm_ae (g := fun x => ‖iterCovD A ex (ab.2 ++ [k]) φ (r, x)‖ *
        ‖iterCovD A ex (ab.1 ++ [k]) φ (r, x)‖) hm
        ((hc _).norm.mul (hc _).norm).aestronglyMeasurable (Eventually.of_forall fun x => by
          rw [norm_mul, RCLike.norm_conj, norm_mul, norm_norm, norm_norm, mul_comm])]
      refine term_le hA h.smooth hr (ab.2 ++ [k]) (ab.1 ++ [k]) 0 m ?_ ?_ (zero_add m)
      · simp [h0]
      · simp; omega
    · rw [eLpNorm_congr_norm_ae (g := fun x => ‖iterCovD A ex (ab.1 ++ [k]) φ (r, x)‖ *
        ‖iterCovD A ex (ab.2 ++ [k]) φ (r, x)‖) hm
        ((hc _).norm.mul (hc _).norm).aestronglyMeasurable (Eventually.of_forall fun x => by
          rw [norm_mul, RCLike.norm_conj, norm_mul, norm_norm, norm_norm])]
      refine term_le hA h.smooth hr (ab.1 ++ [k]) (ab.2 ++ [k]) ab.1.length (ab.2.length - 1)
        ?_ ?_ (by omega)
      · simp
      · simp; omega
  have hsum : eLpNorm (fun x => iterD ex J (gaussSource A φ) (r, x)) 2 volume ≤
      (2 * 2 ^ (m + 1) : ℕ) * (B⁻¹ * R) := by
    have e1 : (fun x => iterD ex J (gaussSource A φ) (r, x)) =
        (fun x => iterD ex J (fun z => conj (U 0 z) * U 0 z) (r, x)) +
          fun x => iterD ex J (fun z => conj (U 1 z) * U 1 z) (r, x) :=
      funext fun x => hadd J ⟨hr, mem_univ _⟩
    rw [e1]
    refine (eLpNorm_add_le one_le_two).trans ((add_le_add (hk 0) (hk 1)).trans_eq ?_)
    push_cast
    ring
  refine (mul_le_mul_right hsum B).trans_eq ?_
  rw [mul_left_comm, ← mul_assoc B, ENNReal.mul_inv_cancel hB0 hBt, one_mul]

/-! ### Bounds for `P` and `Q` -/

/-- `P` is bounded in `L²_{ds/s}` by the data. -/
theorem scaleNorm_srcP_le (m : ℕ) : ∃ C : ℝ≥0, ∀ (S : ℝ) (X : FEConfig)
    (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ), 0 < S → IsCaloricFlow S X A φ →
    eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) →
    scaleNorm (Ioo 0 S) 2 (srcP A φ m) ≤ C * ∑ j, eLpNorm (X.Dφ j) 2 volume := by
  have h1 : ∀ α : ℕ, ∃ C : ℝ≥0, ∀ (S : ℝ) (X : FEConfig)
      (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ), 0 < S → IsCaloricFlow S X A φ →
      eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) →
      scaleNorm (Ioo 0 S) 2 (parNorm A 0 (α + 1) ⊤ φ) ≤ C * ∑ j, eLpNorm (X.Dφ j) 2 volume := by
    have h0 : (-((⊤ : ℝ≥0∞)⁻¹).toReal) = 0 := by simp
    rintro (_ | α)
    · obtain ⟨C, hC⟩ := covD_strichartz (p := ⊤) ENNReal.ofNat_lt_top
      refine ⟨C, fun S X A φ hS h hF => ?_⟩
      have := hC S X A φ hS h hF
      rwa [h0] at this
    · obtain ⟨C, hC⟩ := covD_smoothing α
      refine ⟨C, fun S X A φ hS h hF => ?_⟩
      have := le_add_self.trans (hC S X A φ ⊤ hS h hF le_top)
      rwa [h0] at this
  choose C hC using h1
  refine ⟨∑ α ∈ Finset.range (m + 1), C α, fun S X A φ hS h hF => ?_⟩
  refine (scaleNorm_sum_le one_le_two _ (fun α => parNorm A 0 (α + 1) ⊤ φ)).trans ?_
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  exact Finset.sum_le_sum fun α _ => hC α S X A φ hS h hF

/-- `Q` is bounded in `L²_{ds/s}` and in `L^∞_s` by the data. -/
theorem scaleNorm_srcQ_le (m : ℕ) : ∃ C : ℝ≥0, ∀ (S : ℝ) (X : FEConfig)
    (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ), 0 < S → IsCaloricFlow S X A φ →
    eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) →
    scaleNorm (Ioo 0 S) 2 (srcQ A φ m) ≤ C * ∑ j, eLpNorm (X.Dφ j) 2 volume := by
  have h1 : ∀ β : ℕ, ∃ C : ℝ≥0, ∀ (S : ℝ) (X : FEConfig)
      (A : HPlane → HPlane →L[ℝ] ℝ) (φ : HPlane → ℂ), 0 < S → IsCaloricFlow S X A φ →
      eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ)) →
      scaleNorm (Ioo 0 S) 2 (parNorm A (-(1 / 2)) (β + 2) 2 φ) ≤
        C * ∑ j, eLpNorm (X.Dφ j) 2 volume := by
    intro β
    have h0 : (-((2 : ℝ≥0∞)⁻¹).toReal) = -(1 / 2) := by simp
    obtain ⟨C, hC⟩ := covD_smoothing β
    refine ⟨C, fun S X A φ hS h hF => ?_⟩
    have := le_add_self.trans (hC S X A φ 2 hS h hF le_rfl)
    rwa [h0] at this
  choose C hC using h1
  refine ⟨∑ β ∈ Finset.range (m + 1), C β, fun S X A φ hS h hF => ?_⟩
  refine (scaleNorm_sum_le one_le_two _ (fun β => parNorm A (-(1 / 2)) (β + 2) 2 φ)).trans ?_
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  exact Finset.sum_le_sum fun β _ => hC β S X A φ hS h hF

/-- `P(s)` and `Q(s)` are finite for every `s`. -/
theorem srcP_srcQ_lt_top (hS : 0 < S) (h : IsCaloricFlow S X A φ)
    (hF : eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) (m : ℕ) {r : ℝ}
    (hr : r ∈ Ioo 0 S) : srcP A φ m r < ⊤ ∧ srcQ A φ m r < ⊤ := by
  have hD : ∀ C : ℝ≥0, (C : ℝ≥0∞) * ∑ j, eLpNorm (X.Dφ j) 2 volume < ⊤ := fun C =>
    ENNReal.mul_lt_top ENNReal.coe_lt_top X.dNorm_ne_top.lt_top
  refine ⟨ENNReal.sum_lt_top.2 fun α _ => ?_, ENNReal.sum_lt_top.2 fun β _ => ?_⟩
  · have h0 : (-((⊤ : ℝ≥0∞)⁻¹).toReal) = 0 := by simp
    cases α with
    | zero =>
      obtain ⟨C, hC⟩ := covD_smoothing 0
      have := (le_supNorm hr).trans (le_self_add.trans (hC S X A φ ⊤ hS h hF le_top))
      rw [h0] at this
      exact this.trans_lt (hD C)
    | succ α =>
      obtain ⟨C, hC⟩ := covD_smoothing (α + 1)
      have := (le_supNorm hr).trans (le_self_add.trans (hC S X A φ ⊤ hS h hF le_top))
      rw [h0] at this
      exact this.trans_lt (hD C)
  · have h0 : (-((2 : ℝ≥0∞)⁻¹).toReal) = -(1 / 2) := by simp
    obtain ⟨C, hC⟩ := covD_smoothing (β + 1)
    have := (le_supNorm hr).trans (le_self_add.trans (hC S X A φ 2 hS h hF le_rfl))
    rw [h0] at this
    exact this.trans_lt (hD C)

/-- `‖∂_J |𝐃φ(s)|²‖₂` is finite. -/
theorem memLp_iterD_gaussSource (hS : 0 < S) (h : IsCaloricFlow S X A φ)
    (hF : eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) {r : ℝ}
    (hr : r ∈ Ioo 0 S) (J : List (Fin 2)) (hJ : J ≠ []) :
    MemLp (fun x => iterD ex J (gaussSource A φ) (r, x)) 2 volume := by
  obtain ⟨m, hm⟩ : ∃ m, J.length = m + 1 :=
    ⟨J.length - 1, (Nat.succ_pred_eq_of_pos (List.length_pos_iff.2 hJ)).symm⟩
  have hc : Continuous fun x => iterD ex J (gaussSource A φ) (r, x) :=
    continuous_slice_of_continuousOn_slab
      (contDiffOn_iterD (isOpen_slab S) (contDiffOn_gaussSource h) ex J).continuousOn hr
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
  have h1 := iterD_gaussSource_le h hr J hm
  obtain ⟨hP, hQ⟩ := srcP_srcQ_lt_top hS h hF m hr
  have h2 := h1.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
    (ENNReal.mul_lt_top hP hQ))
  have hB0 : ENNReal.ofReal (r ^ (1 + (m : ℝ) / 2)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact Real.rpow_pos_of_pos hr.1 _
  exact lt_of_not_ge fun htop => h2.ne (by rw [top_le_iff.1 htop, ENNReal.mul_top hB0])

end Magnetic
