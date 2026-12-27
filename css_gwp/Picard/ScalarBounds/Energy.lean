module

public import css_gwp.Picard.ScalarBounds.Forcing
public import css_gwp.Picard.Growth.Basic
public import css_gwp.Picard.ExistsIterate.Basic
import css_gwp.Magnetic.Covariant.IterD

/-!
# Tools for the energy estimate of the perturbation

The covariant derivatives of the perturbation as paths, a Grönwall inequality, and the bounds of the
fields in the commutators.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic.AffineBounds

variable {lam T : ℝ} {X₀ : FEConfig} {aI : Fin 2 → Plane → ℝ} {φI : Plane → ℂ}
  {a adf acf : Pot} {φ ψ : HPlane → ℂ}

/-! ### The covariant derivatives of a path -/

/-- `𝐃_J u` as a function on the closed slab. -/
@[expose] noncomputable def covP (A : Pot) (u : HPlane → ℂ) : List (Fin 2) → HPlane → ℂ
  | [] => u
  | j :: J => fun z => sderiv j (covP A u J) z - Complex.I * (A j z : ℂ) * covP A u J z

/-- The covariant derivatives of a path in `H^∞` are paths in `H^∞`. -/
theorem hinfPath_covP (hT : 0 < T) {A : Pot} {u : HPlane → ℂ} (hA : ∀ k, CbPath T (A k))
    (hu : HinfPath T u) (J : List (Fin 2)) : HinfPath T (covP A u J) := by
  induction J with
  | nil => exact hu
  | cons j J ih =>
    have h1 : CbPath T fun z => Complex.I * (A j z : ℂ) :=
      (hA j).clm_comp (Complex.I • Complex.ofRealCLM)
    exact (ih.sderiv hT j).sub (HinfPath.cb_mul h1 ih)

/-- On the slices `covP` is the covariant derivative, also at `t = 0, T`. -/
theorem iterCovD_slice_covP (A : Pot) (u : HPlane → ℂ) (t : ℝ) (J : List (Fin 2)) :
    iterCovD (conn (A.at t)) e J (sl u t) = fun x => covP A u J (t, x) := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    funext x
    change covD (conn (A.at t)) (e j) (iterCovD (conn (A.at t)) e J (sl u t)) x = _
    rw [ih]
    unfold covD
    rw [conn_apply_basis]
    rfl

/-- On the open slab `covP` is the space-time covariant derivative. -/
theorem iterCovD_eqOn_covP (hT : 0 < T) {A : Pot} {u : HPlane → ℂ} (hA : ∀ k, CbPath T (A k))
    (hu : HinfPath T u) (J : List (Fin 2)) :
    EqOn (iterCovD (spConn A) ex J u) (covP A u J) (slab T) := by
  induction J with
  | nil => exact fun _ _ => rfl
  | cons j J ih =>
    intro z hz
    have hΩ := isOpen_slab_picard T
    have h1 : iterCovD (spConn A) ex J u =ᶠ[𝓝 z] covP A u J :=
      ih.eventuallyEq_of_mem (hΩ.mem_nhds hz)
    change covD (spConn A) (ex j) (iterCovD (spConn A) ex J u) z =
      sderiv j (covP A u J) z - Complex.I * (A j z : ℂ) * covP A u J z
    unfold covD
    rw [h1.fderiv_eq, ih hz, spConn_ex,
      sderiv_eq (hinfPath_covP hT hA hu J).1 j z hz]

/-- The Schrödinger operator depends only on the germ. -/
theorem schrOp_congr {A : Pot} {V : HPlane → ℝ} {f g : HPlane → ℂ} {Ω : Set HPlane}
    (hΩ : IsOpen Ω) (h : EqOn f g Ω) {z : HPlane} (hz : z ∈ Ω) :
    schrOp A V f z = schrOp A V g z := by
  have h1 : f =ᶠ[𝓝 z] g := h.eventuallyEq_of_mem (hΩ.mem_nhds hz)
  unfold schrOp covLap
  rw [h1.fderiv_eq, h hz]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  exact covD_congr hΩ (covD_congr hΩ h (ex j)) (ex j) hz

/-! ### Grönwall -/

/-- Grönwall's inequality in integral form. -/
theorem gronwall_integral {x : ℝ → ℝ} {T α κ : ℝ} (hx : ContinuousOn x (Icc 0 T)) (hT : 0 ≤ T)
    (hκ : 0 ≤ κ) (h : ∀ t ∈ Icc 0 T, x t ≤ α + κ * ∫ s in (0 : ℝ)..t, x s) :
    ∀ t ∈ Icc 0 T, x t ≤ α * Real.exp (κ * t) := by
  set z : ℝ → ℝ := IccExtend hT (domRestrict (Icc 0 T) x) with hz
  have hzc : Continuous z := hx.domRestrict.Icc_extend'
  have hzx : ∀ t ∈ Icc 0 T, z t = x t := fun t ht => by
    rw [hz, IccExtend_of_mem hT _ ht]
    rfl
  set Z : ℝ → ℝ := fun t => α + κ * ∫ s in (0 : ℝ)..t, z s with hZ
  have hZd : ∀ t, HasDerivAt Z (κ * z t) t := fun t =>
    ((hzc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul κ).const_add α
  have hxZ : ∀ t ∈ Icc 0 T, x t ≤ Z t := by
    intro t ht
    refine (h t ht).trans (le_of_eq ?_)
    rw [hZ]
    beta_reduce
    congr 2
    refine intervalIntegral.integral_congr fun s hs => (hzx s ?_).symm
    rw [uIcc_of_le ht.1] at hs
    exact ⟨hs.1, hs.2.trans ht.2⟩
  set W : ℝ → ℝ := fun t => Z t * Real.exp (-(κ * t)) with hW
  have hWd : ∀ t, HasDerivAt W
      (κ * z t * Real.exp (-(κ * t)) + Z t * (Real.exp (-(κ * t)) * -(κ * 1))) t := fun t =>
    (hZd t).mul (((hasDerivAt_id t).const_mul κ).fun_neg.exp)
  have hWa : AntitoneOn W (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t _ => (hWd t).continuousAt.continuousWithinAt)
      (fun t _ => (hWd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    have htI := Ioo_subset_Icc_self ht
    rw [(hWd t).deriv]
    have h1 : z t ≤ Z t := (hzx t htI).le.trans (hxZ t htI)
    have h2 : κ * (z t - Z t) * Real.exp (-(κ * t)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hκ (by linarith))
        (Real.exp_pos _).le
    nlinarith [h2]
  intro t ht
  have h1 : W t ≤ W 0 := hWa ⟨le_rfl, hT⟩ ht ht.1
  have h2 : W 0 = α := by simp [hW, hZ]
  rw [h2] at h1
  refine (hxZ t ht).trans ?_
  have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (κ * t)).le
  rwa [hW, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h3

/-! ### The fields in the commutators -/

/-- `(∂_t - Δ) f` of a path has `H^∞` slices. -/
theorem hinf_slabHeat (hT : 0 < T) {f : HPlane → ℝ} (hf : HinfPath T f) {t : ℝ}
    (ht : t ∈ Ioo 0 T) : Hinf fun x => slabHeat f (t, x) := by
  have hΩ := isOpen_slab_picard T
  set g : HPlane → ℝ := fun z => tderiv T f z -
    (sderiv 0 (sderiv 0 f) z + sderiv 1 (sderiv 1 f) z) with hg
  have hgP : HinfPath T g := (hf.tderiv hT).sub
    (((hf.sderiv hT 0).sderiv hT 0).add ((hf.sderiv hT 1).sderiv hT 1))
  have e1 : (fun x => slabHeat f (t, x)) = fun x => g (t, x) := by
    funext x
    have hz : ((t, x) : HPlane) ∈ slab T := ⟨ht, mem_univ x⟩
    have hsd : ∀ i : Fin 2, fderiv ℝ (fun w => fderiv ℝ f w (ex i)) (t, x) (ex i) =
        sderiv i (sderiv i f) (t, x) := by
      intro i
      rw [sderiv_eq (hf.sderiv hT i).1 i _ hz]
      have e2 : sderiv i f =ᶠ[𝓝 (t, x)] fun w => fderiv ℝ f w (ex i) :=
        eventually_of_mem (hΩ.mem_nhds hz) fun w hw => sderiv_eq hf.1 i w hw
      rw [e2.fderiv_eq]
    unfold slabHeat lap
    rw [Fin.sum_univ_two, hsd 0, hsd 1, hg]
    simp only [tderiv_eq hf.1 _ hz]
  rw [e1]
  exact hgP.slice hT t (Ioo_subset_Icc_self ht)

/-- The smooth representatives of the fields in the commutators, with their bounds. -/
theorem commField_bounds (h : IterationStep lam T X₀ aI φI a φ adf acf ψ) (hT : 0 < T) {N : ℕ}
    (hN : 3 ≤ N) {F : ℝ≥0}
    (hG : ∀ n ≤ N, gradNorm n 2 (gaussI aI φI) ≤ F)
    (hρ : ∀ t ∈ Icc 0 T, ∀ n ≤ N, gradNorm n 2 (fun x => chargeField φ (t, x)) ≤ F)
    (hK : ∀ t ∈ Ioo 0 T, ∀ n, n + 1 ≤ N → ∀ j,
      gradNorm n 2 (fun x => fluxK a φ j (t, x)) ≤ F) (i : Fin 4) :
    ∃ P : HPlane → ℝ, ContDiffOn ℝ ∞ P (slab T) ∧
      EqOn (commField (hat adf acf) (higgsV lam φ) i) P (slab T) ∧
      ∀ r ∈ Ioo 0 T, Hinf (fun x => P (r, x)) ∧
        ∀ n, n + (if i = 1 ∨ i = 2 then 1 else 0) ≤ N →
          gradNorm n 2 (fun x => P (r, x)) ≤ ((2 ^ N * 3 + ‖lam‖₊) * F : ℝ≥0) := by
  have hΩ := isOpen_slab_picard T
  have hGs := h.contDiff_gaussI
  have hρP : HinfPath T (chargeField φ) := (IsAffinePath.fields hT h.back h.path).2.2.1
  have hρS : ContDiffOn ℝ ∞ (chargeField φ) (slab T) := hρP.1.mono (slab_subset_closed T)
  have h2 : (2 : ℝ≥0) ≤ 2 ^ N * 3 := by
    have : (2 : ℝ≥0) ^ 1 ≤ 2 ^ N := pow_le_pow_right₀ one_le_two (by omega)
    rw [pow_one] at this
    exact this.trans (le_mul_of_one_le_right zero_le (by norm_num))
  -- the electric field
  have helec : ∀ j : Fin 2, ∃ P : HPlane → ℝ, ContDiffOn ℝ ∞ P (slab T) ∧
      EqOn (curv (dtConn (hat adf acf)) es (ex j)) P (slab T) ∧
      ∀ r ∈ Ioo 0 T, Hinf (fun x => P (r, x)) ∧
        ∀ n, n + 1 ≤ N → gradNorm n 2 (fun x => P (r, x)) ≤ ((2 ^ N * 3 + ‖lam‖₊) * F : ℝ≥0) := by
    intro j
    set P : HPlane → ℝ := fun z => fderiv ℝ (adf j) z es + slabHeat (acf j) z with hP
    have hPs : ContDiffOn ℝ ∞ P (slab T) :=
      (contDiffOn_fderiv_apply hΩ (h.contDiffOn_adf j) es).add
        (contDiffOn_slabHeat hΩ (h.contDiffOn_acf j))
    refine ⟨P, hPs, fun z hz => h.electric_eq z hz j, fun r hr => ?_⟩
    have hPH : Hinf fun x => P (r, x) :=
      hinf_add (h.hinf_dt_adf hr j) (hinf_slabHeat hT (h.path_cf j) hr)
    refine ⟨hPH, fun n hn => ?_⟩
    have key : ∀ L : List (Fin 2), L.length = n →
        eLpNorm (iterD e L fun x => P (r, x)) 2 volume ≤ ((3 * F : ℝ≥0) : ℝ≥0∞) := by
      intro L hL
      have h3F : (F : ℝ≥0∞) + F ≤ ((3 * F : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← two_mul]
        exact mul_le_mul_left (by norm_num) _
      have hGL : eLpNorm (iterD e (L ++ [j]) (gaussI aI φI)) 2 volume ≤ F := by
        refine (term_le_gradNorm _ 2 _).trans (hG _ ?_)
        simp; omega
      have hKL : ∀ k, eLpNorm (iterD e L fun x => fluxK a φ k (r, x)) 2 volume ≤ F := fun k =>
        (term_le_gradNorm L 2 _).trans (hK r hr _ (by omega) k)
      have hGc : (iterD e L fun y => fderiv ℝ (gaussI aI φI) y (e j)) =
          iterD e (L ++ [j]) (gaussI aI φI) := (iterD_concat _ _ _).symm
      by_cases hV : SolvesPrev T a φ
      · have e1 : (fun x => P (r, x)) = fun x => fluxK a φ j (r, x) +
            fderiv ℝ (gaussI aI φI) x (e j) := by
          funext x
          have hz : ((r, x) : HPlane) ∈ slab T := ⟨hr, mem_univ x⟩
          exact (h.electric_eq _ hz j).symm.trans (iterate_electric h hV _ hz j)
        rw [e1, iterD_fun_add (h.contDiff_fluxK hr j) (contDiff_dirD hGs (e j)), hGc]
        exact (eLpNorm_add_le one_le_two).trans ((add_le_add (hKL j) hGL).trans h3F)
      · have hφ : ∀ z, φ z = φI z.2 := by
          rcases h.prev with ⟨hV', _⟩ | ⟨_, hφ⟩
          exacts [absurd hV' hV, hφ]
        have e1 : (fun x => P (r, x)) = fun x => slabHeat (acf j) (r, x) := by
          funext x
          have hz : ((r, x) : HPlane) ∈ slab T := ⟨hr, mem_univ x⟩
          simp only [hP, iterate_transport_first h hφ _ hz j, zero_add]
        have haS : ContDiffOn ℝ ∞ (acf j) (slab T) := h.contDiffOn_acf j
        have e2 : (iterD e L fun x => slabHeat (acf j) (r, x)) =
            fun x => slabHeat (iterD ex L (acf j)) (r, x) := by
          rw [← iterD_ex_slice (contDiffOn_slabHeat hΩ haS) hr L]
          funext x
          exact iterD_slabHeat_eqOn hΩ haS L ⟨hr, mem_univ x⟩
        obtain ⟨Kdf, Kcf, hH, hheat⟩ := iterate_heat h L r hr
        have hKn : eLpNorm (Kcf j) 2 volume ≤ (F : ℝ≥0∞) + F := by
          refine (hH.eLpNorm_le j).2.trans ?_
          rw [Fin.sum_univ_two]
          refine add_le_add ?_ ?_
          all_goals
            rw [iterD_ex_slice (h.contDiffOn_fluxK _) hr L]
            exact hKL _
        have e3 : (fun x => slabHeat (iterD ex L (acf j)) (r, x)) =ᵐ[volume]
            fun x => Kcf j x + iterD e (L ++ [j]) (gaussI aI φI) x := by
          rw [← hGc]
          exact hheat j
        rw [e1, e2, eLpNorm_congr_ae e3]
        refine (eLpNorm_add_le one_le_two).trans ((add_le_add hKn hGL).trans ?_)
        rw [← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_le_coe]
        exact le_of_eq (by ring)
    refine (gradNorm_le_of_forall key).trans ?_
    rw [show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl, ← ENNReal.coe_pow, ← ENNReal.coe_mul,
      ENNReal.coe_le_coe, ← mul_assoc]
    refine mul_le_mul_left ((mul_le_mul_left (pow_le_pow_right₀ one_le_two (by omega)) _).trans
      le_self_add) _
  have hone : ∀ i : Fin 4, i = 1 ∨ i = 2 → ∃ P : HPlane → ℝ, ContDiffOn ℝ ∞ P (slab T) ∧
      EqOn (commField (hat adf acf) (higgsV lam φ) i) P (slab T) ∧
      ∀ r ∈ Ioo 0 T, Hinf (fun x => P (r, x)) ∧
        ∀ n, n + (if i = 1 ∨ i = 2 then 1 else 0) ≤ N →
          gradNorm n 2 (fun x => P (r, x)) ≤ ((2 ^ N * 3 + ‖lam‖₊) * F : ℝ≥0) := by
    rintro i (rfl | rfl)
    · exact helec 0
    · exact helec 1
  fin_cases i
  rotate_left
  · exact hone _ (Or.inl rfl)
  · exact hone _ (Or.inr rfl)
  · refine ⟨fun z => lam * chargeField φ z, contDiffOn_const.mul hρS, fun z _ => ?_,
      fun r hr => ?_⟩
    · change higgsV lam φ z = lam * chargeField φ z
      unfold higgsV chargeField
      ring
    have hρr := hρP.slice hT r (Ioo_subset_Icc_self hr)
    refine ⟨hinf_clm hρr (lam • ContinuousLinearMap.id ℝ ℝ), fun n hn => ?_⟩
    change n + 0 ≤ N at hn
    refine (gradNorm_const_mul_le hρr.1 lam n).trans ?_
    rw [ENNReal.coe_mul]
    refine mul_le_mul' ?_ (hρ r (Ioo_subset_Icc_self hr) n (by omega))
    rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe]
    exact le_add_self
  · refine ⟨fun z => chargeField φ z - gaussI aI φI z.2,
      hρS.sub (hGs.comp contDiff_snd).contDiffOn, fun z hz => iterate_curv h z hz,
      fun r hr => ?_⟩
    have hρr := hρP.slice hT r (Ioo_subset_Icc_self hr)
    refine ⟨hinf_sub hρr (h.datum.hinf_gaussI h.back), fun n hn => ?_⟩
    change n + 0 ≤ N at hn
    refine (gradNorm_sub_le hρr.1 hGs n one_le_two).trans ?_
    refine (add_le_add (hρ r (Ioo_subset_Icc_self hr) n (by omega)) (hG n (by omega))).trans ?_
    rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← two_mul]
    exact mul_le_mul_left (h2.trans le_self_add) _

end Magnetic.AffineBounds
