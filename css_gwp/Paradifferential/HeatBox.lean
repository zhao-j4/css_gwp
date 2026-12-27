module

public import css_gwp.Paradifferential.HeatBox.Operator

/-!
# The heat equation on the box `[0, S] × [0, T] × ℝ²`

The equation `∂_s w = Δw + f`, `w(0) = 0`, with the time `t` as a parameter, has a solution in
`C^∞([0, S] × [0, T]; H^∞)` (`exists_heat_box`, and `exists_heat_box_real` for real fields), and
solutions of `∂_s w = Δw + ∂^k p_k + q`, `w(0) = 0`, satisfy an energy estimate without loss of
derivatives (`heat_box_energy`).

* `css_gwp.Paradifferential.HeatBox.Energy`: the energy estimate for paths in heat-time.
* `css_gwp.Paradifferential.HeatBox.Solve`: solutions for fixed `t`, and Taylor estimates.
* `css_gwp.Paradifferential.HeatBox.Slices`: the box and its slices.
* `css_gwp.Paradifferential.HeatBox.Operator`: the solution operator and its derivatives.
-/

open MeasureTheory Set Filter Topology Magnetic.LinEvo
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic

namespace HeatBox

variable {T S : ℝ}

/-! ### Smoothness -/

/-- The family of functions built from the solutions, closed under `∂_s`, `∂_t`, `∂_j`. -/
inductive Fam (T S : ℝ) : (DSpace → ℂ) → Prop
  | sol (J : List (Fin 2)) (g : DSpace → ℂ) (hg : HinfBox T S g) : Fam T S (DJ S J g)
  | src (g : DSpace → ℂ) (hg : HinfBox T S g) : Fam T S g
  | add (g h : DSpace → ℂ) : Fam T S g → Fam T S h → Fam T S fun z => g z + h z

/-- The members of the family are continuous. -/
lemma continuousOn_fam (hT : 0 < T) (hS : 0 < S) {g : DSpace → ℂ} (hg : Fam T S g) :
    ContinuousOn g (dboxClosed T S) := by
  induction hg with
  | sol J g hg => exact continuousOn_DJ hT hS hg J
  | src g hg => exact hg.1.continuousOn
  | add g h _ _ hg hh => exact hg.add hh

/-- The members of the family are bounded in `L²`, uniformly. -/
lemma bound_fam (hT : 0 < T) (hS : 0 < S) {g : DSpace → ℂ} (hg : Fam T S g) :
    ∃ M : ℝ≥0, ∀ s ∈ Ioo 0 S, ∀ t ∈ Ioo 0 T,
      eLpNorm (fun x : Plane => g (s, (t, x))) 2 volume ≤ M := by
  induction hg with
  | sol J g hg =>
    obtain ⟨M, -, hM⟩ := exists_bound hT hS hg J
    refine ⟨(√(Real.exp S * S) * M).toNNReal, fun s hs t ht => ?_⟩
    have hs' := Ioo_subset_Icc_self hs
    have ht' := Ioo_subset_Icc_self ht
    have h := isSol_sol hT hS hg ht'
    have h1 := h.nrm_le hS J (M := M) (fun r hr => hM r hr t ht') s hs'
    rw [iterD_slice_eq_iterSD] at h1
    have hm : MemLp (fun x => DJ S J g (s, (t, x))) 2 volume :=
      hinf_memLp ((h.path.iterSD hS J).slice hS s hs')
    change _ ≤ ENNReal.ofReal (√(Real.exp S * S) * M)
    rw [← ENNReal.ofReal_toReal hm.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal h1
  | src g hg =>
    obtain ⟨M, hM⟩ := (hg.slice hT hS).2 []
    exact ⟨M, fun s hs t ht => hM s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht)⟩
  | add g h _ _ hg hh =>
    obtain ⟨M, hM⟩ := hg
    obtain ⟨N, hN⟩ := hh
    refine ⟨M + N, fun s hs t ht => ?_⟩
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    rw [ENNReal.coe_add]
    exact add_le_add (hM s hs t ht) (hN s hs t ht)

/-- The family is closed under `∂_j`. -/
lemma fam_dx (hT : 0 < T) (hS : 0 < S) {g : DSpace → ℂ} (hg : Fam T S g) (j : Fin 2) :
    ∃ g', Fam T S g' ∧ ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, ∀ x : Plane,
      HasDerivAt (fun r : ℝ => g (s, (t, x + r • e j))) (g' (s, (t, x))) 0 := by
  have line : ∀ (u : Plane → ℂ), ContDiff ℝ ∞ u → ∀ x : Plane,
      HasDerivAt (fun r : ℝ => u (x + r • e j)) (fderiv ℝ u x (e j)) 0 := by
    intro u hu x
    have h1 : HasDerivAt (fun r : ℝ => x + r • e j) (e j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e j)).const_add x
    have h2 := (hu.differentiable (by simp) (x + (0 : ℝ) • e j)).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) h1
    simp only [zero_smul, add_zero] at h2
    exact h2
  induction hg with
  | sol J g hg =>
    refine ⟨_, .sol (j :: J) g hg, fun s hs t ht x => ?_⟩
    have h := (isSol_sol hT hS hg ht).path.slice hS s hs
    have e1 := iterD_slice_eq_iterSD J (sol S g t) s
    have e2 := congrFun (iterD_slice_eq_iterSD (j :: J) (sol S g t) s) x
    have h2 := line _ (contDiff_iterD h.1 J) x
    change HasDerivAt _ (iterD e (j :: J) (fun y => sol S g t (s, y)) x) 0 at h2
    rw [e2, e1] at h2
    exact h2
  | src g hg =>
    refine ⟨_, .src _ (hg.dBox hT hS (some (some j))), fun s hs t ht x => ?_⟩
    rw [dBox_x hT hg.1 hs ht]
    exact line _ (contDiff_box_slice hg.1 hs ht) x
  | add g h _ _ hg hh =>
    obtain ⟨g', hg', dg⟩ := hg
    obtain ⟨h', hh', dh⟩ := hh
    exact ⟨_, .add _ _ hg' hh', fun s hs t ht x => (dg s hs t ht x).add (dh s hs t ht x)⟩

/-- The family is closed under `∂_t`. -/
lemma fam_dt (hT : 0 < T) (hS : 0 < S) {g : DSpace → ℂ} (hg : Fam T S g) :
    ∃ g', Fam T S g' ∧ ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, ∀ x : Plane,
      HasDerivWithinAt (fun r : ℝ => g (s, (r, x))) (g' (s, (t, x))) (Icc 0 T) t := by
  induction hg with
  | sol J g hg =>
    exact ⟨_, .sol J _ (hg.dBox hT hS (some none)), fun s hs t ht x =>
      hasDerivWithinAt_DJ_t hT hS hg J hs ht x⟩
  | src g hg =>
    refine ⟨_, .src _ (hg.dBox hT hS (some none)), fun s hs t ht x => ?_⟩
    have h := hg.slice_s hT hS hs
    rw [dBox_t (z := (t, x)) hT hg.1 hs ⟨ht, mem_univ x⟩ h.1]
    exact h.hasDerivWithinAt_time hT ht x
  | add g h _ _ hg hh =>
    obtain ⟨g', hg', dg⟩ := hg
    obtain ⟨h', hh', dh⟩ := hh
    exact ⟨_, .add _ _ hg' hh', fun s hs t ht x => (dg s hs t ht x).add (dh s hs t ht x)⟩

/-- The family is closed under `∂_s`. -/
lemma fam_ds (hT : 0 < T) (hS : 0 < S) {g : DSpace → ℂ} (hg : Fam T S g) :
    ∃ g', Fam T S g' ∧ ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, ∀ x : Plane,
      HasDerivWithinAt (fun r : ℝ => g (r, (t, x))) (g' (s, (t, x))) (Icc 0 S) s := by
  induction hg with
  | sol J g hg =>
    exact ⟨_, .add _ _ (.add _ _ (.sol (J ++ [0, 0]) g hg) (.sol (J ++ [1, 1]) g hg))
      (.src _ (hinfBox_DB hT hS hg J)), fun s hs t ht x =>
      hasDerivWithinAt_DJ_s hT hS hg J hs ht x⟩
  | src g hg =>
    refine ⟨_, .src _ (hg.dBox hT hS none), fun s hs t ht x => ?_⟩
    have h := hg.slice_t hT hS ht
    rw [dBox_s (z := (s, x)) hS hg.1 ht ⟨hs, mem_univ x⟩ h.1]
    exact h.hasDerivWithinAt_time hS hs x
  | add g h _ _ hg hh =>
    obtain ⟨g', hg', dg⟩ := hg
    obtain ⟨h', hh', dh⟩ := hh
    exact ⟨_, .add _ _ hg' hh', fun s hs t ht x => (dg s hs t ht x).add (dh s hs t ht x)⟩

/-- The solution belongs to `C^∞([0, S] × [0, T]; H^∞)`. -/
lemma hinfBox_Hop (hT : 0 < T) (hS : 0 < S) (hf : HinfBox T S f) : HinfBox T S (Hop S f) :=
  hinfBox_of_family hT hS {g | Fam T S g} (fun _ hg => continuousOn_fam hT hS hg)
    (fun _ hg => bound_fam hT hS hg) (fun _ hg j => fam_dx hT hS hg j)
    (fun _ hg => fam_dt hT hS hg) (fun _ hg => fam_ds hT hS hg) _ (Fam.sol [] f hf)

end HeatBox

open HeatBox

/-- **The heat equation on the box**: for `f ∈ C^∞([0, S] × [0, T]; H^∞)` the equation
`∂_s w = Δw + f`, `w(0) = 0`, in which the time `t` is a parameter, has a solution in the same
class. -/
theorem exists_heat_box {T S : ℝ} (hT : 0 < T) (hS : 0 < S) {f : DSpace → ℂ}
    (hf : HinfBox T S f) : ∃ w : DSpace → ℂ, HinfBox T S w ∧
      (∀ y ∈ Icc 0 T ×ˢ (univ : Set Plane), w (0, y) = 0) ∧
      ∀ z ∈ dbox T S, fderiv ℝ w z ds = lap dx w z + f z := by
  have hw := hinfBox_Hop hT hS hf
  refine ⟨Hop S f, hw, fun y hy => (isSol_sol hT hS hf hy.1).zero y.2, ?_⟩
  rintro ⟨s, t, x⟩ hz
  have hs : s ∈ Ioo 0 S := hz.1
  have ht : t ∈ Icc 0 T := Ioo_subset_Icc_self hz.2.1
  have h := isSol_sol hT hS hf ht
  have hxs : (s, x) ∈ Icc 0 S ×ˢ (univ : Set Plane) := ⟨Ioo_subset_Icc_self hs, mem_univ x⟩
  have e1 : fderiv ℝ (Hop S f) (s, (t, x)) ds = tderiv S (sol S f t) (s, x) :=
    (dBox_eq none hz).symm.trans (dBox_s (z := (s, x)) hS hw.1 ht hxs h.path.1)
  rw [e1, lap_dx_eq hT hS hw.1 hz]
  exact congrFun (h.tderiv_eq_slice hS hs) x

/-- The real version of `exists_heat_box`. -/
theorem exists_heat_box_real {T S : ℝ} (hT : 0 < T) (hS : 0 < S) {f : DSpace → ℝ}
    (hf : HinfBox T S f) : ∃ w : DSpace → ℝ, HinfBox T S w ∧
      (∀ y ∈ Icc 0 T ×ˢ (univ : Set Plane), w (0, y) = 0) ∧
      ∀ z ∈ dbox T S, fderiv ℝ w z ds = lap dx w z + f z := by
  obtain ⟨w, hw, h0, heq⟩ := exists_heat_box hT hS (hf.clm Complex.ofRealCLM)
  refine ⟨fun z => (w z).re, hw.clm Complex.reCLM, fun y hy => by simp [h0 y hy], fun z hz => ?_⟩
  have hO := isOpen_dbox T S
  have hre : ∀ (g : DSpace → ℂ), ContDiffOn ℝ ∞ g (dbox T S) → ∀ y ∈ dbox T S, ∀ v,
      fderiv ℝ (fun u => (g u).re) y v = (fderiv ℝ g y v).re := by
    intro g hg y hy v
    have h1 := Complex.reCLM.hasFDerivAt.comp y
      ((hg.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    rw [show (fun u => (g u).re) = Complex.reCLM ∘ g from rfl, h1.fderiv]
    rfl
  have hw' : ContDiffOn ℝ ∞ w (dbox T S) := hw.1.mono (dbox_subset_closed T S)
  have hl : lap dx (fun u => (w u).re) z = (lap dx w z).re := by
    unfold lap
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (fun y => fderiv ℝ (fun u => (w u).re) y (dx j)) =ᶠ[𝓝 z]
        fun y => (fderiv ℝ w y (dx j)).re := by
      filter_upwards [hO.mem_nhds hz] with y hy using hre w hw' y hy _
    have hd : ContDiffOn ℝ ∞ (fun y => fderiv ℝ w y (dx j)) (dbox T S) :=
      (hw'.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply contDiffOn_const
    rw [h1.fderiv_eq]
    exact hre _ hd z hz _
  rw [hre w hw' z hz, hl, heq z hz]
  simp

/-- **The energy estimate** on the box: if `∂_s w = Δw + ∂^k p_k + q` and `w(0) = 0`, then
`‖w(s, t)‖₂² ≤ C ∫_0^s (∑_k ‖p_k(r, t)‖₂² + ‖q(r, t)‖₂²) dr`, with `C` depending only on `S`;
no derivative of `p` or `q` is lost. -/
theorem heat_box_energy {T S : ℝ} (hT : 0 < T) (hS : 0 < S) : ∃ C : ℝ≥0,
    ∀ (w q : DSpace → ℂ) (p : Fin 2 → DSpace → ℂ), HinfBox T S w → HinfBox T S q →
      (∀ k, HinfBox T S (p k)) → (∀ y ∈ Icc 0 T ×ˢ (univ : Set Plane), w (0, y) = 0) →
      (∀ z ∈ dbox T S,
        fderiv ℝ w z ds = lap dx w z + (∑ k, fderiv ℝ (p k) z (dx k)) + q z) →
      ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, eLpNorm (fun x : Plane => w (s, (t, x))) 2 volume ^ 2 ≤
        C * ∫⁻ r in Ioo 0 s, (∑ k, eLpNorm (fun x : Plane => p k (r, (t, x))) 2 volume ^ 2 +
          eLpNorm (fun x : Plane => q (r, (t, x))) 2 volume ^ 2) := by
  refine ⟨(Real.exp S).toNNReal, fun w q p hw hq hp h0 heq s hs t ht => ?_⟩
  -- the equation holds up to the boundary
  have hE : EqOn (dBox T S none w) (fun z =>
      (∑ j, dBox T S (some (some j)) (dBox T S (some (some j)) w) z)
        + (∑ k, dBox T S (some (some k)) (p k) z) + q z) (dboxClosed T S) := by
    have hopen : EqOn (dBox T S none w) (fun z =>
        (∑ j, dBox T S (some (some j)) (dBox T S (some (some j)) w) z)
          + (∑ k, dBox T S (some (some k)) (p k) z) + q z) (dbox T S) := by
      intro z hz
      have hl : lap dx w z =
          ∑ j, dBox T S (some (some j)) (dBox T S (some (some j)) w) z := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : (fun y => fderiv ℝ w y (dx j)) =ᶠ[𝓝 z] dBox T S (some (some j)) w := by
          filter_upwards [(isOpen_dbox T S).mem_nhds hz] with y hy
          exact (dBox_eq (some (some j)) hy).symm
        rw [h1.fderiv_eq]
        exact (dBox_eq (some (some j)) hz).symm
      have hpk : ∀ k, fderiv ℝ (p k) z (dx k) = dBox T S (some (some k)) (p k) z := fun k =>
        (dBox_eq (some (some k)) hz).symm
      refine (dBox_eq none hz).trans ((heq z hz).trans ?_)
      simp only [hl, hpk]
    refine hopen.of_subset_closure (contDiffOn_dBox hT hS hw.1 _).continuousOn ?_
      (dbox_subset_closed T S) (subset_closure_box hT hS)
    exact ((continuousOn_finsetSum _ fun j _ =>
      (contDiffOn_dBox hT hS (contDiffOn_dBox hT hS hw.1 _) _).continuousOn).add
        (continuousOn_finsetSum _ fun k _ =>
          (contDiffOn_dBox hT hS (hp k).1 _).continuousOn)).add hq.1.continuousOn
  -- the slice at time `t`
  have hv := hw.slice_t hT hS ht
  have hqv := hq.slice_t hT hS ht
  have hpv := fun k => (hp k).slice_t hT hS ht
  have henergy := path_energy (p := fun k z => p k (z.1, (t, z.2))) hS hv hqv hpv
    (fun x => h0 (t, x) ⟨ht, mem_univ x⟩) (by
      rintro ⟨r, x⟩ hz
      have hr : r ∈ Ioo 0 S := hz.1
      have hr' := Ioo_subset_Icc_self hr
      have hmem : (r, (t, x)) ∈ dboxClosed T S := ⟨hr', ht, mem_univ x⟩
      have e1 := (dBox_s (z := (r, x)) hS hw.1 ht ⟨hr', mem_univ x⟩ hv.1).symm
      rw [← tderiv_eq hv.1 (r, x) hz, e1, hE hmem,
        lap_slice (hv.1.mono (slab_subset_closed _)) hr]
      dsimp only
      rw [Fin.sum_univ_two,
        Fin.sum_univ_two, Fin.sum_univ_two]
      have a : ∀ j : Fin 2, dBox T S (some (some j)) (dBox T S (some (some j)) w) (r, (t, x))
          = pd j (pd j fun y => w (r, (t, y))) x := fun j => by
        have h2 : (fun y => dBox T S (some (some j)) w (r, (t, y)))
            = pd j fun y => w (r, (t, y)) := funext fun y => dBox_x hT hw.1 hr' ht j y
        rw [dBox_x hT (contDiffOn_dBox hT hS hw.1 _) hr' ht, h2]
        rfl
      have b : ∀ k : Fin 2, dBox T S (some (some k)) (p k) (r, (t, x))
          = fderiv ℝ (fun z : HPlane => p k (z.1, (t, z.2))) (r, x) (ex k) := fun k => by
        rw [dBox_x hT (hp k).1 hr' ht]
        exact fderiv_slice (f := fun z : HPlane => p k (z.1, (t, z.2))) (s := r) (x := x)
          ((((hpv k).1.mono (slab_subset_closed _)).contDiffAt
            ((isOpen_slab_path S).mem_nhds hz)).differentiableAt (by simp)) (e k)
      rw [a, a, b, b]) s hs
  -- conversion to extended norms
  have hsub : Icc 0 s ⊆ Icc 0 S := Icc_subset_Icc le_rfl hs.2
  set g := src (fun k z => p k (z.1, (t, z.2))) (fun z => q (z.1, (t, z.2))) with hg
  have hgc : ContinuousOn g (Icc 0 S) := continuousOn_src hS hpv hqv
  have hnorm : ∀ {u : Plane → ℂ}, MemLp u 2 volume →
      eLpNorm u 2 volume ^ 2 = ENNReal.ofReal (nrm u ^ 2) := fun hu => by
    rw [ENNReal.ofReal_pow (nrm_nonneg _), nrm, ENNReal.ofReal_toReal hu.eLpNorm_ne_top]
  have hRHS : ∫⁻ r in Ioo 0 s, (∑ k, eLpNorm (fun x : Plane => p k (r, (t, x))) 2 volume ^ 2 +
        eLpNorm (fun x : Plane => q (r, (t, x))) 2 volume ^ 2)
      = ENNReal.ofReal (∫ r in (0 : ℝ)..s, g r) := by
    rw [intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal
        ((hgc.mono hsub).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (Eventually.of_forall fun r => src_nonneg _ _ r)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hr' : r ∈ Icc 0 S := hsub (Ioo_subset_Icc_self hr)
    have m : ∀ k, MemLp (fun x => p k (r, (t, x))) 2 volume := fun k =>
      hinf_memLp ((hpv k).slice hS r hr')
    have mq : MemLp (fun x => q (r, (t, x))) 2 volume := hinf_memLp (hqv.slice hS r hr')
    rw [Fin.sum_univ_two, hnorm (m 0), hnorm (m 1), hnorm mq, hg, src,
      ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _),
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  rw [hRHS, hnorm (hinf_memLp (hv.slice hS s hs)),
    show ((Real.exp S).toNNReal : ℝ≥0∞) = ENNReal.ofReal (Real.exp S) from rfl,
    ← ENNReal.ofReal_mul (Real.exp_pos S).le]
  exact ENNReal.ofReal_le_ofReal henergy

end Magnetic
