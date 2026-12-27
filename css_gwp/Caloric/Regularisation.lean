module

public import css_gwp.Caloric.MetricDefs
import css_gwp.Caloric.Regularisation.Tools
import css_gwp.Caloric.Regularisation.Fields
import css_gwp.Caloric.Regularisation.Gradient
import css_gwp.Caloric.Slices
import css_gwp.Caloric.SmoothExt
import css_gwp.Caloric.Energy
import css_gwp.Caloric.GradientSmoothing
import css_gwp.Caloric.GaussTension
import css_gwp.Caloric.GaussTension.Basic
import css_gwp.Caloric.GaussTension.Duhamel
import css_gwp.Caloric.GaussTension.Derivative
import css_gwp.Caloric.TraceMap.Tools
import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Magnetic.Covariant.Iterated

/-!
# Regularisation of finite-energy configurations by the covariant heat flow

* `flow_uniform_continuous`, `flow_tendsto_data`: the covariant heat flow is continuous in `𝔈` on
  `[0, S]` (paper, `prop:cts-s`);
* `exists_smooth_approx`: every `X ∈ 𝔈(S)` is a limit of its time slices (paper,
  `cor:smooth-data`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

open Heat

/-- The distances between two slices, and between a slice and the data, are bounded by quantities
which are small. -/
private theorem exists_small_bound {lam S : ℝ} (hlam : 0 < lam) {X : FEConfig} {A : HConn}
    {φ : HPlane → ℂ} (h : IsSmoothExt lam S X A φ) :
    ∃ (d : ℝ → ℝ → ℝ≥0∞) (d0 : ℝ → ℝ≥0∞), Small S d d0 ∧
      (∀ s₁ ∈ Ioc 0 S, ∀ s₂ ∈ Ioc 0 S, ∀ Y₁ Y₂, IsSlice A φ s₁ Y₁ → IsSlice A φ s₂ Y₂ →
        distE Y₁ Y₂ ≤ d s₁ s₂) ∧
      (∀ s ∈ Ioc 0 S, ∀ Y, IsSlice A φ s Y → distE Y X ≤ d0 s) := by
  obtain ⟨hS, -, hF, -, -⟩ := IsSmoothExt.basic hlam h
  obtain ⟨T, hST, hf⟩ := h.flow
  have hmem : ∀ s ∈ Ioc 0 S, s ∈ Ioo 0 T := fun s hs => ⟨hs.1, hs.2.trans_lt hST⟩
  have hsm := ((small_covD hS hST hf hF 0).add (small_covD hS hST hf hF 1)).add
    ((small_gauss hS hST hf hF).add
      ((small_dGauss hS hST hf hF 0).add (small_dGauss hS hST hf hF 1)))
  have hsm' := (hsm.add (((small_conn h 0).add (small_conn h 1)).add (small_dconn hlam h))).add
    (small_scalar hS hST hf hF)
  refine ⟨_, _, hsm', ?_, ?_⟩
  all_goals
    have hdG : ∀ s ∈ Ioc 0 S, ∀ (j : Fin 2) (x : Plane), dGauss A φ j (s, x) =
        ((fderiv ℝ (gaussField A φ) (s, x) (ex j) : ℝ) : ℂ) := by
      intro s hs j x
      have hz : ((s, x) : HPlane) ∈ slab T := mem_slab.2 (hmem s hs)
      have hd : DifferentiableAt ℝ (gaussField A φ) (s, x) :=
        ((contDiffOn_gaussField hf).contDiffAt ((isOpen_slab T).mem_nhds hz)).differentiableAt
          (by simp)
      have e : fderiv ℝ (gaussC A φ) (s, x) =
          Complex.ofRealCLM.comp (fderiv ℝ (gaussField A φ) (s, x)) :=
        (Complex.ofRealCLM.hasFDerivAt.comp (s, x) hd.hasFDerivAt).fderiv
      simp [dGauss, e]
  · intro s₁ h₁ s₂ h₂ Y₁ Y₂ hY₁ hY₂
    have edG : ∀ j : Fin 2, eLpNorm (fun x => Y₁.dG j x - Y₂.dG j x) 2 volume =
        eLpNorm (fun x : Plane => dGauss A φ j (s₁, x) - dGauss A φ j (s₂, x)) 2 volume := by
      intro j
      rw [← eLpNorm_ofReal_sub]
      simp only [hdG s₁ h₁, hdG s₂ h₂, hY₁.dG, hY₂.dG]
    have hφ : normL2Linf (fun x => Y₁.φ x - Y₂.φ x) ≤
        eLpNorm (fun x : Plane => φ (s₁, x) - φ (s₂, x)) 2 volume := by
      refine (normL2Linf_le_add _ 0).trans (le_of_eq ?_)
      simp [hY₁.scalar, hY₂.scalar]
    unfold distE distDφ distG distA
    simp only [Fin.sum_univ_two (f := fun j => eLpNorm (fun x => Y₁.Dφ j x - Y₂.Dφ j x) 2 volume),
      Fin.sum_univ_two (f := fun k => eLpNorm (fun x => Y₁.a k x - Y₂.a k x) 4 volume), edG]
    refine add_le_add (le_of_eq ?_) hφ
    simp only [hY₁.Dφ, hY₂.Dφ, hY₁.G_eq, hY₂.G_eq, hY₁.a, hY₂.a, hY₁.da, hY₂.da,
      Fin.sum_univ_two]
  · intro s hs Y hY
    have edG : ∀ j : Fin 2, eLpNorm (fun x => Y.dG j x - X.dG j x) 2 volume =
        eLpNorm (fun x : Plane => dGauss A φ j (s, x) - (X.dG j x : ℂ)) 2 volume := by
      intro j
      rw [← eLpNorm_ofReal_sub]
      simp only [hdG s hs, hY.dG]
    have hφ : normL2Linf (fun x => Y.φ x - X.φ x) ≤
        eLpNorm (fun x : Plane => φ (s, x) - X.φ x) 2 volume := by
      refine (normL2Linf_le_add _ 0).trans (le_of_eq ?_)
      simp [hY.scalar]
    unfold distE distDφ distG distA
    simp only [Fin.sum_univ_two (f := fun j => eLpNorm (fun x => Y.Dφ j x - X.Dφ j x) 2 volume),
      Fin.sum_univ_two (f := fun k => eLpNorm (fun x => Y.a k x - X.a k x) 4 volume), edG]
    refine add_le_add (le_of_eq ?_) hφ
    simp only [hY.Dφ, hY.G_eq, hY.a, hY.da, Fin.sum_univ_two]

/-- Continuity of the covariant heat flow in `𝔈`, uniformly on `(0, S]` (paper,
`prop:cts-s`). -/
theorem flow_uniform_continuous {lam S : ℝ} (hlam : 0 < lam) {X : FEConfig} {A : HConn}
    {φ : HPlane → ℂ} (h : IsSmoothExt lam S X A φ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s₁ ∈ Ioc 0 S, ∀ s₂ ∈ Ioc 0 S, |s₁ - s₂| < δ → ∀ Y₁ Y₂, IsSlice A φ s₁ Y₁ →
      IsSlice A φ s₂ Y₂ → distE Y₁ Y₂ ≤ ε := by
  obtain ⟨d, d0, hsm, h1, -⟩ := exists_small_bound hlam h
  obtain ⟨δ, hδ, ha, -⟩ := hsm ε hε
  exact ⟨δ, hδ, fun s₁ hs₁ s₂ hs₂ hd Y₁ Y₂ hY₁ hY₂ =>
    (h1 s₁ hs₁ s₂ hs₂ Y₁ Y₂ hY₁ hY₂).trans (ha s₁ hs₁ s₂ hs₂ hd)⟩

/-- Continuity of the covariant heat flow in `𝔈` at `s = 0` (paper, `prop:cts-s`). -/
theorem flow_tendsto_data {lam S : ℝ} (hlam : 0 < lam) {X : FEConfig} {A : HConn}
    {φ : HPlane → ℂ} (h : IsSmoothExt lam S X A φ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Ioc 0 S, s < δ → ∀ Y, IsSlice A φ s Y → distE Y X ≤ ε := by
  obtain ⟨d, d0, hsm, -, h2⟩ := exists_small_bound hlam h
  obtain ⟨δ, hδ, -, hb⟩ := hsm ε hε
  exact ⟨δ, hδ, fun s hs hd Y hY => (h2 s hs Y hY).trans (hb s hs hd)⟩

/-- `‖G(s)‖_∞ ≤ ‖Ḡ‖_∞ + o(1)` as `s → 0`. -/
private theorem exists_gauss_top_bound {S : ℝ} {X : FEConfig} {A : HConn} {φ : HPlane → ℂ}
    (hS : 0 < S) (h : IsCaloricFlow S X A φ)
    (hF : eLpNorm X.F 2 volume ≤ ENNReal.ofReal (S ^ (-(1 / 2) : ℝ))) :
    ∃ g : ℝ → ℝ≥0∞, ∫⁻ r in Ioo 0 S, g r ≠ ⊤ ∧ ∀ s ∈ Ioo 0 S,
      eLpNorm (fun x : Plane => gaussField A φ (s, x)) ⊤ volume ≤
        eLpNorm X.G ⊤ volume + ∫⁻ r in Ioo 0 s, g r := by
  obtain ⟨C, hC⟩ := covD_strichartz (p := ⊤) ENNReal.ofNat_lt_top
  set q := parNorm A (-((⊤ : ℝ≥0∞)⁻¹).toReal) 1 ⊤ φ with hq
  refine ⟨fun r => q r ^ 2 * ENNReal.ofReal r⁻¹, ?_, fun s hs => ?_⟩
  · have hqm : AEMeasurable q (volume.restrict (Ioo 0 S)) :=
      aemeasurable_parNorm h.ym.smooth h.smooth _ _ _
    have h1 : ∫⁻ r in Ioo 0 S, q r ^ 2 * ENNReal.ofReal r⁻¹ = scaleNorm (Ioo 0 S) 2 q ^ 2 := by
      rw [scaleNorm_two_eq hqm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [h1]
    exact ENNReal.pow_ne_top (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top X.dNorm_ne_top) (hC S X A φ hS h hF))
  have hs0 : 0 < s := hs.1
  have hGm : AEStronglyMeasurable (fun x : Plane => gaussField A φ (s, x)) volume :=
    (continuous_slice_of_continuousOn_slab (contDiffOn_gaussField h).continuousOn
      hs).aestronglyMeasurable
  rw [eLpNorm_exponent_top hGm]
  refine essSup_le_of_ae_le _ (Eventually.of_forall fun x => ?_)
  have hz : ((s, x) : HPlane) ∈ slab S := ⟨hs, mem_univ _⟩
  have key := gaussField_eq_duhamel hS h hF hz
  change _ = _ + duhamel (gaussSource A φ) (s, x) at key
  have h1 : ‖heat s (fun y => (X.G y : ℂ)) x‖ₑ ≤ eLpNorm X.G ⊤ volume := by
    refine (enorm_heat_le_eLpNorm hs0 (q := ⊤) le_top
      X.memLp_G_top.ofReal.aestronglyMeasurable x).trans ?_
    rw [eLpNorm_ofReal_fun]
    simp
  have h2 : ‖duhamel (gaussSource A φ) (s, x)‖ₑ ≤
      ∫⁻ r in Ioo 0 s, q r ^ 2 * ENNReal.ofReal r⁻¹ := by
    have h3 : ∀ r ∈ Ioo 0 s, ‖heat (s - r) (fun y => gaussSource A φ (r, y)) x‖ₑ ≤
        q r ^ 2 * ENNReal.ofReal r⁻¹ := fun r hr => by
      rw [hq]
      exact enorm_heat_gaussSource_le_parNorm_sq h ⟨hr.1, hr.2.trans hs.2⟩ hr.2 x
    exact (eNorm_integral_le_lintegral_eNorm _).trans (setLIntegral_mono' measurableSet_Ioo h3)
  change ‖gaussField A φ (s, x)‖ₑ ≤
    eLpNorm X.G ⊤ volume + ∫⁻ r in Ioo 0 s, q r ^ 2 * ENNReal.ofReal r⁻¹
  have : ‖gaussField A φ (s, x)‖ₑ = ‖((gaussField A φ (s, x) : ℝ) : ℂ)‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
  rw [this, key]
  exact (eNorm_add_le _ _).trans (add_le_add h1 h2)

/-- Approximation by smooth configurations in `𝔈(S)` (paper, `cor:smooth-data`). -/
theorem exists_smooth_approx {lam S : ℝ} (hlam : 0 < lam) {X : FEConfig} {A : HConn}
    {φ : HPlane → ℂ} (h : IsSmoothExt lam S X A φ) : ∃ (Y : ℕ → FEConfig) (s : ℕ → ℝ),
    (∀ n, s n ∈ Ioc 0 S) ∧ Tendsto s atTop (𝓝 0) ∧ (∀ n, IsSlice A φ (s n) (Y n)) ∧
    (∀ n, MemE (1 / 2) lam S (Y n)) ∧
    limsup (fun n => eLpNorm (Y n).G ⊤ volume) atTop ≤ eLpNorm X.G ⊤ volume ∧
    Tendsto (fun n => distE (Y n) X) atTop (𝓝 0) ∧
    (X.IsCoulomb → ∀ n, (Y n).IsCoulomb) := by
  obtain ⟨hS, -, hF, -, -⟩ := IsSmoothExt.basic hlam h
  obtain ⟨T, hST, hf⟩ := h.flow
  set s : ℕ → ℝ := fun n => S / (n + 2) with hs
  have hsS : ∀ n, s n ∈ Ioo 0 S := fun n => by
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    refine ⟨div_pos hS (by positivity), ?_⟩
    exact (div_lt_iff₀ (by positivity)).2 (by nlinarith)
  have hsI : ∀ n, s n ∈ Ioc 0 S := fun n => ⟨(hsS n).1, (hsS n).2.le⟩
  have hs0 : Tendsto s atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  choose Y hY using fun n => exists_isSlice hlam h (hsI n)
  set d : ℕ → ℝ≥0∞ := fun n => distE (Y n) X with hd
  have hd0 : Tendsto d atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨δ, hδ, h1⟩ := flow_tendsto_data hlam h hε
    filter_upwards [hs0.eventually_lt_const hδ] with n hn
    exact h1 (s n) (hsI n) hn (Y n) (hY n)
  -- the components of the distance
  have hDφ : ∀ n j, eLpNorm (fun x => (Y n).Dφ j x - X.Dφ j x) 2 volume ≤ d n := fun n j =>
    (Finset.single_le_sum (f := fun j => eLpNorm (fun x => (Y n).Dφ j x - X.Dφ j x) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ j)).trans
      (le_self_add.trans (le_self_add.trans le_self_add))
  have hdistG : ∀ n, distG (Y n) X ≤ d n := fun n =>
    le_add_self.trans (le_self_add.trans le_self_add)
  have hdistA : ∀ n, distA (Y n) X ≤ d n := fun n => le_add_self.trans le_self_add
  have hbound : ∀ (f f0 : Plane → ℝ), MemLp f 2 volume → MemLp f0 2 volume → ∀ c : ℝ≥0∞,
      eLpNorm (fun x => f x - f0 x) 2 volume ≤ c → eLpNorm f 2 volume ≤ eLpNorm f0 2 volume + c := by
    intro f f0 _ h0 c hc
    have e : f = f0 + fun x => f x - f0 x := by
      funext x
      simp
    conv_lhs => rw [e]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl hc)
  have hu : ∀ a c : ℝ≥0∞, c ≠ ⊤ → Tendsto (fun n => a + c * d n) atTop (𝓝 a) := fun a c hc => by
    have := ENNReal.Tendsto.const_mul (a := c) hd0 (Or.inr hc)
    simpa using tendsto_const_nhds.add this
  have hu1 : ∀ a : ℝ≥0∞, Tendsto (fun n => a + d n) atTop (𝓝 a) := fun a => by
    simpa using hu a 1 ENNReal.one_ne_top
  -- membership in `𝔈(S)`
  have hmemE : ∀ᶠ n in atTop, MemE (1 / 2) lam S (Y n) := by
    set ch : FEConfig → Plane → ℝ := fun Z x => 1 - ‖Z.φ x‖ ^ 2 with hch
    have hF' : ∀ n, eLpNorm (Y n).F 2 volume ≤ eLpNorm X.F 2 volume + d n := fun n =>
      hbound _ _ (Y n).memLp_F_two X.memLp_F_two _ ((eLpNorm_F_sub_le (Y n) X).trans (hdistA n))
    have hch' : ∀ n, eLpNorm (ch (Y n)) 2 volume ≤ eLpNorm (ch X) 2 volume + 4 * d n := by
      intro n
      refine hbound _ _ (Y n).memLp_charge X.memLp_charge _ ?_
      have e : (fun x => ch (Y n) x - ch X x) =
          (2 : ℝ) • ((fun x => (Y n).G x - X.G x) + fun x => (Y n).F x - X.F x) := by
        funext x
        simp only [hch, FEConfig.G, gaussTension, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        ring
      rw [e, eLpNorm_const_smul]
      have h2 : ‖(2 : ℝ)‖ₑ = 2 := by
        rw [← ofReal_norm]
        simp
      rw [h2, show (4 : ℝ≥0∞) * d n = 2 * (d n + d n) by ring]
      refine mul_le_mul_right ((eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)) _
      · exact le_self_add.trans (hdistG n)
      · exact (eLpNorm_F_sub_le (Y n) X).trans (hdistA n)
    set M : ℕ → ℝ≥0∞ := fun n => 1 + (∑ j, (eLpNorm (X.Dφ j) 2 volume + d n) ^ 2 +
      (eLpNorm X.F 2 volume + d n) ^ 2 + ENNReal.ofReal (lam / 4) *
        (eLpNorm (ch X) 2 volume + 4 * d n) ^ 2) / 2 +
      ∑ j, (eLpNorm (X.dG j) 2 volume + d n) ^ 2 with hM
    have hMlim : Tendsto M atTop (𝓝 (1 + X.higgsEnergy lam +
        ∑ j, eLpNorm (X.dG j) 2 volume ^ 2)) := by
      have hpow : ∀ a : ℝ≥0∞, Tendsto (fun n => (a + d n) ^ 2) atTop (𝓝 (a ^ 2)) := fun a =>
        ENNReal.Tendsto.pow (hu1 a)
      have hch2 : Tendsto (fun n => (eLpNorm (ch X) 2 volume + 4 * d n) ^ 2) atTop
          (𝓝 (eLpNorm (ch X) 2 volume ^ 2)) :=
        ENNReal.Tendsto.pow (hu _ 4 ENNReal.ofNat_ne_top)
      refine (tendsto_const_nhds.add (ENNReal.Tendsto.div_const
        (((tendsto_finsetSum _ fun j _ => hpow _).add (hpow _)).add
          (ENNReal.Tendsto.const_mul hch2 (Or.inr ENNReal.ofReal_ne_top)))
        (Or.inr two_ne_zero))).add (tendsto_finsetSum _ fun j _ => hpow _)
    have hlt := hMlim.eventually_lt_const h.mem
    filter_upwards [hlt] with n hn
    refine lt_of_le_of_lt ?_ hn
    have hsq : ∀ {a b : ℝ≥0∞}, a ≤ b → a ^ 2 ≤ b ^ 2 := fun hab => pow_le_pow_left' hab 2
    unfold FEConfig.higgsEnergy
    refine add_le_add (add_le_add le_rfl (ENNReal.div_le_div_right
      (add_le_add (add_le_add (Finset.sum_le_sum fun j _ => hsq ?_) (hsq (hF' n)))
        (mul_le_mul_right (hsq (hch' n)) _)) _)) (Finset.sum_le_sum fun j _ => hsq ?_)
    · have e : (Y n).Dφ j = X.Dφ j + fun x => (Y n).Dφ j x - X.Dφ j x := by
        funext x
        simp
      conv_lhs => rw [e]
      exact (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl (hDφ n j))
    · refine hbound _ _ ((Y n).memLp_dG j) (X.memLp_dG j) _ ?_
      exact (Finset.single_le_sum (f := fun j =>
        eLpNorm (fun x => (Y n).dG j x - X.dG j x) 2 volume) (fun _ _ => zero_le)
        (Finset.mem_univ j)).trans (le_add_self.trans (hdistG n))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hmemE
  have hshift : Tendsto (fun n : ℕ => n + N) atTop atTop := tendsto_add_atTop_nat N
  refine ⟨fun n => Y (n + N), fun n => s (n + N), fun n => hsI _, hs0.comp hshift,
    fun n => hY _, fun n => hN _ (Nat.le_add_left _ _), ?_, hd0.comp hshift, fun hC n => ?_⟩
  · have hS' := hf.mono hST.le
    obtain ⟨g, hg, hb⟩ := exists_gauss_top_bound hS hS' hF
    have hI : Tendsto (fun n => ∫⁻ r in Ioo 0 (s (n + N)), g r) atTop (𝓝 0) := by
      rw [ENNReal.tendsto_nhds_zero]
      intro ε hε
      obtain ⟨δ, hδ, h1⟩ := exists_setLIntegral_Ioo_le hg hε
      filter_upwards [(hs0.comp hshift).eventually_lt_const hδ] with n hn
      exact h1 0 _ le_rfl (hsS _).2.le (by rwa [sub_zero])
    have hlim : Tendsto (fun n => eLpNorm X.G ⊤ volume + ∫⁻ r in Ioo 0 (s (n + N)), g r) atTop
        (𝓝 (eLpNorm X.G ⊤ volume)) := by
      simpa using tendsto_const_nhds.add hI
    refine (limsup_le_limsup (Eventually.of_forall fun n => ?_)).trans_eq hlim.limsup_eq
    change eLpNorm (Y (n + N)).G ⊤ volume ≤ _
    rw [(hY (n + N)).G_eq]
    exact hb _ (hsS _)
  · have h1 := div_conn_slice hf (s := s (n + N)) ⟨(hsS _).1, (hsS _).2.trans hST⟩
    unfold FEConfig.IsCoulomb at hC ⊢
    filter_upwards [h1, hC] with x h1 hC
    rw [(hY (n + N)).da, (hY (n + N)).da]
    exact h1.trans hC

end Magnetic
