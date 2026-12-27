module

public import css_gwp.Magnetic.LinearDefs
import css_gwp.Magnetic.LpTheory.HeatEnergy
import css_gwp.Magnetic.Heat.HeatBounds
import css_gwp.Magnetic.Parabolic.MaxPrincipleKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The bilinear heat embedding in `L^p × L^q`

`∫₀^∞ ∫ |∂_j e^{tΔ} f| |∂_k e^{tΔ} g| dx dt ≤ K ‖f‖_p ‖g‖_q` for `1/p + 1/q = 1`, proved with the
Bellman function of `css_gwp.Magnetic.LpTheory.Bellman` and the energy inequality of
`css_gwp.Magnetic.LpTheory.HeatEnergy`, after removing the cutoff and scaling.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Magnetic

open Magnetic.Heat

/-! ### The normalised estimate -/

private lemma bM_zero (p q a b : ℝ) : bM p q 0 a b = |a| ^ p + |b| ^ q := by
  have h : ∀ r c : ℝ, bU r 0 c = |c| ^ r := by
    intro r c
    rw [bU, zero_pow two_ne_zero, add_zero, ← sq_abs, ← Real.rpow_natCast_mul (abs_nonneg c)]
    congr 1
    push_cast
    ring
  rw [bM, h, h]

/-- `∫ |e^{tΔ} f|^r ≤ 1` if `‖f‖_r ≤ 1`. -/
private lemma integral_heat_rpow_le {r : ℝ} (hr : 1 ≤ r) {f : Plane → ℝ}
    (hf : MemLp f (ENNReal.ofReal r) volume) (h1 : eLpNorm f (ENNReal.ofReal r) volume ≤ 1) {t : ℝ}
    (ht : 0 < t) :
    Integrable (fun x => |heat t f x| ^ r) ∧ ∫ x, |heat t f x| ^ r ≤ 1 := by
  have hr0 : 0 < r := by linarith
  have hr1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.2 hr
  have hne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr0).ne'
  have hm := memLp_heat ht hr1 le_rfl hf
  have hi := hm.integrable_norm_rpow hne ENNReal.ofReal_ne_top
  have he := hm.eLpNorm_eq_integral_rpow_norm hne ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr0.le] at hi he
  simp only [Real.norm_eq_abs] at hi he
  refine ⟨hi, ?_⟩
  have h2 : eLpNorm (heat t f) (ENNReal.ofReal r) volume ≤ 1 :=
    (eLpNorm_heat_le_self hf.aestronglyMeasurable ht hr1).trans h1
  rw [he, ENNReal.ofReal_le_one] at h2
  have h0 : 0 ≤ ∫ x, |heat t f x| ^ r :=
    integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  by_contra h
  exact absurd h2 (not_le.2 (Real.one_lt_rpow (not_le.1 h) (inv_pos.2 hr0)))

private lemma normalised_le {p q : ℝ} (hpq : p.HolderConjugate q) (hp : 2 ≤ p) {f g : Plane → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume) (hg : MemLp g (ENNReal.ofReal q) volume)
    (hf1 : eLpNorm f (ENNReal.ofReal p) volume ≤ 1)
    (hg1 : eLpNorm g (ENNReal.ofReal q) volume ≤ 1) (j k : Fin 2) :
    ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x,
        ‖fderiv ℝ (heat t f) x (e j)‖ₑ * ‖fderiv ℝ (heat t g) x (e k)‖ₑ ≤
      ENNReal.ofReal (bellmanK p q + 1) := by
  set K := bellmanK p q with hKdef
  have hK : 0 ≤ K := bellmanK_nonneg hp hpq.symm.lt
  have hfa : HeatAdm f := heatAdm_of_memLp (ENNReal.one_le_ofReal.2 hpq.lt.le) hf
  have hga : HeatAdm g := heatAdm_of_memLp (ENNReal.one_le_ofReal.2 hpq.symm.lt.le) hg
  have Ju := heatJet_heat hfa
  have Jv := heatJet_heat hga
  set du : Fin 2 → ℝ → Plane → ℝ := fun i t => heatOp (kernDx i 1) f t with hdu
  set dv : Fin 2 → ℝ → Plane → ℝ := fun i t => heatOp (kernDx i 1) g t with hdv
  set P : ℝ → Plane → ℝ := fun t x => |du j t x * dv k t x| with hP
  have cP : ContinuousOn (fun z : ℝ × Plane => P z.1 z.2) (Ioi 0 ×ˢ univ) :=
    ((Ju.cdu j).mul (Jv.cdu k)).abs
  have hrew : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x,
        ‖fderiv ℝ (heat t f) x (e j)‖ₑ * ‖fderiv ℝ (heat t g) x (e k)‖ₑ
      = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, ENNReal.ofReal (P t x) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => lintegral_congr fun x => ?_
    rw [fderiv_heat_apply hfa ht, fderiv_heat_apply hga ht, ← eNorm_mul, ← ofReal_norm,
      Real.norm_eq_abs]
    simp only [hP, hdu, hdv, heatOp_kernDx_one]
  rw [hrew]
  obtain ⟨χ, C, hC, hχ⟩ := exists_spaceCutoff
  -- one time interval
  have hslab : ∀ t0 t1 : ℝ, 0 < t0 → t0 ≤ t1 →
      ∫⁻ t in Ioc t0 t1, ∫⁻ x, ENNReal.ofReal (P t x) ≤ ENNReal.ofReal (K + 1) := by
    intro t0 t1 h0 h01
    have hsub : Icc t0 t1 ⊆ Ioi 0 := fun t ht => h0.trans_le ht.1
    set B : ℕ → ℝ := fun n => (K + 1) * (1 + 2 * C * (t1 - t0) / ((n : ℝ) + 1)) with hB
    have hn : ∀ n, ∫⁻ t in Ioc t0 t1, ∫⁻ x, ENNReal.ofReal (χ n x * P t x) ≤
        ENNReal.ofReal (B n) := by
      intro n
      obtain ⟨hs, hc, h0χ, h1χ, -, -, h2χ⟩ := hχ n
      have hEn := energy_zero_le hpq hp Ju Jv hs hc h0χ j k h0 h01
      have hN : ∀ t, 0 < t → ∀ (φ : Plane → ℝ), Continuous φ → HasCompactSupport φ →
          ∀ b : ℝ, 0 ≤ b → (∀ x, 0 ≤ φ x) → (∀ x, φ x ≤ b) →
          ∫ x, φ x * bM p q 0 (heat t f x) (heat t g x) ≤ b * 2 := by
        intro t ht φ hφ hφc b hb _ hφb
        obtain ⟨iu, hu⟩ := integral_heat_rpow_le hpq.lt.le hf hf1 ht
        obtain ⟨iv, hv⟩ := integral_heat_rpow_le hpq.symm.lt.le hg hg1 ht
        simp only [bM_zero]
        have hcont : Continuous fun x => |heat t f x| ^ p + |heat t g x| ^ q :=
          ((continuous_heat hfa ht).abs.rpow_const fun _ => Or.inr hpq.nonneg).add
            ((continuous_heat hga ht).abs.rpow_const fun _ => Or.inr hpq.symm.nonneg)
        calc ∫ x, φ x * (|heat t f x| ^ p + |heat t g x| ^ q)
            ≤ ∫ x, b * (|heat t f x| ^ p + |heat t g x| ^ q) := by
              refine integral_mono (integrable_slice hφ hφc hcont) ((iu.add iv).const_mul b)
                fun x => ?_
              exact mul_le_mul_of_nonneg_right (hφb x) (by positivity)
          _ = b * ((∫ x, |heat t f x| ^ p) + ∫ x, |heat t g x| ^ q) := by
              rw [integral_const_mul, integral_add iu iv]
          _ ≤ b * 2 := mul_le_mul_of_nonneg_left (by linarith) hb
      set β : ℝ := 2 * C / ((n : ℝ) + 1) with hβ
      have hβ0 : 0 ≤ β := by positivity
      have hlap : ∀ x, lapAbs (χ n) x ≤ β := by
        intro x
        rw [lapAbs, Fin.sum_univ_two]
        refine (add_le_add (h2χ 0 x) (h2χ 1 x)).trans_eq ?_
        rw [hβ]; ring
      have hΦ := hN t0 h0 (χ n) hs.continuous hc 1 zero_le_one h0χ h1χ
      have cM0 : ContinuousOn (fun z : ℝ × Plane => bM p q 0 (heat z.1 f z.2) (heat z.1 g z.2))
          (Ioi 0 ×ˢ univ) := by
        simp only [bM_zero]
        exact (Ju.cu.abs.rpow_const fun _ _ => Or.inr hpq.nonneg).add
          (Jv.cu.abs.rpow_const fun _ _ => Or.inr hpq.symm.nonneg)
      have hΨ : ∫ t in t0..t1, ∫ x, lapAbs (χ n) x * bM p q 0 (heat t f x) (heat t g x)
          ≤ ∫ _ in t0..t1, β * 2 := by
        refine intervalIntegral.integral_mono_on h01
          (intervalIntegrable_integral (continuous_lapAbs hs) (hasCompactSupport_lapAbs hc)
            (F := fun t x => bM p q 0 (heat t f x) (heat t g x)) cM0 h0 h01)
          intervalIntegrable_const fun t ht => ?_
        exact hN t (hsub ht) _ (continuous_lapAbs hs) (hasCompactSupport_lapAbs hc) β hβ0
          (fun x => Finset.sum_nonneg fun _ _ => abs_nonneg _) hlap
      rw [intervalIntegral.integral_const, smul_eq_mul] at hΨ
      have hI : ∫ t in t0..t1, ∫ x, χ n x * P t x ≤ B n := by
        have h3 := mul_le_mul_of_nonneg_left (add_le_add hΦ hΨ) (by linarith : 0 ≤ K + 1)
        have h4 : (K + 1) * (1 * 2 + (t1 - t0) * (β * 2)) = 2 * B n := by
          simp only [hB, hβ]; ring
        have h5 := hEn.trans (h3.trans_eq h4)
        simp only [hP]
        linarith only [h5]
      have iP := intervalIntegrable_integral hs.continuous hc (F := P) cP h0 h01
      have e1 : ENNReal.ofReal (∫ t in t0..t1, ∫ x, χ n x * P t x)
          = ∫⁻ t in Ioc t0 t1, ENNReal.ofReal (∫ x, χ n x * P t x) := by
        rw [intervalIntegral.integral_of_le h01]
        exact ofReal_integral_eq_lintegral_ofReal
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le h01).1 iP)
          (Eventually.of_forall fun t => integral_nonneg fun x =>
            mul_nonneg (h0χ x) (abs_nonneg _))
      refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hI)
      rw [e1]
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      exact (ofReal_integral_eq_lintegral_ofReal
        (integrable_slice hs.continuous hc (cont_slice cP (h0.trans ht.1)))
        (Eventually.of_forall fun x => mul_nonneg (h0χ x) (abs_nonneg _))).symm
    -- remove the cutoff
    have hmeas : ∀ n, AEMeasurable (fun t => ∫⁻ x, ENNReal.ofReal (χ n x * P t x))
        (volume.restrict (Ioc t0 t1)) := by
      intro n
      obtain ⟨hs, hc, h0χ, -⟩ := hχ n
      have iP := intervalIntegrable_integral hs.continuous hc (F := P) cP h0 h01
      refine (((intervalIntegrable_iff_integrableOn_Ioc_of_le h01).1
        iP).aestronglyMeasurable.aemeasurable.ennreal_ofReal).congr ?_
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
      exact ofReal_integral_eq_lintegral_ofReal
        (integrable_slice hs.continuous hc (cont_slice cP (h0.trans ht.1)))
        (Eventually.of_forall fun x => mul_nonneg (h0χ x) (abs_nonneg _))
    have hpt : ∀ t ∈ Ioc t0 t1, ∫⁻ x, ENNReal.ofReal (P t x) ≤
        liminf (fun n => ∫⁻ x, ENNReal.ofReal (χ n x * P t x)) atTop := by
      intro t ht
      have cPt := cont_slice cP (h0.trans ht.1)
      refine le_trans (lintegral_mono fun x => ?_) (lintegral_liminf_le fun n =>
        ((hχ n).1.continuous.mul cPt).measurable.ennreal_ofReal)
      have hev : (fun _ : ℕ => ENNReal.ofReal (P t x))
          =ᶠ[atTop] fun n => ENNReal.ofReal (χ n x * P t x) := by
        filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with n hn
        have hx : ‖x‖ ≤ (n : ℝ) + 1 := by
          have h1 : ‖x‖ ≤ (⌈‖x‖⌉₊ : ℝ) := Nat.le_ceil _
          have h2 : (⌈‖x‖⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        rw [(hχ n).2.2.2.2.1 x hx, one_mul]
      rw [← liminf_congr hev, liminf_const]
    have hBlim : Tendsto (fun n => ENNReal.ofReal (B n)) atTop (𝓝 (ENNReal.ofReal (K + 1))) := by
      refine ENNReal.tendsto_ofReal ?_
      have h : Tendsto (fun n : ℕ => 2 * C * (t1 - t0) * (1 / ((n : ℝ) + 1))) atTop
          (𝓝 (2 * C * (t1 - t0) * 0)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
      have h' := (h.const_add 1).const_mul (K + 1)
      rw [mul_zero, add_zero, mul_one] at h'
      refine h'.congr fun n => ?_
      simp only [hB]
      ring
    calc ∫⁻ t in Ioc t0 t1, ∫⁻ x, ENNReal.ofReal (P t x)
        ≤ ∫⁻ t in Ioc t0 t1, liminf (fun n => ∫⁻ x, ENNReal.ofReal (χ n x * P t x)) atTop :=
          lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hpt))
      _ ≤ liminf (fun n => ∫⁻ t in Ioc t0 t1, ∫⁻ x, ENNReal.ofReal (χ n x * P t x)) atTop :=
          lintegral_liminf_le' hmeas
      _ ≤ liminf (fun n => ENNReal.ofReal (B n)) atTop :=
          liminf_le_liminf (Eventually.of_forall hn)
      _ = ENNReal.ofReal (K + 1) := hBlim.liminf_eq
  -- exhaust `(0, ∞)`
  set I : ℕ → Set ℝ := fun m => Ioc (1 / ((m : ℝ) + 1)) ((m : ℝ) + 1) with hI
  have hmono : Monotone I := by
    intro m n hmn
    have h : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact Ioc_subset_Ioc (one_div_le_one_div_of_le (by positivity) h) h
  have hU : ⋃ m, I m = Ioi (0 : ℝ) := by
    ext t
    simp only [hI, mem_iUnion, mem_Ioc, mem_Ioi]
    constructor
    · rintro ⟨m, h, -⟩
      exact lt_trans (by positivity) h
    · intro ht
      obtain ⟨m, hm⟩ := exists_nat_gt (max t t⁻¹)
      have h1 : t < (m : ℝ) + 1 := by linarith [le_max_left t t⁻¹]
      have h2 : t⁻¹ < (m : ℝ) + 1 := by linarith [le_max_right t t⁻¹]
      refine ⟨m, ?_, h1.le⟩
      rw [one_div]
      exact inv_lt_of_inv_lt₀ ht h2
  rw [← hU, setLIntegral_iUnion_of_directed _ hmono.directed_le]
  refine iSup_le fun m => hslab _ _ (by positivity) ?_
  have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg m)
  exact ((div_le_one (by positivity)).2 h1).trans h1

/-! ### Scaling -/

/-- A function of `L^r` is a multiple of a function in the unit ball. -/
private lemma exists_normalise {r : ℝ} (hr : 1 ≤ r) {f : Plane → ℝ}
    (hf : MemLp f (ENNReal.ofReal r) volume) :
    ∃ (a : ℝ) (f₁ : Plane → ℝ), MemLp f₁ (ENNReal.ofReal r) volume ∧
      eLpNorm f₁ (ENNReal.ofReal r) volume ≤ 1 ∧
      ‖a‖ₑ = eLpNorm f (ENNReal.ofReal r) volume ∧
      ∀ t, 0 < t → ∀ (x : Plane) (j : Fin 2),
        fderiv ℝ (heat t f) x (e j) = a * fderiv ℝ (heat t f₁) x (e j) := by
  have hr1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.2 hr
  have hne : ENNReal.ofReal r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  set N := eLpNorm f (ENNReal.ofReal r) volume with hN
  have htop : N ≠ ⊤ := ((memLp_iff_eLpNorm_of_ne_zero hne).1 hf).ne
  by_cases h0 : N = 0
  · have hz : f =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff hne).1 h0
    refine ⟨0, 0, MemLp.zero, by simp, by simp [h0], fun t _ x j => ?_⟩
    have : heat t f = fun _ => 0 := by
      funext y
      refine integral_eq_zero_of_ae (hz.mono fun z hz => ?_)
      simp [hz]
    rw [this, zero_mul, fderiv_const_apply]
    rfl
  set a := N.toReal with ha
  have ha0 : 0 < a := ENNReal.toReal_pos h0 htop
  have hae : ‖a‖ₑ = N := by rw [Real.eNorm_of_nonneg ha0.le, ha, ENNReal.ofReal_toReal htop]
  have hm : MemLp (a⁻¹ • f) (ENNReal.ofReal r) volume := hf.const_smul _
  refine ⟨a, a⁻¹ • f, hm, ?_, hae, fun t ht x j => ?_⟩
  · rw [eLpNorm_const_smul, eNorm_inv ha0.ne', hae, ← hN, ENNReal.inv_mul_cancel h0 htop]
  have h : heat t f = a • heat t (a⁻¹ • f) := by
    funext y
    rw [Pi.smul_apply, ← heat_smul a, smul_inv_smul₀ ha0.ne']
  rw [h, fderiv_const_smul (differentiable_heat (heatAdm_of_memLp hr1 hm) ht x)]
  simp

private lemma embedding_of_two_le {p q : ℝ} (hpq : p.HolderConjugate q) (hp : 2 ≤ p) :
    ∃ K : ℝ≥0, ∀ f g : Plane → ℝ, MemLp f (ENNReal.ofReal p) volume →
      MemLp g (ENNReal.ofReal q) volume → ∀ j k : Fin 2, ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x,
          ‖fderiv ℝ (heat t f) x (e j)‖ₑ * ‖fderiv ℝ (heat t g) x (e k)‖ₑ ≤
        K * eLpNorm f (ENNReal.ofReal p) volume * eLpNorm g (ENNReal.ofReal q) volume := by
  refine ⟨(bellmanK p q + 1).toNNReal, fun f g hf hg j k => ?_⟩
  obtain ⟨a, f₁, hf₁, hf₁1, ha, hfd⟩ := exists_normalise hpq.lt.le hf
  obtain ⟨b, g₁, hg₁, hg₁1, hb, hgd⟩ := exists_normalise hpq.symm.lt.le hg
  have heq : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x,
        ‖fderiv ℝ (heat t f) x (e j)‖ₑ * ‖fderiv ℝ (heat t g) x (e k)‖ₑ
      = (‖a‖ₑ * ‖b‖ₑ) * ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x,
        ‖fderiv ℝ (heat t f₁) x (e j)‖ₑ * ‖fderiv ℝ (heat t g₁) x (e k)‖ₑ := by
    have htop : ‖a‖ₑ * ‖b‖ₑ ≠ ⊤ := ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top
    rw [← lintegral_const_mul' _ _ htop]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [← lintegral_const_mul' _ _ htop]
    refine lintegral_congr fun x => ?_
    rw [hfd t ht, hgd t ht, eNorm_mul, eNorm_mul]
    ring
  rw [heq, ← ha, ← hb]
  refine (mul_le_mul_right (normalised_le hpq hp hf₁ hg₁ hf₁1 hg₁1 j k) _).trans_eq ?_
  rw [show (((bellmanK p q + 1).toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (bellmanK p q + 1)
    from rfl]
  ring

/-- **Bilinear heat embedding.** For conjugate exponents `p, q`,
`∫₀^∞ ∫ |∂_j e^{tΔ} f| |∂_k e^{tΔ} g| dx dt ≤ K(p) ‖f‖_p ‖g‖_q`. -/
theorem bilinear_heat_embedding {p q : ℝ} (hpq : p.HolderConjugate q) : ∃ K : ℝ≥0,
    ∀ f g : Plane → ℝ, MemLp f (ENNReal.ofReal p) volume → MemLp g (ENNReal.ofReal q) volume →
      ∀ j k : Fin 2, ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x,
          ‖fderiv ℝ (heat t f) x (e j)‖ₑ * ‖fderiv ℝ (heat t g) x (e k)‖ₑ ≤
        K * eLpNorm f (ENNReal.ofReal p) volume * eLpNorm g (ENNReal.ofReal q) volume := by
  rcases le_or_gt 2 p with hp | hp
  · exact embedding_of_two_le hpq hp
  have hq : 2 ≤ q := by
    have h1 := hpq.inv_add_inv_eq_one
    have h2 : (2 : ℝ)⁻¹ < p⁻¹ := inv_strictAnti₀ hpq.pos hp
    have h3 : (2 : ℝ)⁻¹ + 2⁻¹ = 1 := by norm_num
    have h4 : q⁻¹ ≤ (2 : ℝ)⁻¹ := by linarith
    exact (inv_le_inv₀ hpq.symm.pos two_pos).1 h4
  obtain ⟨K, hK⟩ := embedding_of_two_le hpq.symm hq
  refine ⟨K, fun f g hf hg j k => ?_⟩
  have h := hK g f hg hf k j
  simp only [mul_comm (‖fderiv ℝ (heat _ g) _ (e k)‖ₑ)] at h
  rwa [mul_right_comm] at h

end Magnetic
