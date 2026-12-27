module

public import css_gwp.Picard.LinearEvolution.Approx
public import Mathlib.Algebra.Order.Chebyshev
import css_gwp.Magnetic.Covariant.IterD

/-!
# Bounds of the regularised solutions (auxiliary file for `LinearEvolution`)

The bounds in every `H^N`, uniform in the regularisation parameter and in time, and the Cauchy
property in `L²`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.LinEvo

namespace Data

variable (d : Data)

/-! ### Uniform bounds -/

/-- The derivative of the squared norm of a Hilbert space valued curve. -/
lemma hasDerivWithinAt_norm_sq {x : ℝ → E2} {x' : E2} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x x' s t) :
    HasDerivWithinAt (fun r => ‖x r‖ ^ 2) (2 * (inner ℂ (x t) x').re) s t := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hx.inner ℂ hx)
  have e1 : (Complex.reCLM ∘ fun r => inner ℂ (x r) (x r)) = fun r => ‖x r‖ ^ 2 := by
    funext r
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (x r)
  rw [e1] at h
  refine h.congr_deriv ?_
  have h2 : (inner ℂ x' (x t)).re = (inner ℂ (x t) x').re := inner_re_symm (𝕜 := ℂ) _ _
  simp only [Complex.reCLM_apply, Complex.add_re, h2]
  ring

/-- The real part of the inner product in terms of representatives. -/
lemma re_inner_eq_ip {x y : E2} {f g : Plane → ℂ} (hf : x =ᵐ[volume] f) (hg : y =ᵐ[volume] g) :
    (inner ℂ x y).re = ip f g := by
  unfold ip
  rw [L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with z h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

/-- Convolution with `ρ_n` is symmetric. -/
lemma ip_conv (n : ℕ) {a b : Plane → ℂ} (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) :
    ip a (mollify (mrho n) b) = ip (mollify (mrho n) a) b :=
  congrArg Complex.re (integral_conj_conv (kernel_mrho n) (mrho_even n) ha hb)

/-- `⟨∂_J u_n, ρ_n ⋆ ∂_J L v_n⟩ = ⟨∂_J v_n, ∂_J L v_n⟩`. -/
lemma ip_uJ_Lv (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 d.T) (J : List (Fin 2)) :
    ip (fun x => d.uJ n J (t, x)) (mollify (mrho n) (iterD e J (d.Lv n t)))
      = ip (iterD e J (d.v n t)) (iterD e J (d.Lv n t)) := by
  rw [ip_conv n (hinf_memLp (d.hinf_uJ n ht J)) (hinf_memLp (hinf_iterD (d.hinf_Lv n ht) J))]
  unfold v
  rw [iterD_conv_hinf (kernel_mrho n) (d.hinf_uJ_nil n ht), d.iterD_uJ n ht]

/-- Mollification does not increase the `H^m` norm. -/
lemma wsum_v_le (n m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    wsum m (d.v n t) ≤ wsum m fun x => d.uJ n [] (t, x) :=
  wsum_conv_le n m (d.hinf_uJ_nil n ht)

/-- `‖u_n(t)‖_{H^m}` in terms of the elements of `L²`. -/
lemma wsum_uJ (n m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    (wsum m fun x => d.uJ n [] (t, x)) = ∑ J ∈ words m, ‖d.Uw n J t‖ :=
  Finset.sum_congr rfl fun J _ => by rw [d.norm_Uw n ht, d.iterD_uJ n ht]

/-- **The uniform bound** in `H^N`. -/
lemma exists_bound (N : ℕ) : ∃ S : ℝ, 0 ≤ S ∧ ∀ n, ∀ t ∈ Icc 0 d.T,
    (wsum N fun x => d.uJ n [] (t, x)) ≤ S := by
  have hT := d.hT
  obtain ⟨M, hM⟩ := d.exists_opBound (N + 1)
  have hM0 : 0 ≤ M := (hM 0 ⟨le_rfl, hT.le⟩).c.nonneg
  -- the source
  obtain ⟨D, hD0, hD⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc 0 d.T,
      ∑ J ∈ words N, ‖sl2 (dsw d.T J d.f) t‖ ^ 2 ≤ D := by
    have hc : ContinuousOn (fun t => ∑ J ∈ words N, ‖sl2 (dsw d.T J d.f) t‖ ^ 2) (Icc 0 d.T) :=
      continuousOn_finsetSum _ fun J _ =>
        (continuousOn_sl2 hT (hinfPath_dsw hT d.hf J)).norm.pow 2
    obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := d.T)).exists_bound_of_continuousOn hc
    exact ⟨max D 0, le_max_right _ _, fun t ht =>
      (le_abs_self _).trans ((hD t ht).trans (le_max_left _ _))⟩
  set W : ℝ := ((words N).card : ℝ) with hW
  set C : ℝ := 1 + 14 * 2 ^ N * M * W ^ 2 with hC
  set y0 : ℝ := ∑ J ∈ words N, nrm (iterD e J d.u₀) ^ 2 with hy0
  set Y : ℝ := (y0 + D * d.T) * Real.exp (C * d.T) with hY
  have hC0 : 0 ≤ C := by positivity
  have hy00 : 0 ≤ y0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hY0 : 0 ≤ Y := mul_nonneg (add_nonneg hy00 (mul_nonneg hD0 hT.le)) (Real.exp_nonneg _)
  refine ⟨∑ _J ∈ words N, Real.sqrt Y, Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _,
    fun n t ht => ?_⟩
  set y : ℝ → ℝ := fun t => ∑ J ∈ words N, ‖d.Uw n J t‖ ^ 2 with hy
  set y' : ℝ → ℝ := fun t => ∑ J ∈ words N,
    2 * (inner ℂ (d.Uw n J t) (sl2 (dsw d.T J d.f) t + Kop n J (d.A n t (d.U n t)))).re with hy'
  have hd : ∀ t ∈ Icc 0 d.T, HasDerivWithinAt y (y' t) (Icc 0 d.T) t := fun t ht =>
    HasDerivWithinAt.fun_sum fun J _ => hasDerivWithinAt_norm_sq (d.hasDerivWithinAt_Uw n J ht)
  have hle : ∀ t ∈ Icc 0 d.T, y' t ≤ C * y t + D := by
    intro t ht
    have hterm : ∀ J ∈ words N,
        2 * (inner ℂ (d.Uw n J t) (sl2 (dsw d.T J d.f) t + Kop n J (d.A n t (d.U n t)))).re
          ≤ (‖d.Uw n J t‖ ^ 2 + ‖sl2 (dsw d.T J d.f) t‖ ^ 2) + 14 * 2 ^ N * M * (W * y t) := by
      intro J hJ
      have hJN := mem_words.1 hJ
      rw [inner_add_right, Complex.add_re, mul_add]
      refine add_le_add ?_ ?_
      · have h1 := (Complex.re_le_norm _).trans
          (norm_inner_le_norm (𝕜 := ℂ) (d.Uw n J t) (sl2 (dsw d.T J d.f) t))
        have h2 := two_mul_le_add_sq ‖d.Uw n J t‖ ‖sl2 (dsw d.T J d.f) t‖
        linarith
      · rw [re_inner_eq_ip (d.coeFn_Uw n ht J) (d.coeFn_Kop_AU n ht J), d.ip_uJ_Lv n ht]
        have h1 := ip_iterD_Lop_le d.hκ (d.opBound_all ht) (d.hinf_v n ht) (hM t ht) hJN
        have h2 : wsum N (d.v n t) ≤ ∑ J ∈ words N, ‖d.Uw n J t‖ :=
          (d.wsum_v_le n N ht).trans_eq (d.wsum_uJ n N ht)
        have h3 : (∑ J ∈ words N, ‖d.Uw n J t‖) ^ 2 ≤ W * y t :=
          sq_sum_le_card_mul_sum_sq
        have h4 : wsum N (d.v n t) ^ 2 ≤ W * y t :=
          (pow_le_pow_left₀ (wsum_nonneg _ _) h2 2).trans h3
        have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 7 * 2 ^ N * M by positivity)
        change 2 * ip (iterD e J (d.v n t)) (iterD e J (Lop d.κ (d.bs t) (d.cs t) (d.v n t))) ≤ _
        linear_combination 2 * (h1.trans h5)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have h1 := hD t ht
    have h2 : (words N).card * (14 * 2 ^ N * M * (W * y t)) = 14 * 2 ^ N * M * W ^ 2 * y t := by
      rw [← hW]; ring
    rw [h2, hC]
    change y t + _ + _ ≤ _
    linear_combination h1
  have h0 : y 0 = y0 := by
    refine Finset.sum_congr rfl fun J _ => ?_
    have h00 : (0 : ℝ) ∈ Icc 0 d.T := ⟨le_rfl, hT.le⟩
    rw [d.norm_Uw n h00, ← d.iterD_uJ n h00,
      show (fun x => d.uJ n [] (0, x)) = d.u₀ from funext (d.uJ_zero n)]
  have hyt : y t ≤ Y := by
    refine (le_gronwall_of_hasDerivWithinAt hC0 hD0 hd hle ht).trans ?_
    rw [h0, hY]
    refine mul_le_mul (by linear_combination mul_le_mul_of_nonneg_left ht.2 hD0)
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hC0)) (Real.exp_nonneg _)
      (add_nonneg hy00 (mul_nonneg hD0 hT.le))
  rw [d.wsum_uJ n N ht]
  refine Finset.sum_le_sum fun J hJ => Real.le_sqrt_of_sq_le ?_
  exact (Finset.single_le_sum (f := fun J => ‖d.Uw n J t‖ ^ 2) (fun _ _ => sq_nonneg _)
    hJ).trans hyt

/-! ### The Cauchy property -/

/-- `‖ρ_n ⋆ u - ρ_m ⋆ u‖_{H^k} ≤ (ε_n + ε_m) C ‖u‖_{H^{k+1}}`. -/
lemma wsum_conv_sub_conv_le (n m k : ℕ) {u : Plane → ℂ} (hu : Hinf u) :
    wsum k (fun x => mollify (mrho n) u x - mollify (mrho m) u x) ≤
      (((n : ℝ) + 1)⁻¹ + ((m : ℝ) + 1)⁻¹) * (2 * (words k).card * wsum (k + 1) u) := by
  set εn : ℝ := ((n : ℝ) + 1)⁻¹
  set εm : ℝ := ((m : ℝ) + 1)⁻¹
  have hterm : ∀ J ∈ words k,
      nrm (iterD e J fun x => mollify (mrho n) u x - mollify (mrho m) u x)
        ≤ (εn + εm) * (2 * wsum (k + 1) u) := by
    intro J hJ
    have hw := hinf_iterD hu J
    have hJk := mem_words.1 hJ
    have h1 := hinf_conv_mol n hw
    have h2 := hinf_conv_mol m hw
    have e1 : (iterD e J fun x => mollify (mrho n) u x - mollify (mrho m) u x)
        = fun x => (mollify (mrho n) (iterD e J u) x - iterD e J u x)
          - (mollify (mrho m) (iterD e J u) x - iterD e J u x) := by
      rw [iterD_fun_sub (hinf_conv_mol n hu).1 (hinf_conv_mol m hu).1,
        iterD_conv_hinf (kernel_mrho n) hu, iterD_conv_hinf (kernel_mrho m) hu]
      funext x
      ring
    have hd : ∀ j, nrm (pd j (iterD e J u)) ≤ wsum (k + 1) u := fun j => by
      have : pd j (iterD e J u) = iterD e (j :: J) u := rfl
      rw [this]
      exact nrm_iterD_le_wsum (by simpa using hJk) u
    have s1 := (hinf_memLp (hinf_sub h1 hw))
    have s2 := (hinf_memLp (hinf_sub h2 hw))
    have hneg : ∀ f : Plane → ℂ, nrm (fun x => -f x) = nrm f := fun f =>
      congrArg ENNReal.toReal (eLpNorm_neg f 2 volume)
    have s3 : MemLp (fun x => -(mollify (mrho m) (iterD e J u) x - iterD e J u x)) 2 volume :=
      s2.neg
    rw [e1]
    have h3 := nrm_add_le s1 s3
    rw [hneg] at h3
    simp only [← sub_eq_add_neg] at h3
    have b1 := (nrm_conv_sub_le n hw).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hd 0) (hd 1)) (by positivity : (0 : ℝ) ≤ εn))
    have b2 := (nrm_conv_sub_le m hw).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hd 0) (hd 1)) (by positivity : (0 : ℝ) ≤ εm))
    linear_combination h3 + b1 + b2
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-- The bound of `(d/dt) ‖u_n - u_m‖²`. -/
lemma exists_cauchy_bound : ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ n m, ∀ t ∈ Icc 0 d.T,
    2 * (inner ℂ (d.U n t - d.U m t) (Kop n [] (d.A n t (d.U n t))
      - Kop m [] (d.A m t (d.U m t)))).re
      ≤ C * ‖d.U n t - d.U m t‖ ^ 2 + D * (((n : ℝ) + 1)⁻¹ + ((m : ℝ) + 1)⁻¹) := by
  have hT := d.hT
  obtain ⟨M, hM⟩ := d.exists_opBound 2
  have hM0 : 0 ≤ M := (hM 0 ⟨le_rfl, hT.le⟩).c.nonneg
  obtain ⟨S, hS0, hS⟩ := d.exists_bound 3
  set Λ : ℝ := 2 * ‖d.κ‖ + 5 * 2 ^ 2 * M with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  set W : ℝ := 2 * (words 2).card * S with hW
  have hW0 : 0 ≤ W := by positivity
  refine ⟨14 * M, 2 * (2 * S * (Λ * W) + 4 * S * (Λ * S)), by positivity, by positivity,
    fun n m t ht => ?_⟩
  set εn : ℝ := ((n : ℝ) + 1)⁻¹
  set εm : ℝ := ((m : ℝ) + 1)⁻¹
  have hε0 : 0 ≤ εn + εm := by positivity
  set un : Plane → ℂ := fun x => d.uJ n [] (t, x) with hun
  set um : Plane → ℂ := fun x => d.uJ m [] (t, x) with hum
  have hn : Hinf un := d.hinf_uJ_nil n ht
  have hm : Hinf um := d.hinf_uJ_nil m ht
  set δ : Plane → ℂ := fun x => un x - um x with hδ
  have hδi : Hinf δ := hinf_sub hn hm
  have hae : ⇑(d.U n t - d.U m t) =ᵐ[volume] δ := by
    filter_upwards [Lp.coeFn_sub (d.U n t) (d.U m t), d.coeFn_Uw n ht [], d.coeFn_Uw m ht []]
      with x h1 h2 h3
    rw [h1, Pi.sub_apply, d.U_eq_Uw, d.U_eq_Uw, h2, h3]
  have hnorm : ‖d.U n t - d.U m t‖ = nrm δ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hae]; rfl
  -- the functions
  set w1 : Plane → ℂ := mollify (mrho n) δ with hw1
  set w2 : Plane → ℂ := fun x => mollify (mrho n) um x - mollify (mrho m) um x with hw2
  set w3 : Plane → ℂ := fun x => mollify (mrho n) δ x - mollify (mrho m) δ x with hw3
  have h1i : Hinf w1 := hinf_conv_mol n hδi
  have h2i : Hinf w2 := hinf_sub (hinf_conv_mol n hm) (hinf_conv_mol m hm)
  have h3i : Hinf w3 := hinf_sub (hinf_conv_mol n hδi) (hinf_conv_mol m hδi)
  have hLn := d.hinf_Lv n ht
  have hLm := d.hinf_Lv m ht
  have hb := d.opBound_all ht
  have hsplit : (inner ℂ (d.U n t - d.U m t) (Kop n [] (d.A n t (d.U n t))
        - Kop m [] (d.A m t (d.U m t)))).re
      = ip w1 (Lop d.κ (d.bs t) (d.cs t) w1) + ip w1 (Lop d.κ (d.bs t) (d.cs t) w2)
        + ip w3 (d.Lv m t) := by
    rw [inner_sub_right, Complex.sub_re,
      re_inner_eq_ip hae (d.coeFn_Kop_AU n ht []), re_inner_eq_ip hae (d.coeFn_Kop_AU m ht [])]
    change ip δ (mollify (mrho n) (d.Lv n t)) - ip δ (mollify (mrho m) (d.Lv m t)) = _
    rw [ip_conv n (hinf_memLp hδi) (hinf_memLp hLn), ip_conv m (hinf_memLp hδi) (hinf_memLp hLm)]
    have hv : d.v n t = fun x => d.v m t x + (w1 x + w2 x) := by
      funext x
      have h : w1 x = mollify (mrho n) un x - mollify (mrho n) um x := by
        have i1 := (kernel_mrho n).integrable_mul (hn.1.continuous.locallyIntegrable
          (μ := volume)) x
        have i2 := (kernel_mrho n).integrable_mul (hm.1.continuous.locallyIntegrable
          (μ := volume)) x
        rw [hw1]
        unfold mollify
        rw [← integral_sub i1 i2]
        simp only [hδ, smul_sub]
      change mollify (mrho n) un x = mollify (mrho m) um x + (w1 x + w2 x)
      rw [h, hw2]
      ring
    have hL : d.Lv n t = fun x => d.Lv m t x
        + (Lop d.κ (d.bs t) (d.cs t) w1 x + Lop d.κ (d.bs t) (d.cs t) w2 x) := by
      have hvm := d.hinf_v m ht
      have e1 : (fun x => d.v n t x - d.v m t x) = fun x => w1 x - (-w2 x) := by
        funext x; rw [hv]; ring
      have e2 := Lop_sub (κ := d.κ) (b := d.bs t) (c := d.cs t) (d.hinf_v n ht).1 hvm.1
      have hneg : ContDiff ℝ ∞ fun x => -w2 x := h2i.1.neg
      have e3 := Lop_sub (κ := d.κ) (b := d.bs t) (c := d.cs t) h1i.1 hneg
      have e4 : Lop d.κ (d.bs t) (d.cs t) (fun x => -w2 x)
          = fun x => -Lop d.κ (d.bs t) (d.cs t) w2 x := by
        have h0 := Lop_sub (κ := d.κ) (b := d.bs t) (c := d.cs t)
          (v := fun _ => (0 : ℂ)) (w := w2) contDiff_const h2i.1
        have h00 : Lop d.κ (d.bs t) (d.cs t) (fun _ => (0 : ℂ)) = fun _ => 0 := by
          have := Lop_sub (κ := d.κ) (b := d.bs t) (c := d.cs t) (v := w2) (w := w2)
            h2i.1 h2i.1
          simpa using this
        simpa only [zero_sub, h00] using h0
      rw [e1, e3, e4] at e2
      funext x
      have := congrFun e2 x
      unfold Lv
      linear_combination -this
    have e5 : ip δ (mollify (mrho m) (d.Lv m t)) = ip (mollify (mrho m) δ) (d.Lv m t) :=
      ip_conv m (hinf_memLp hδi) (hinf_memLp hLm)
    have Lw1 : MemLp (Lop d.κ (d.bs t) (d.cs t) w1) 2 volume := hinf_memLp (Lop_hinf hb h1i)
    have Lw2 : MemLp (Lop d.κ (d.bs t) (d.cs t) w2) 2 volume := hinf_memLp (Lop_hinf hb h2i)
    have h12 : MemLp (fun x => Lop d.κ (d.bs t) (d.cs t) w1 x
        + Lop d.κ (d.bs t) (d.cs t) w2 x) 2 volume := Lw1.add Lw2
    have e6 : ip w1 (d.Lv n t) = ip w1 (d.Lv m t) + (ip w1 (Lop d.κ (d.bs t) (d.cs t) w1)
        + ip w1 (Lop d.κ (d.bs t) (d.cs t) w2)) := by
      rw [hL, ip_add_right (hinf_memLp h1i) (hinf_memLp hLm) h12,
        ip_add_right (hinf_memLp h1i) Lw1 Lw2]
    have e7 : ip w3 (d.Lv m t) = ip w1 (d.Lv m t) - ip (mollify (mrho m) δ) (d.Lv m t) := by
      have i1 := integrable_conj_mul (hinf_memLp h1i) (hinf_memLp hLm)
      have i2 := integrable_conj_mul (hinf_memLp (hinf_conv_mol m hδi)) (hinf_memLp hLm)
      unfold ip
      rw [← Complex.sub_re, ← integral_sub i1 i2]
      congr 2
      funext x
      rw [hw3, hw1]
      simp only [map_sub]
      ring
    rw [← hw1]
    linear_combination e6 - e7
  rw [hsplit, hnorm]
  -- the three terms
  have hun3 : wsum 3 un ≤ S := hS n t ht
  have hum3 : wsum 3 um ≤ S := hS m t ht
  have hδ0 : nrm δ ≤ 2 * S := by
    have e1 : δ = fun x => un x + -um x := funext fun x => sub_eq_add_neg _ _
    have h := nrm_add_le (hinf_memLp hn) ((hinf_memLp hm).neg)
    have hneg : nrm (-um) = nrm um := congrArg ENNReal.toReal (eLpNorm_neg um 2 volume)
    rw [e1]
    refine h.trans ?_
    rw [hneg]
    have a := (nrm_le_wsum 3 un).trans hun3
    have b := (nrm_le_wsum 3 um).trans hum3
    linarith
  have hδ1 : ∀ j, nrm (pd j δ) ≤ 2 * S := fun j => by
    have e1 : pd j δ = fun x => pd j un x + -pd j um x := by
      rw [hδ, pd_sub hn.1 hm.1]
      exact funext fun x => sub_eq_add_neg _ _
    have h := nrm_add_le (hinf_memLp (hinf_pd hn j)) ((hinf_memLp (hinf_pd hm j)).neg)
    have hneg : nrm (-pd j um) = nrm (pd j um) :=
      congrArg ENNReal.toReal (eLpNorm_neg (pd j um) 2 volume)
    rw [e1]
    refine h.trans ?_
    rw [hneg]
    have a : nrm (pd j un) ≤ S :=
      (nrm_iterD_le_wsum (n := 3) (J := [j]) (by simp) un).trans hun3
    have b : nrm (pd j um) ≤ S :=
      (nrm_iterD_le_wsum (n := 3) (J := [j]) (by simp) um).trans hum3
    linarith
  have hw1n : nrm w1 ≤ nrm δ := nrm_conv_le n (hinf_memLp hδi)
  have t1 : ip w1 (Lop d.κ (d.bs t) (d.cs t) w1) ≤ 7 * M * nrm δ ^ 2 := by
    have h := ip_iterD_Lop_le d.hκ hb h1i (n := 0) (M := M) ((hM t ht).mono (by norm_num))
      (J := []) le_rfl
    have e0 : wsum 0 w1 = nrm w1 := by
      have : words 0 = {[]} := by
        ext J
        simp [mem_words]
      rw [wsum, this, Finset.sum_singleton]
      rfl
    rw [e0, pow_zero, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nrm_nonneg _) hw1n 2)
      (by positivity))
  have hLop : ∀ w : Plane → ℂ, Hinf w → nrm (Lop d.κ (d.bs t) (d.cs t) w) ≤ Λ * wsum 2 w :=
    fun w hw => nrm_iterD_Lop_le hb hw (n := 0) (M := M) ((hM t ht).mono (by norm_num))
      (J := []) le_rfl |>.trans (mul_le_mul_of_nonneg_right (by
        rw [hΛ]
        gcongr <;> norm_num) (wsum_nonneg _ _))
  have t2 : ip w1 (Lop d.κ (d.bs t) (d.cs t) w2) ≤ 2 * S * (Λ * W) * (εn + εm) := by
    have h := (le_abs_self _).trans (abs_ip_le (g := Lop d.κ (d.bs t) (d.cs t) w2) (hinf_memLp h1i)
      (hinf_memLp (Lop_hinf hb h2i)))
    have h2 : wsum 2 w2 ≤ (εn + εm) * W := by
      refine (wsum_conv_sub_conv_le n m 2 hm).trans (mul_le_mul_of_nonneg_left ?_ hε0)
      exact mul_le_mul_of_nonneg_left hum3 (by positivity)
    refine h.trans ((mul_le_mul (hw1n.trans hδ0) ((hLop w2 h2i).trans
      (mul_le_mul_of_nonneg_left h2 hΛ0)) (nrm_nonneg _) (by positivity)).trans_eq ?_)
    ring
  have t3 : ip w3 (d.Lv m t) ≤ 4 * S * (Λ * S) * (εn + εm) := by
    have h := (le_abs_self _).trans (abs_ip_le (hinf_memLp h3i) (hinf_memLp hLm))
    have a3 : nrm w3 ≤ (εn + εm) * (4 * S) := by
      have s1 := hinf_memLp (hinf_sub (hinf_conv_mol n hδi) hδi)
      have s2 := hinf_memLp (hinf_sub (hinf_conv_mol m hδi) hδi)
      have s3 : MemLp (fun x => -(mollify (mrho m) δ x - δ x)) 2 volume := s2.neg
      have e1 : w3 = fun x => (mollify (mrho n) δ x - δ x) + -(mollify (mrho m) δ x - δ x) := by
        funext x; rw [hw3]; ring
      have hneg : nrm (fun x => -(mollify (mrho m) δ x - δ x))
          = nrm (fun x => mollify (mrho m) δ x - δ x) :=
        congrArg ENNReal.toReal (eLpNorm_neg (fun x => mollify (mrho m) δ x - δ x) 2 volume)
      have h3 := nrm_add_le s1 s3
      rw [hneg, ← e1] at h3
      have b1 := (nrm_conv_sub_le n hδi).trans
        (mul_le_mul_of_nonneg_left (add_le_add (hδ1 0) (hδ1 1)) (by positivity : (0 : ℝ) ≤ εn))
      have b2 := (nrm_conv_sub_le m hδi).trans
        (mul_le_mul_of_nonneg_left (add_le_add (hδ1 0) (hδ1 1)) (by positivity : (0 : ℝ) ≤ εm))
      linear_combination h3 + b1 + b2
    have a4 : nrm (d.Lv m t) ≤ Λ * S :=
      (hLop _ (d.hinf_v m ht)).trans (mul_le_mul_of_nonneg_left
        ((d.wsum_v_le m 2 ht).trans ((wsum_mono (by norm_num) _).trans hum3)) hΛ0)
    refine h.trans ((mul_le_mul a3 a4 (nrm_nonneg _) (by positivity)).trans_eq ?_)
    ring
  linear_combination 2 * t1 + 2 * t2 + 2 * t3

/-- **The Cauchy property** in `L²`, uniformly in time. -/
lemma exists_cauchy : ∃ Q : ℝ, 0 ≤ Q ∧ ∀ n m, ∀ t ∈ Icc 0 d.T,
    (nrm fun x => d.uJ n [] (t, x) - d.uJ m [] (t, x)) ^ 2
      ≤ Q * (((n : ℝ) + 1)⁻¹ + ((m : ℝ) + 1)⁻¹) := by
  have hT := d.hT
  obtain ⟨C, D, hC, hD, h⟩ := d.exists_cauchy_bound
  refine ⟨D * d.T * Real.exp (C * d.T), by positivity, fun n m t ht => ?_⟩
  set ε : ℝ := ((n : ℝ) + 1)⁻¹ + ((m : ℝ) + 1)⁻¹ with hε
  have hε0 : 0 ≤ ε := by positivity
  set y : ℝ → ℝ := fun t => ‖d.U n t - d.U m t‖ ^ 2 with hy
  have hd : ∀ t ∈ Icc 0 d.T, HasDerivWithinAt y
      (2 * (inner ℂ (d.U n t - d.U m t) (Kop n [] (d.A n t (d.U n t))
        - Kop m [] (d.A m t (d.U m t)))).re) (Icc 0 d.T) t := fun t ht => by
    refine hasDerivWithinAt_norm_sq (x := fun s => d.U n s - d.U m s) ?_
    have h := (d.hasDerivWithinAt_Uw n [] ht).sub (d.hasDerivWithinAt_Uw m [] ht)
    rw [add_sub_add_left_eq_sub] at h
    exact h
  have h00 : (0 : ℝ) ∈ Icc 0 d.T := ⟨le_rfl, hT.le⟩
  have hsub : ∀ t ∈ Icc 0 d.T, ‖d.U n t - d.U m t‖
      = nrm fun x => d.uJ n [] (t, x) - d.uJ m [] (t, x) := fun t ht => by
    have hae : ⇑(d.U n t - d.U m t)
        =ᵐ[volume] fun x => d.uJ n [] (t, x) - d.uJ m [] (t, x) := by
      filter_upwards [Lp.coeFn_sub (d.U n t) (d.U m t), d.coeFn_Uw n ht [], d.coeFn_Uw m ht []]
        with x h1 h2 h3
      rw [h1, Pi.sub_apply, d.U_eq_Uw, d.U_eq_Uw, h2, h3]
    rw [Lp.norm_def, eLpNorm_congr_ae hae]; rfl
  have h0 : y 0 = 0 := by
    have : (fun x => d.uJ n [] (0, x) - d.uJ m [] (0, x)) = 0 := by
      funext x; simp [d.uJ_zero]
    simp only [hy, hsub 0 h00, this, nrm, eLpNorm_zero, ENNReal.toReal_zero]
    norm_num
  have hb := le_gronwall_of_hasDerivWithinAt hC (mul_nonneg hD hε0) hd
    (fun t ht => h n m t ht) ht
  rw [h0, zero_add] at hb
  rw [← hsub t ht]
  refine hb.trans ?_
  have h1 : D * ε * t ≤ D * ε * d.T := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hD hε0)
  have h2 : Real.exp (C * t) ≤ Real.exp (C * d.T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hC)
  refine (mul_le_mul h1 h2 (Real.exp_nonneg _)
    (mul_nonneg (mul_nonneg hD hε0) hT.le)).trans_eq ?_
  ring

end Data

end Magnetic.LinEvo
