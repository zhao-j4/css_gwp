module

public import css_gwp.Tension.HighDiff.Bounds
public import css_gwp.Caloric.DyadicSmoothing.Tools

/-!
# The difference of the higher order sources: the estimate on a time slice

`‖e^{(s-r)Δ}δ(highSource)(r)‖₂ ≤ s^{-1/2} K E(r)`, where `E` is integrable in `r` over `(0, s)`
uniformly in `s`. For `r < s/2` one integrates by parts, for `r ≥ s/2` one does not.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.HighDiffAux

variable {T r s lam S : ℝ} {A A' : HConn} {φ φ' : HPlane → ℂ} {X : FEConfig}

/-- `g(r) = r^{1/2}‖δ𝐃φ(r)‖₂ + r‖δ𝐃²φ(r)‖₂`. -/
@[expose] noncomputable def gq (A A' : HConn) (φ φ' : HPlane → ℂ) (r : ℝ) : ℝ≥0∞ :=
  parNormDiff A A' 0 1 2 φ φ' r + parNormDiff A A' 0 2 2 φ φ' r

/-- `h(r) = r^{1/2}(‖𝐃²φ(r)‖₂ + ‖𝐃'²φ'(r)‖₂)`. -/
@[expose] noncomputable def hq (A A' : HConn) (φ φ' : HPlane → ℂ) (r : ℝ) : ℝ≥0∞ :=
  parNorm A (-(1 / 2)) 2 2 φ r + parNorm A' (-(1 / 2)) 2 2 φ' r

/-- `H(r) = r^{1/2}‖𝐃φ(r)‖_∞ + r‖𝐃²φ(r)‖_∞`, plus the same for `φ'`. -/
@[expose] noncomputable def bigH (A A' : HConn) (φ φ' : HPlane → ℂ) (r : ℝ) : ℝ≥0∞ :=
  parNorm A 0 1 ⊤ φ r + parNorm A 0 2 ⊤ φ r +
    (parNorm A' 0 1 ⊤ φ' r + parNorm A' 0 2 ⊤ φ' r)

/-- The majorant of the source difference. -/
@[expose] noncomputable def majE (A A' : HConn) (φ φ' : HPlane → ℂ) (a : ℝ≥0∞) (s r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (√s)⁻¹ * ENNReal.ofReal (√r) * gq A A' φ φ' r * ENNReal.ofReal r⁻¹ +
    gq A A' φ φ' r * hq A A' φ φ' r * ENNReal.ofReal r⁻¹ +
    ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) * a +
    gq A A' φ φ' r * bigH A A' φ φ' r * ENNReal.ofReal r⁻¹

/-! ### Powers -/

theorem rpow_neg_half_eq {t : ℝ} (ht : 0 ≤ t) : t ^ (-(1 / 2) : ℝ) = (√t)⁻¹ := by
  rw [Real.rpow_neg ht, Real.sqrt_eq_rpow]

theorem ofReal_inv_le {σ s : ℝ} (hs : 0 < s) (h : s / 2 ≤ σ) :
    ENNReal.ofReal σ⁻¹ ≤ 2 * ENNReal.ofReal (√s)⁻¹ * ENNReal.ofReal (√s)⁻¹ := by
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : σ⁻¹ ≤ (s / 2)⁻¹ := inv_anti₀ (by positivity) h
  have h3 : 2 * (√s)⁻¹ * (√s)⁻¹ = (s / 2)⁻¹ := by
    rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt hs.le, inv_div, div_eq_mul_inv]
  rwa [h3]

theorem ofReal_rpow_neg_half_le {σ s : ℝ} (hs : 0 < s) (h : s / 2 ≤ σ) :
    ENNReal.ofReal (σ ^ (-(1 / 2) : ℝ)) ≤ 2 * ENNReal.ofReal (√s)⁻¹ := by
  have hσ : 0 < σ := lt_of_lt_of_le (by positivity) h
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    rpow_neg_half_eq hσ.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : √s ≤ 2 * √σ := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hσ.le]
    linarith
  have h2 : 0 < √s := Real.sqrt_pos.2 hs
  have h3 : 0 < √σ := Real.sqrt_pos.2 hσ
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ h3 h2, one_mul]
  exact h1

/-! ### The slice estimates -/

theorem sn_delta_one (hr : 0 < r) (k : Fin 2) :
    sn r 2 (fun z => d1 A φ k z - d1 A' φ' k z) ≤
      ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * gq A A' φ φ' r := by
  refine le_ofReal_rpow_mul hr ?_
  refine le_trans ?_ le_self_add
  rw [parNormDiff, show (0 : ℝ) + ((1 : ℕ) : ℝ) / 2 = 1 / 2 by norm_num, d1_eq, d1_eq]
  refine mul_le_mul_right ?_ _
  exact Finset.single_le_sum (f := fun J : Fin 1 → Fin 2 => eLpNorm (fun x : Plane =>
      iterCovD A ex (List.ofFn J) φ (r, x) - iterCovD A' ex (List.ofFn J) φ' (r, x)) 2 volume)
    (a := ![k]) (fun _ _ => zero_le) (Finset.mem_univ ![k])

theorem sn_delta_two (hr : 0 < r) (l k : Fin 2) :
    sn r 2 (fun z => d2 A φ l k z - d2 A' φ' l k z) ≤
      ENNReal.ofReal (r ^ (-(1 : ℝ))) * gq A A' φ φ' r := by
  refine le_ofReal_rpow_mul hr ?_
  refine le_trans ?_ le_add_self
  rw [parNormDiff, show (0 : ℝ) + ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, d2_eq, d2_eq]
  refine mul_le_mul_right ?_ _
  exact Finset.single_le_sum (f := fun J : Fin 2 → Fin 2 => eLpNorm (fun x : Plane =>
      iterCovD A ex (List.ofFn J) φ (r, x) - iterCovD A' ex (List.ofFn J) φ' (r, x)) 2 volume)
    (a := ![l, k]) (fun _ _ => zero_le) (Finset.mem_univ ![l, k])

theorem sn_two_two (hr : 0 < r) (l k : Fin 2) :
    sn r 2 (d2 A φ l k) ≤
      ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * parNorm A (-(1 / 2)) 2 2 φ r := by
  refine le_ofReal_rpow_mul hr ?_
  have h := ofReal_mul_sn_d2_le (r := r) (A := A) (φ := φ) (-(1 / 2)) 2 l k
  rwa [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h

theorem sn_top_one (hr : 0 < r) (k : Fin 2) :
    sn r ⊤ (d1 A φ k) ≤ ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) * parNorm A 0 1 ⊤ φ r := by
  refine le_ofReal_rpow_mul hr ?_
  have h := ofReal_mul_sn_d1_le (r := r) (A := A) (φ := φ) 0 ⊤ k
  rwa [zero_add] at h

theorem sn_top_two (hr : 0 < r) (l k : Fin 2) :
    sn r ⊤ (d2 A φ l k) ≤ ENNReal.ofReal (r ^ (-(1 : ℝ))) * parNorm A 0 2 ⊤ φ r := by
  refine le_ofReal_rpow_mul hr ?_
  have h := ofReal_mul_sn_d2_le (r := r) (A := A) (φ := φ) 0 ⊤ l k
  rwa [zero_add] at h

/-- The estimate of `e^{(s-r)Δ}δ(highSource)(r)`. -/
theorem source_diff_slice : ∃ Cf Cn : ℝ≥0, ∀ (T s r : ℝ) (A A' : HConn) (φ φ' : HPlane → ℂ)
    (B a : ℝ≥0∞) (j : Fin 2),
    ContDiffOn ℝ ∞ A (slab T) → ContDiffOn ℝ ∞ A' (slab T) → ContDiffOn ℝ ∞ φ (slab T) →
    ContDiffOn ℝ ∞ φ' (slab T) → r ∈ Ioo 0 T → r ∈ Ioo 0 s → B ≠ ⊤ → a ≠ ⊤ →
    (∀ k, sn r 2 (d1 A φ k) ≤ B) → (∀ k, sn r 2 (d1 A' φ' k) ≤ B) →
    (∀ k, sn r 4 (d1 A φ k) ≤ ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) * B) →
    (∀ k, sn r 4 (d1 A' φ' k) ≤ ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) * B) →
    (∀ l k, sn r 2 (d2 A φ l k) ≠ ⊤) → (∀ l k, sn r 2 (d2 A' φ' l k) ≠ ⊤) →
    (∀ k, sn r ⊤ (d1 A' φ' k) ≠ ⊤) → (∀ l k, sn r ⊤ (d2 A φ l k) ≠ ⊤) →
    (∀ l, snA r A A' l ≤ a) → gq A A' φ φ' r ≠ ⊤ →
    (∀ k, MemLp (fun x : Plane => srcP A φ k (r, x)) 1 volume) →
    (∀ k, MemLp (fun x : Plane => srcP A' φ' k (r, x)) 1 volume) →
    eLpNorm (heat (s - r) fun x : Plane =>
        (highSource A φ j (r, x) : ℂ) - (highSource A' φ' j (r, x) : ℂ)) 2 volume ≤
      ENNReal.ofReal (√s)⁻¹ *
        ((64 * Cf * (B + 1 + B ^ 2) + 64 * Cn) * majE A A' φ φ' a s r) := by
  obtain ⟨Cf, hfar⟩ := heat_far
  obtain ⟨Cn, hnear⟩ := heat_near
  refine ⟨Cf, Cn, fun T s r A A' φ φ' B a j hA hA' hφ hφ' hrT hr hB ha h12 h12' h14 h14' h22 h22'
    hi1 hi2 hδa hg hP hP' => ?_⟩
  have hr0 : 0 < r := hr.1
  have hs0 : 0 < s := hr.1.trans hr.2
  have hσ : 0 < s - r := sub_pos.2 hr.2
  refine (eLpNorm_heat_source_le hσ j hP hP').trans ?_
  set g := gq A A' φ φ' r with hgdef
  set w := ENNReal.ofReal (√s)⁻¹ with hw
  set ρ := ENNReal.ofReal r⁻¹ with hρ
  set q2 := ENNReal.ofReal (r ^ (-(1 / 2) : ℝ)) with hq2
  set q4 := ENNReal.ofReal (r ^ (-(1 / 4) : ℝ)) with hq4
  have hq1 : ENNReal.ofReal (r ^ (-(1 : ℝ))) = ρ := by rw [hρ, Real.rpow_neg_one]
  have hsq : q2 * q2 = ρ := by
    rw [hq2, ofReal_rpow_mul_rpow hr0, ← hq1]
    norm_num
  have hδ1 : ∀ k, sn r 2 (fun z => d1 A φ k z - d1 A' φ' k z) ≤ q2 * g :=
    fun k => sn_delta_one hr0 k
  have hfin : q2 * g ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg
  have hsum : ∀ (f : Fin 2 → ℝ≥0∞) (c : ℝ≥0∞), (∀ l, f l ≤ c) → ∑ l, f l ≤ 2 * c := by
    intro f c h
    rw [Fin.sum_univ_two, two_mul]
    exact add_le_add (h 0) (h 1)
  -- it suffices to bound each `δP_k`
  suffices key : ∀ k, eLpNorm (heat (s - r)
      fun x : Plane => srcP A φ k (r, x) - srcP A' φ' k (r, x)) 2 volume ≤
      w * ((16 * Cf * (B + 1 + B ^ 2) + 16 * Cn) * majE A A' φ φ' a s r) by
    refine (hsum _ _ fun k => mul_le_mul_right (key k) 2).trans (le_of_eq ?_)
    ring
  intro k
  rcases lt_or_ge r (s / 2) with hcase | hcase
  · have hσ2 : s / 2 ≤ s - r := by linarith
    have hQ : ∀ l, sn r 1 (fluxQ A A' φ φ' l k) ≤ B * (q2 * g) := fun l =>
      (sn_fluxQ_le hA hA' hφ hφ' hrT l k).trans (mul_le_mul' (h12' l) (hδ1 k))
    have hsnA : ∀ l, snA r A A' l ≠ ⊤ := fun l => ne_top_of_le_ne_top ha (hδa l)
    have h14t : ∀ k, sn r 4 (d1 A φ k) ≠ ⊤ := fun k =>
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB) (h14 k)
    have h14t' : ∀ k, sn r 4 (d1 A' φ' k) ≠ ⊤ := fun k =>
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB) (h14' k)
    have h12t : ∀ k, sn r 2 (d1 A' φ' k) ≠ ⊤ := fun k => ne_top_of_le_ne_top hB (h12' k)
    have hδt : ∀ k, sn r 2 (fun z => d1 A φ k z - d1 A' φ' k z) ≠ ⊤ := fun k =>
      ne_top_of_le_ne_top hfin (hδ1 k)
    have hdQ : ∀ l, sn r 1 (fun z => fderiv ℝ (fluxQ A A' φ φ' l k) z (ex l)) ≠ ⊤ := by
      intro l
      refine ne_top_of_le_ne_top ?_ (sn_fderiv_fluxQ_le hA hA' hφ hφ' hrT l k)
      exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (h22' l l) (hδt k),
        ENNReal.mul_ne_top (h12t l) (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
          ⟨h22 l k, h22' l k⟩, ENNReal.mul_ne_top (hsnA l) (h14t k)⟩)⟩
    have hR : sn r 1 (remR A A' φ φ' k) ≤
        2 * (2 * (ρ * (g * hq A A' φ φ' r)) + q4 * (B ^ 2 * a)) := by
      refine (sn_remR_le hA hA' hφ hφ' hrT k).trans (hsum _ _ fun l => ?_)
      have e1 : sn r 2 (fun z => d1 A φ l z - d1 A' φ' l z) * sn r 2 (d2 A φ l k) ≤
          (q2 * g) * (q2 * hq A A' φ φ' r) :=
        mul_le_mul' (hδ1 l) ((sn_two_two hr0 l k).trans (mul_le_mul_right le_self_add _))
      have e2 : sn r 2 (d2 A' φ' l l) * sn r 2 (fun z => d1 A φ k z - d1 A' φ' k z) ≤
          (q2 * hq A A' φ φ' r) * (q2 * g) :=
        mul_le_mul' ((sn_two_two hr0 l l).trans (mul_le_mul_right le_add_self _)) (hδ1 k)
      have e3 : sn r 4 (d1 A' φ' l) * snA r A A' l * sn r 2 (d1 A φ k) ≤ q4 * B * a * B :=
        mul_le_mul' (mul_le_mul' (h14' l) (hδa l)) (h12 k)
      refine (add_le_add (add_le_add e1 e2) e3).trans_eq ?_
      rw [← hsq]
      ring
    have hRt : sn r 1 (remR A A' φ φ' k) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ?_)
        (sn_remR_le hA hA' hφ hφ' hrT k |>.trans (hsum _
          ((q2 * g) * (∑ i, ∑ j, sn r 2 (d2 A φ i j)) +
            (∑ i, ∑ j, sn r 2 (d2 A' φ' i j)) * (q2 * g) + q4 * B * a * B) fun l => ?_))
      · refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨?_, ?_⟩, ?_⟩
        · exact ENNReal.mul_ne_top hfin
            (ENNReal.sum_ne_top.2 fun i _ => ENNReal.sum_ne_top.2 fun j _ => h22 i j)
        · exact ENNReal.mul_ne_top
            (ENNReal.sum_ne_top.2 fun i _ => ENNReal.sum_ne_top.2 fun j _ => h22' i j) hfin
        · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
            ENNReal.ofReal_ne_top hB) ha) hB
      · have hle : ∀ (f : Fin 2 → Fin 2 → ℝ≥0∞) (i j : Fin 2), f i j ≤ ∑ i, ∑ j, f i j :=
          fun f i j => (Finset.single_le_sum (f := f i) (fun _ _ => zero_le)
            (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, f i j)
            (fun _ _ => zero_le) (Finset.mem_univ i))
        exact add_le_add (add_le_add (mul_le_mul' (hδ1 l)
          (hle (fun i j => sn r 2 (d2 A φ i j)) l k))
          (mul_le_mul' (hle (fun i j => sn r 2 (d2 A' φ' i j)) l l) (hδ1 k)))
          (mul_le_mul' (mul_le_mul' (h14' l) (hδa l)) (h12 k))
    have h := hfar T r (s - r) A A' φ φ' k hA hA' hφ hφ' hrT hσ
      (fun l => ne_top_of_le_ne_top (ENNReal.mul_ne_top hB hfin) (hQ l)) hdQ hRt
    refine h.trans ?_
    set t1 := w * ENNReal.ofReal (√r) * g * ρ with ht1
    set t2 := g * hq A A' φ φ' r * ρ with ht2
    set t3 := q4 * a with ht3
    have hE : t1 + t2 + t3 ≤ majE A A' φ φ' a s r := le_self_add
    have hq2r : q2 = ENNReal.ofReal (√r) * ρ := by
      rw [hq2, hρ, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), rpow_neg_half_eq hr0.le,
        ← div_eq_mul_inv, Real.sqrt_div_self]
    have m1 : ENNReal.ofReal (s - r)⁻¹ * ∑ l, sn r 1 (fluxQ A A' φ φ' l k) ≤
        w * (4 * B * t1) := by
      refine (mul_le_mul' (ofReal_inv_le hs0 hσ2) (hsum _ _ hQ)).trans_eq ?_
      rw [ht1, hq2r, ← hw]
      ring
    have m2 : ENNReal.ofReal ((s - r) ^ (-(1 / 2) : ℝ)) * sn r 1 (remR A A' φ φ' k) ≤
        w * (8 * t2 + 4 * B ^ 2 * t3) := by
      refine (mul_le_mul' (ofReal_rpow_neg_half_le hs0 hσ2) hR).trans_eq ?_
      rw [ht2, ht3, ← hw]
      ring
    refine (mul_le_mul_right (add_le_add m1 m2) _).trans ?_
    rw [← mul_add, mul_left_comm]
    refine mul_le_mul_right ?_ w
    have hk : 4 * B * t1 + (8 * t2 + 4 * B ^ 2 * t3) ≤
        16 * (B + 1 + B ^ 2) * (t1 + t2 + t3) := by
      have c1 : 4 * B ≤ 16 * (B + 1 + B ^ 2) :=
        mul_le_mul' (by norm_num) (le_self_add.trans le_self_add)
      have c2 : (8 : ℝ≥0∞) ≤ 16 * (B + 1 + B ^ 2) := by
        refine le_trans (by norm_num : (8 : ℝ≥0∞) ≤ 16 * 1) (mul_le_mul_right ?_ _)
        exact le_add_self.trans le_self_add
      have c3 : 4 * B ^ 2 ≤ 16 * (B + 1 + B ^ 2) := mul_le_mul' (by norm_num) le_add_self
      rw [mul_add, mul_add, add_assoc]
      exact add_le_add (mul_le_mul_left c1 _) (add_le_add (mul_le_mul_left c2 _)
        (mul_le_mul_left c3 _))
    calc (Cf : ℝ≥0∞) * (4 * B * t1 + (8 * t2 + 4 * B ^ 2 * t3))
        ≤ Cf * (16 * (B + 1 + B ^ 2) * majE A A' φ φ' a s r) :=
          mul_le_mul_right (hk.trans (mul_le_mul_right hE _)) _
      _ = 16 * Cf * (B + 1 + B ^ 2) * majE A A' φ φ' a s r := by ring
      _ ≤ _ := mul_le_mul_left le_self_add _
  · have hL := sn_srcP_sub_le hA hA' hφ hφ' hrT k
    set t4 := g * bigH A A' φ φ' r * ρ with ht4
    have hE : t4 ≤ majE A A' φ φ' a s r := le_add_self
    set H := bigH A A' φ φ' r with hH
    have hL2 : sn r 2 (fun z => srcP A φ k z - srcP A' φ' k z) ≤ 4 * (q2 * (g * H * ρ)) := by
      refine hL.trans ((hsum _ (2 * (q2 * (g * H * ρ))) fun l => ?_).trans_eq (by ring))
      have e1 : sn r ⊤ (d2 A φ l k) ≤ ρ * H := by
        rw [← hq1]
        exact (sn_top_two hr0 l k).trans (mul_le_mul_right (le_add_self.trans le_self_add) _)
      have e2 : sn r ⊤ (d1 A' φ' l) ≤ q2 * H :=
        (sn_top_one hr0 l).trans (mul_le_mul_right (le_self_add.trans le_add_self) _)
      have e3 : sn r 2 (fun z => d2 A φ l k z - d2 A' φ' l k z) ≤ ρ * g := by
        rw [← hq1]
        exact sn_delta_two hr0 l k
      refine (add_le_add (mul_le_mul' (hδ1 l) e1) (mul_le_mul' e2 e3)).trans_eq ?_
      ring
    have hfinL : sn r 2 (fun z => srcP A φ k z - srcP A' φ' k z) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun l _ => ?_) hL
      refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ne_top_of_le_ne_top hfin (hδ1 l))
        (hi2 l k), ENNReal.mul_ne_top (hi1 l) ?_⟩
      refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h22 l k, h22' l k⟩) ?_
      exact eLpNorm_sub_le one_le_two
    have hm : MemLp (fun x : Plane => srcP A φ k (r, x) - srcP A' φ' k (r, x)) 2 volume :=
      memLp_of_ne_top two_ne_zero hfinL
    refine (hnear (s - r) _ hσ hm).trans ((mul_le_mul_right hL2 _).trans ?_)
    have h2 : q2 ≤ 2 * w := ofReal_rpow_neg_half_le hs0 hcase
    calc (Cn : ℝ≥0∞) * (4 * (q2 * t4)) ≤ Cn * (4 * (2 * w * t4)) :=
          mul_le_mul_right (mul_le_mul_right (mul_le_mul_left h2 _) _) _
      _ = w * (8 * Cn * t4) := by ring
      _ ≤ _ := by
          refine mul_le_mul_right (mul_le_mul' ?_ hE) w
          exact (mul_le_mul_left (by norm_num : (8 : ℝ≥0∞) ≤ 16) _).trans le_add_self

end Magnetic.HighDiffAux
