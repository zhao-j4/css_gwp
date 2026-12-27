module

public import css_gwp.Difference.Defs
public import css_gwp.Magnetic.Parabolic.Norms
import css_gwp.Caloric.GradientSmoothing
import css_gwp.Caloric.SmoothExt
import css_gwp.Caloric.DyadicSmoothing.Tools
import css_gwp.Magnetic.MagneticInterpolation
import css_gwp.Magnetic.Analysis.CovJet
import css_gwp.Magnetic.Covariant.Iterated
import css_gwp.Caloric.MagneticPotential.Linfty

/-!
# Section 10, the commutator: the norms of the fields of a caloric extension

The norms of `𝐃^{(n+1)}φ` and `𝐃^{(n+2)}φ` which occur in the estimate of the commutator, with the
weight `s^{(n+1)/2}`, are bounded in `L²_{ds/s}` and at `s = S`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

/-- `s^{(n+1)/2} (‖𝐃^{(n+1)}φ‖_∞ + ‖𝐃^{(n+2)}φ‖₂ + ‖𝐃^{(n+1)}φ‖₂)`. -/
@[expose] noncomputable def commWeight (B : HConn) (n : ℕ) (ψ : HPlane → ℂ) (s : ℝ) : ℝ≥0∞ :=
  parNorm B 0 (n + 1) ⊤ ψ s + parNorm B (-(1 / 2)) (n + 2) 2 ψ s + parNorm B 0 (n + 1) 2 ψ s

/-- Agmon's inequality for the covariant derivatives of a smooth field on the plane. -/
private theorem comm_agmon (n : ℕ) : ∃ C : ℝ≥0, ∀ (a : Plane → Plane →L[ℝ] ℝ) (u : Plane → ℂ),
    ContDiff ℝ ∞ a → ContDiff ℝ ∞ u →
    (∀ m ∈ Finset.range 3, planeNorm a (n + 1 + m) 2 u < ⊤) →
    planeNorm a (n + 1) ⊤ u ≤
      C * (planeNorm a (n + 1) 2 u ^ (1 / 2 : ℝ) * planeNorm a (n + 3) 2 u ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC⟩ := magnetic_agmon
  refine ⟨2 ^ (n + 1) * C, fun a u ha hu hfin => ?_⟩
  have hsm : ∀ L : List (Fin 2), ContDiff ℝ ∞ (iterCovD a e L u) := fun L =>
    contDiffOn_univ.1 (contDiffOn_iterCovD isOpen_univ ha.contDiffOn hu.contDiffOn e L)
  have hword : ∀ J : Fin (n + 1) → Fin 2,
      eLpNorm (iterCovD a e (List.ofFn J) u) ⊤ volume ≤
        C * (planeNorm a (n + 1) 2 u ^ (1 / 2 : ℝ) * planeNorm a (n + 3) 2 u ^ (1 / 2 : ℝ)) := by
    intro J
    set f := iterCovD a e (List.ofFn J) u with hf
    have hjet : ∀ m : ℕ, jetNorm (fun L => iterCovD a e L f) m 2 ≤ planeNorm a (n + 1 + m) 2 u := by
      intro m
      unfold jetNorm planeNorm
      have hsplit : ∀ K : Fin m → Fin 2, iterCovD a e (List.ofFn K) f =
          iterCovD a e (List.ofFn (Fin.append K J)) u := by
        intro K
        rw [List.ofFn_fin_append, iterCovD_append]
      have hlen : m + (n + 1) = n + 1 + m := by omega
      simp only [hsplit]
      have hinj : Function.Injective fun K : Fin m → Fin 2 => Fin.append K J := by
        intro K K' h
        funext i
        simpa using congrFun h (Fin.castAdd (n + 1) i)
      rw [← Finset.sum_image (f := fun I : Fin (m + (n + 1)) → Fin 2 =>
        eLpNorm (iterCovD a e (List.ofFn I) u) 2 volume) hinj.injOn]
      refine (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq ?_
      rw [hlen]
    have hmem : MemHA a 2 f (fun L => iterCovD a e L f) := by
      refine ⟨isCovJet_of_contDiff ha (hsm _) 2, fun m hm => ?_⟩
      exact (hjet m).trans_lt (hfin m (Finset.mem_range.2 (by omega)))
    have haloc : MemLpLoc a 2 := fun K hK => by
      have : IsFiniteMeasure (volume.restrict K) := ⟨by
        rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
      obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn ha.continuous.continuousOn
      exact MemLp.of_bound ha.continuous.aestronglyMeasurable b
        (ae_restrict_of_forall_mem hK.measurableSet hb)
    refine (hC a f _ haloc hmem).trans ?_
    rw [mul_assoc]
    refine mul_le_mul' le_rfl (mul_le_mul' (ENNReal.rpow_le_rpow ?_ (by norm_num))
      (ENNReal.rpow_le_rpow (hjet 2) (by norm_num)))
    exact Finset.single_le_sum (f := fun I : Fin (n + 1) → Fin 2 =>
      eLpNorm (iterCovD a e (List.ofFn I) u) 2 volume) (fun _ _ => zero_le) (Finset.mem_univ J)
  refine (Finset.sum_le_sum fun J _ => hword J).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-- **Smoothing for the commutator**: the weighted norms `commWeight` of a caloric extension are
bounded in `L²_{ds/s}` and at `s = S`, with a constant depending on `lam`, `S` and `n`. -/
theorem comm_flow_bound {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (n : ℕ) : ∃ C : ℝ≥0,
    ∀ (X : FEConfig) (B : HConn) (ψ : HPlane → ℂ), IsSmoothExt lam S X B ψ →
    scaleNorm (Ioo 0 S) 2 (commWeight B n ψ) ≤ C ∧ commWeight B n ψ S ≤ C := by
  have hsm := covD_smoothing
  choose Cm hCm using hsm
  obtain ⟨Cs, hCs⟩ := covD_strichartz (p := ⊤) (by exact ENNReal.ofNat_lt_top)
  obtain ⟨Ca, hCa⟩ := comm_agmon n
  set D₀ : ℝ≥0∞ := ENNReal.ofReal (2 * S ^ (-(1 / 2) : ℝ)) with hD₀
  have hD₀t : D₀ ≠ ⊤ := ENNReal.ofReal_ne_top
  set q : ℝ≥0∞ := ENNReal.ofReal (√S) with hq
  have hqt : q ≠ ⊤ := ENNReal.ofReal_ne_top
  set E : ℝ≥0∞ := Ca * (Cm n * D₀ + Cm (n + 2) * D₀) + Cm (n + 1) * D₀ + q * (Cm n * D₀) with hE
  set K : ℝ≥0∞ := Cs * D₀ + Ca * (Cm (n - 1) * D₀ + Cm (n + 1) * D₀) + Cm n * D₀ +
    Cm n * D₀ * q with hK
  have hfin : ∀ (c : ℝ≥0) (m : ℕ), (c : ℝ≥0∞) * (Cm m * D₀) ≠ ⊤ := fun c m =>
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hD₀t)
  have hfin' : ∀ m : ℕ, (Cm m : ℝ≥0∞) * D₀ ≠ ⊤ := fun m =>
    ENNReal.mul_ne_top ENNReal.coe_ne_top hD₀t
  have hCat : (Ca : ℝ≥0∞) * (Cm n * D₀ + Cm (n + 2) * D₀) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2 ⟨hfin' _, hfin' _⟩)
  have hEt : E ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hCat, hfin' _⟩,
    ENNReal.mul_ne_top hqt (hfin' _)⟩
  have hKt : K ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hD₀t, ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.add_ne_top.2 ⟨hfin' _, hfin' _⟩)⟩, hfin' _⟩,
    ENNReal.mul_ne_top (hfin' _) hqt⟩
  refine ⟨(E + K).toNNReal, fun X B ψ h => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.2 ⟨hEt, hKt⟩)]
  obtain ⟨S', hSS', h'⟩ := h.exists_longer hlam
  obtain ⟨hS', -, hF, hDφ, -⟩ := h'.basic hlam
  obtain ⟨T, hT, hf₀⟩ := h'.flow
  have hf : IsCaloricFlow S' X B ψ := hf₀.mono hT.le
  have hD : ∑ j, eLpNorm (X.Dφ j) 2 volume ≤ D₀ := by
    refine hDφ.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ zero_le_two))
    exact Real.rpow_le_rpow_of_nonpos hS hSS'.le (by norm_num)
  have h2 : -((2 : ℝ≥0∞)⁻¹).toReal = -(1 / 2 : ℝ) := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  set H : ℕ → ℝ → ℝ≥0∞ := fun m => parNorm B (-(1 / 2)) m 2 ψ with hH
  have hHm : ∀ (m : ℕ) (α : ℝ) (k : ℕ) (p : ℝ≥0∞),
      AEMeasurable (parNorm B α k p ψ) (volume.restrict (Ioo 0 S)) := fun _ α k p =>
    (aemeasurable_parNorm hf.ym.smooth hf.smooth α k p).mono_set (Ioo_subset_Ioo_right hSS'.le)
  have hsm' : ∀ m : ℕ, supNorm (Ioo 0 S') (H (m + 1)) ≤ Cm m * D₀ ∧
      scaleNorm (Ioo 0 S) 2 (H (m + 2)) ≤ Cm m * D₀ := by
    intro m
    have h1 := hCm m S' X B ψ 2 hS' hf hF le_rfl
    rw [h2] at h1
    have h3 := h1.trans (mul_le_mul' le_rfl hD)
    exact ⟨le_self_add.trans h3,
      (scaleNorm_mono_set (Ioo_subset_Ioo_right hSS'.le) _ _).trans (le_add_self.trans h3)⟩
  have hsup : ∀ m : ℕ, ∀ s ∈ Ioc 0 S, H (m + 1) s ≤ Cm m * D₀ := fun m s hs =>
    (le_supNorm (g := H (m + 1)) (I := Ioo 0 S') ⟨hs.1, hs.2.trans_lt hSS'⟩).trans (hsm' m).1
  -- Agmon
  have hag : ∀ s ∈ Ioc 0 S, parNorm B 0 (n + 1) ⊤ ψ s ≤ Ca * (H (n + 1) s + H (n + 3) s) := by
    intro s hs
    have hsT : s ∈ Ioo 0 S' := ⟨hs.1, hs.2.trans_lt hSS'⟩
    have ha : ContDiff ℝ ∞ (sliceA B s) := contDiff_sliceA hf.ym.smooth hsT
    have hu : ContDiff ℝ ∞ (fun x : Plane => ψ (s, x)) := contDiff_slice hf.smooth hsT
    have hpn : ∀ (α : ℝ) (k : ℕ) (p : ℝ≥0∞), parNorm B α k p ψ s =
        ENNReal.ofReal (s ^ (α + k / 2)) * planeNorm (sliceA B s) k p (fun x => ψ (s, x)) := by
      intro α k p
      unfold parNorm planeNorm
      refine congrArg _ (Finset.sum_congr rfl fun J _ => ?_)
      refine congrArg (fun g => eLpNorm g p volume) (funext fun x => ?_)
      exact iterCovD_slice hf.ym.smooth hf.smooth hsT _ x
    have hfinite : ∀ m ∈ Finset.range 3,
        planeNorm (sliceA B s) (n + 1 + m) 2 (fun x => ψ (s, x)) < ⊤ := by
      intro m _
      have h1 : H (n + 1 + m) s < ⊤ := by
        have := hsup (n + m) s hs
        rw [show n + m + 1 = n + 1 + m by omega] at this
        exact this.trans_lt (hfin' _).lt_top
      rw [hH] at h1
      simp only [hpn] at h1
      refine lt_top_iff_ne_top.2 fun htop => ?_
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hs.1 _)).ne'] at h1
      exact lt_irrefl _ h1
    have hA := hCa _ _ ha hu hfinite
    have hw : ∀ x y : ℝ≥0∞, ENNReal.ofReal (s ^ (0 + ((n + 1 : ℕ) : ℝ) / 2)) *
          (x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ)) =
        (ENNReal.ofReal (s ^ (-(1 / 2) + ((n + 1 : ℕ) : ℝ) / 2)) * x) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal (s ^ (-(1 / 2) + ((n + 3 : ℕ) : ℝ) / 2)) * y) ^ (1 / 2 : ℝ) := by
      intro x y
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hs.1 _),
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hs.1 _), ← Real.rpow_mul hs.1.le,
        ← Real.rpow_mul hs.1.le, mul_mul_mul_comm,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _), ← Real.rpow_add hs.1]
      congr 3
      push_cast
      ring
    rw [hpn]
    refine (mul_le_mul' le_rfl hA).trans ?_
    rw [mul_left_comm, hw]
    refine mul_le_mul' le_rfl ((rpow_half_mul_le _ _).trans_eq ?_)
    simp only [hH, hpn]
  -- the third term
  have h3 : ∀ s ∈ Ioc 0 S, parNorm B 0 (n + 1) 2 ψ s = ENNReal.ofReal (√s) * H (n + 1) s := by
    intro s hs
    simp only [hH, parNorm]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_add hs.1]
    congr 3
    ring
  have hSm : S ∈ Ioc 0 S := ⟨hS, le_rfl⟩
  constructor
  · -- the `L²_{ds/s}` norm
    have t1 : scaleNorm (Ioo 0 S) 2 (parNorm B 0 (n + 1) ⊤ ψ) ≤
        Cs * D₀ + Ca * (Cm (n - 1) * D₀ + Cm (n + 1) * D₀) := by
      cases n with
      | zero =>
        have h1 := hCs S' X B ψ hS' hf hF
        rw [ENNReal.inv_top, ENNReal.toReal_zero, neg_zero] at h1
        exact ((scaleNorm_mono_set (Ioo_subset_Ioo_right hSS'.le) _ _).trans
          (h1.trans (mul_le_mul' le_rfl hD))).trans le_self_add
      | succ k =>
        refine le_trans ?_ le_add_self
        rw [Nat.add_sub_cancel]
        refine (scaleNorm_mono measurableSet_Ioo (g := fun s => (Ca : ℝ≥0∞) *
          (H (k + 2) s + H (k + 4) s)) (hHm 0 _ _ _) fun s hs => ?_).trans ?_
        · exact hag s (Ioo_subset_Ioc_self hs)
        exact (scaleNorm_const_mul_le Ca ((hHm 0 _ _ _).add (hHm 0 _ _ _))).trans
          (mul_le_mul' le_rfl ((scaleNorm_add_le one_le_two _ _).trans
            (add_le_add (hsm' k).2 (hsm' (k + 2)).2)))
    have t2 : scaleNorm (Ioo 0 S) 2 (H (n + 2)) ≤ Cm n * D₀ := (hsm' n).2
    have t3 : scaleNorm (Ioo 0 S) 2 (parNorm B 0 (n + 1) 2 ψ) ≤ Cm n * D₀ * q := by
      have hm : AEMeasurable (fun s : ℝ => ENNReal.ofReal (√s)) (volume.restrict (Ioo 0 S)) := by
        fun_prop
      have hc : (Cm n : ℝ≥0∞) * D₀ = ((Cm n * D₀.toNNReal : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hD₀t]
      refine (scaleNorm_mono measurableSet_Ioo (g := fun s => (Cm n : ℝ≥0∞) * D₀ *
        ENNReal.ofReal (√s)) (hHm 0 _ _ _) fun s hs => ?_).trans ?_
      · rw [h3 s (Ioo_subset_Ioc_self hs), mul_comm]
        exact mul_le_mul' (hsup n s (Ioo_subset_Ioc_self hs)) le_rfl
      rw [hc]
      refine (scaleNorm_const_mul_le _ hm).trans_eq ?_
      rw [scaleNorm_two_sqrt hS.le]
    refine le_trans ?_ (le_add_self (a := K) (b := E))
    refine (scaleNorm_add_le one_le_two _ _).trans ?_
    refine (add_le_add (scaleNorm_add_le one_le_two _ _) le_rfl).trans ?_
    exact add_le_add (add_le_add t1 t2) t3
  · -- at `s = S`
    refine le_trans ?_ (le_self_add (a := E) (b := K))
    refine add_le_add (add_le_add ?_ ?_) ?_
    · exact (hag S hSm).trans (mul_le_mul' le_rfl (add_le_add (hsup n S hSm)
        (hsup (n + 2) S hSm)))
    · exact hsup (n + 1) S hSm
    · rw [h3 S hSm]
      exact mul_le_mul' le_rfl (hsup n S hSm)

end Magnetic
