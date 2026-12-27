module

public import css_gwp.Picard.ConnBounds.Basic

/-!
# The fields of the previous iterate and the potentials of one step of the iteration

Bounds by the energies of order `N` of the charge density, the Gauss tension field and the flux, and
the estimates for the two parts of the new magnetic potential (Lemma C.5 and Proposition C.3).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

public section

namespace Magnetic.AffineBounds

/-- `x² ≤ M` implies `x ≤ M + 1`. -/
theorem le_succ_of_sq_le {x : ℝ≥0∞} {M : ℝ≥0} (h : x ^ 2 ≤ M) : x ≤ ((M + 1 : ℝ≥0) : ℝ≥0∞) := by
  refine le_of_sq_le_sq (h.trans ?_)
  rw [← ENNReal.coe_pow, ENNReal.coe_le_coe]
  exact le_self_add.trans (le_self_pow₀ le_add_self two_ne_zero)

/-- The covariant derivatives of a space-time field, on the slices of the open slab. -/
theorem iterCovD_spConn_slice {T t : ℝ} {a : Pot} {f : HPlane → ℂ}
    (ha : ∀ k, ContDiffOn ℝ ∞ (a k) (slab T)) (hf : ContDiffOn ℝ ∞ f (slab T))
    (ht : t ∈ Ioo 0 T) (J : List (Fin 2)) :
    (fun x : Plane => iterCovD (spConn a) ex J f (t, x)) =
      iterCovD (conn (a.at t)) e J fun x => f (t, x) := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    funext x
    have hsm : ContDiffOn ℝ ∞ (iterCovD (spConn a) ex J f) (slab T) := by
      refine contDiffOn_iterCovD (isOpen_slab_picard T) ?_ hf ex J
      unfold spConn
      exact ContDiffOn.sum fun k _ => (ha k).smul contDiffOn_const
    change covD (spConn a) (ex j) (iterCovD (spConn a) ex J f) (t, x) =
      covD (conn (a.at t)) (e j) (iterCovD (conn (a.at t)) e J fun x => f (t, x)) x
    rw [← ih]
    unfold covD
    rw [fderiv_slice_slab hsm ht x j, spConn_ex, conn_apply_basis]
    rfl

/-- Sum of the absolute values of the coefficients. -/
theorem norm_sum_le_finsupp {ι : Type*} (c : ι →₀ ℂ) (f : ι → Plane → ℂ) {B : ℝ≥0∞}
    (h : ∀ p ∈ c.support, eLpNorm (f p) 2 volume ≤ B) :
    eLpNorm (fun x => c.sum fun p w => w * f p x) 2 volume ≤ (∑ p ∈ c.support, ‖c p‖ₑ) * B := by
  have e1 : (fun x => c.sum fun p w => w * f p x) = ∑ p ∈ c.support, c p • f p := by
    funext x
    simp [Finsupp.sum, Finset.sum_apply]
  rw [e1, Finset.sum_mul]
  refine (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun p hp => ?_)
  rw [eLpNorm_const_smul]
  exact mul_le_mul' le_rfl (h p hp)

/-- The charge density, the Gauss tension field of the data and the flux `K` are bounded by the
energies of order `N`. -/
theorem field_bounds (N : ℕ) (hN : 3 ≤ N) : ∃ C : ℝ≥0 → ℝ≥0, ∀ (M : ℝ≥0) (T : ℝ)
    (X₀ : FEConfig) (aI : Fin 2 → Plane → ℝ) (φI : Plane → ℂ) (a : Pot) (φ : HPlane → ℂ),
    0 < T → IsBackground X₀ → IsAffinePath T X₀ a φ → covEnergy N (conn aI) φI ≤ M →
    (∀ t ∈ Icc 0 T, magEnergy N (a.at t) (sl φ t) ≤ M) →
    (∀ n ≤ N, gradNorm n 2 (gaussI aI φI) ≤ C M) ∧
    (∀ t ∈ Icc 0 T, ∀ n ≤ N, gradNorm n 2 (fun x => chargeField φ (t, x)) ≤ C M) ∧
    (∀ t ∈ Ioo 0 T, ∀ n, n + 1 ≤ N → ∀ j,
      gradNorm n 2 (fun x => fluxK a φ j (t, x)) ≤ C M) := by
  obtain ⟨Cs, hCs⟩ := magEnergy_sup
  obtain ⟨Cρ, hρ⟩ := eLpNorm_iterD_charge_le N
  choose Ct hCt using tame_product_cov
  have hflux : ∀ (L : List (Fin 2)) (j : Fin 2), ∃ c : List (Fin 2) × List (Fin 2) →₀ ℂ,
      (∀ p ∈ c.support, p.1.length + p.2.length = L.length + 1) ∧
      ∀ (Ω : Set HPlane) (a : Pot) (φ : HPlane → ℂ), IsOpen Ω → (∀ k, ContDiffOn ℝ ∞ (a k) Ω) →
        ContDiffOn ℝ ∞ φ Ω → ∀ z ∈ Ω, ((iterD ex L (fluxK a φ j) z : ℝ) : ℂ) =
          c.sum fun p w =>
            w * (conj (iterCovD (spConn a) ex p.1 φ z) * iterCovD (spConn a) ex p.2 φ z) :=
    fun L j => iterate_flux_deriv L j
  choose c hcl hc using hflux
  set W : ℝ≥0 := ∑ n ∈ Finset.range N, ∑ J : Fin n → Fin 2, ∑ j,
    ∑ p ∈ (c (List.ofFn J) j).support, ‖c (List.ofFn J) j p‖₊ with hW
  set Cm : ℝ≥0 := ∑ m ∈ Finset.range (N + 1), Ct m with hCm
  set B : ℝ≥0 → ℝ≥0 := fun M => 2 * Cm * (Cs M + 4 * (M + 1)) * (M + 1) with hB
  set D : ℝ≥0 → ℝ≥0 := fun M => M + 1 + Cρ (M + 1) (Cs M) + W * B M with hD
  refine ⟨fun M => 2 ^ N * D M, fun M T X₀ aI φI a φ hT hX₀ hp hG hen => ?_⟩
  have hpow : ∀ n ≤ N, ∀ x : ℝ≥0∞, x ≤ D M → 2 ^ n * x ≤ ((2 ^ N * D M : ℝ≥0) : ℝ≥0∞) := by
    intro n hn x hx
    rw [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
    exact mul_le_mul' (pow_le_pow_right₀ one_le_two hn) hx
  have hM1 : ((M + 1 : ℝ≥0) : ℝ≥0∞) ≤ D M := by
    rw [ENNReal.coe_le_coe, hD]; exact le_self_add.trans le_self_add
  have has : ∀ t ∈ Icc 0 T, ∀ k, ContDiff ℝ ∞ (a.at t k) := by
    intro t ht k
    have h1 : ContDiff ℝ ∞ fun x => (a k (t, x) - X₀.a k x) + X₀.a k x :=
      ((hp.a k).slice hT t ht).1.add (hX₀.smooth_a k)
    simp only [sub_add_cancel] at h1
    exact h1
  have hφs : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (sl φ t) := by
    intro t ht
    have h1 : ContDiff ℝ ∞ fun x => (φ (t, x) - X₀.φ x) + X₀.φ x :=
      (hp.φ.slice hT t ht).1.add hX₀.smooth_φ
    simp only [sub_add_cancel] at h1
    exact h1
  have hsup : ∀ t ∈ Icc 0 T, eLpNorm (sl φ t) ⊤ volume ≤ Cs M := by
    intro t ht
    refine (hCs M (a.at t) (sl φ t) (has t ht) (hφs t ht) ?_).1
    rw [ENNReal.ofReal_coe_nnreal]
    refine le_trans ?_ (hen t ht)
    exact add_le_add le_rfl (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc le_rfl hN))
  have hjet : ∀ t ∈ Icc 0 T, ∀ n, 1 ≤ n → n ≤ N →
      jetNorm (fun J => iterCovD (conn (a.at t)) e J (sl φ t)) n 2 ≤ ((M + 1 : ℝ≥0) : ℝ≥0∞) := by
    intro t ht n h1 h2
    refine le_succ_of_sq_le (le_trans ?_ (hen t ht))
    refine le_add_left (Finset.single_le_sum
      (f := fun n => jetNorm (fun J => iterCovD (conn (a.at t)) e J (sl φ t)) n 2 ^ 2)
      (fun _ _ => zero_le) (Finset.mem_Icc.2 ⟨h1, h2⟩))
  refine ⟨fun n hn => ?_, fun t ht n hn => ?_, fun t ht n hn j => ?_⟩
  · have h1 : gradNorm n 2 (gaussI aI φI) ≤ ((M + 1 : ℝ≥0) : ℝ≥0∞) := by
      refine le_succ_of_sq_le (le_trans ?_ hG)
      refine le_add_right (le_add_left ?_)
      exact Finset.single_le_sum
        (f := fun n => gradNorm n 2 (gaussTension φI (curv (conn aI) (e 0) (e 1))) ^ 2)
        (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
    exact h1.trans (ENNReal.coe_le_coe.2 ((ENNReal.coe_le_coe.1 hM1).trans
      (le_mul_of_one_le_left zero_le (one_le_pow₀ one_le_two))))
  · refine (gradNorm_le_of_forall (B := (D M : ℝ≥0∞)) fun L hL => ?_).trans
      (hpow n hn _ le_rfl)
    rcases eq_or_ne L [] with rfl | hL0
    · refine le_trans (le_succ_of_sq_le (le_trans ?_ (hen t ht))) hM1
      exact le_self_add
    · refine (hρ (a.at t) (sl φ t) (M + 1) (Cs M) (has t ht) (hφs t ht) (hsup t ht)
        (fun I h1 h2 => ?_) L (List.length_pos_of_ne_nil hL0) (hL ▸ hn)).trans
        (ENNReal.coe_le_coe.2 (le_add_self.trans le_self_add))
      refine le_trans ?_ (hjet t ht I.length h1 h2)
      have h := Finset.single_le_sum (f := fun J : Fin I.length → Fin 2 =>
        eLpNorm (iterCovD (conn (a.at t)) e (List.ofFn J) (sl φ t)) 2 volume)
        (fun _ _ => zero_le) (Finset.mem_univ I.get)
      simpa only [jetNorm, List.ofFn_get] using h
  · refine (gradNorm_le_of_forall (B := (D M : ℝ≥0∞)) fun L hL => ?_).trans
      (hpow n (by omega) _ le_rfl)
    have htI := Ioo_subset_Icc_self ht
    have haS : ∀ k, ContDiffOn ℝ ∞ (a k) (slab T) := hp.contDiffOn_a hX₀
    have hφS : ContDiffOn ℝ ∞ φ (slab T) := hp.contDiffOn_φ hX₀
    have hKS : ContDiffOn ℝ ∞ (fluxK a φ j) (slab T) := by
      obtain ⟨K, hK, he⟩ := (IsAffinePath.fields hT hX₀ hp).2.2.2.2.2.2.1 j
      exact (hK.1.mono (slab_subset_closed T)).congr he
    rw [← iterD_ex_slice hKS ht L]
    have e1 : eLpNorm (fun x : Plane => iterD ex L (fluxK a φ j) (t, x)) 2 volume =
        eLpNorm (fun x => (c L j).sum fun p w => w *
          (conj (iterCovD (conn (a.at t)) e p.1 (sl φ t) x) *
            iterCovD (conn (a.at t)) e p.2 (sl φ t) x)) 2 volume := by
      have h0 : ∀ x : Plane, ((iterD ex L (fluxK a φ j) (t, x) : ℝ) : ℂ) =
          (c L j).sum fun p w => w * (conj (iterCovD (conn (a.at t)) e p.1 (sl φ t) x) *
            iterCovD (conn (a.at t)) e p.2 (sl φ t) x) := by
        intro x
        rw [hc L j (slab T) a φ (isOpen_slab_picard T) haS hφS (t, x) ⟨ht, mem_univ x⟩]
        refine Finsupp.sum_congr fun p _ => ?_
        rw [show iterCovD (spConn a) ex p.1 φ (t, x) = _ from
            congrFun (iterCovD_spConn_slice haS hφS ht p.1) x,
          show iterCovD (spConn a) ex p.2 φ (t, x) = _ from
            congrFun (iterCovD_spConn_slice haS hφS ht p.2) x]
        rfl
      simp only [← h0]
      refine eLpNorm_congr_norm_ae ?_ ?_ (Eventually.of_forall fun x => by simp)
      · exact (contDiff_slice_slab (contDiffOn_iterD (isOpen_slab_picard T) hKS ex L)
          ht).continuous.aestronglyMeasurable
      · exact (Complex.continuous_ofReal.comp (contDiff_slice_slab
          (contDiffOn_iterD (isOpen_slab_picard T) hKS ex L) ht).continuous).aestronglyMeasurable
    rw [e1]
    have hsm : ∀ p : List (Fin 2), Continuous (iterCovD (conn (a.at t)) e p (sl φ t)) := fun p =>
      (contDiff_iterCovD_conn (has t htI) (hφs t htI) p).continuous
    refine (norm_sum_le_finsupp (c L j) (fun p x =>
      conj (iterCovD (conn (a.at t)) e p.1 (sl φ t) x) *
        iterCovD (conn (a.at t)) e p.2 (sl φ t) x) (B := (B M : ℝ≥0∞))
      fun p hp' => ?_).trans ?_
    · have hlen := hcl L j p hp'
      have hm : p.1.length + p.2.length ≤ N := by omega
      have hm1 : 1 ≤ p.1.length + p.2.length := by omega
      have hfin : ∀ n, 1 ≤ n → n ≤ p.1.length + p.2.length →
          jetNorm (fun J => iterCovD (conn (a.at t)) e J (sl φ t)) n 2 < ⊤ := fun n h1 h2 =>
        (hjet t htI n h1 (h2.trans hm)).trans_lt ENNReal.coe_lt_top
      have h := hCt _ (a.at t) (a.at t) (sl φ t) (sl φ t) p.1 p.2 rfl (has t htI) (has t htI)
        (hφs t htI) (hφs t htI) hfin hfin
      have e2 : eLpNorm (fun x => conj (iterCovD (conn (a.at t)) e p.1 (sl φ t) x) *
            iterCovD (conn (a.at t)) e p.2 (sl φ t) x) 2 volume =
          eLpNorm (fun x => iterCovD (conn (a.at t)) e p.1 (sl φ t) x *
            iterCovD (conn (a.at t)) e p.2 (sl φ t) x) 2 volume :=
        eLpNorm_congr_norm_ae
          ((Complex.continuous_conj.comp (hsm p.1)).mul (hsm p.2)).aestronglyMeasurable
          ((hsm p.1).mul (hsm p.2)).aestronglyMeasurable
          (Eventually.of_forall fun x => by simp)
      rw [e2]
      refine h.trans ?_
      have hCle : Ct (p.1.length + p.2.length) ≤ Cm :=
        Finset.single_le_sum (f := Ct) (fun _ _ => zero_le) (Finset.mem_range.2 (by omega))
      have h1 := add_le_add (hsup t htI) (hjet t htI 1 le_rfl (by omega))
      have h2 := hjet t htI _ hm1 hm
      refine (mul_le_mul' (ENNReal.coe_le_coe.2 hCle)
        (add_le_add (mul_le_mul' h1 h2) (mul_le_mul' h1 h2))).trans ?_
      simp only [← ENNReal.coe_add, ← ENNReal.coe_mul, ENNReal.coe_le_coe, hB]
      rw [← two_mul]
      have h3 : Cs M + (M + 1) ≤ Cs M + 4 * (M + 1) :=
        add_le_add le_rfl (le_mul_of_one_le_left zero_le (by norm_num))
      calc Cm * (2 * ((Cs M + (M + 1)) * (M + 1)))
          = 2 * Cm * (Cs M + (M + 1)) * (M + 1) := by ring
        _ ≤ _ := by gcongr
    · have hsum : ∑ p ∈ (c L j).support, ‖c L j p‖ₑ ≤ (W : ℝ≥0∞) := by
        simp only [eNorm_eq_nnNorm, ← ENNReal.ofNNReal_finsetSum, ENNReal.coe_le_coe, hW]
        have hLn : L = List.ofFn (fun i : Fin L.length => L.get i) := (List.ofFn_get L).symm
        have hmem : L.length ∈ Finset.range N := Finset.mem_range.2 (by omega)
        refine le_trans ?_ (Finset.single_le_sum (f := fun n => ∑ J : Fin n → Fin 2, ∑ j,
          ∑ p ∈ (c (List.ofFn J) j).support, ‖c (List.ofFn J) j p‖₊) (fun _ _ => zero_le) hmem)
        refine le_trans ?_ (Finset.single_le_sum (f := fun J : Fin L.length → Fin 2 => ∑ j,
          ∑ p ∈ (c (List.ofFn J) j).support, ‖c (List.ofFn J) j p‖₊) (fun _ _ => zero_le)
          (Finset.mem_univ L.get))
        rw [List.ofFn_get]
        exact Finset.single_le_sum (f := fun j => ∑ p ∈ (c L j).support, ‖c L j p‖₊)
          (fun _ _ => zero_le) (Finset.mem_univ j)
      refine (mul_le_mul' hsum le_rfl).trans ?_
      rw [← ENNReal.coe_mul, ENNReal.coe_le_coe]
      exact le_add_self

end Magnetic.AffineBounds
