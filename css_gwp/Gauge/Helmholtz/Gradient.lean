module

public import css_gwp.Picard.Defs
public import css_gwp.Magnetic.LinearDefs
import css_gwp.Caloric.DivCurl
import css_gwp.Caloric.GeneralMetric.Mollify
import css_gwp.Caloric.CoulombGauge
import css_gwp.Magnetic.Analysis.WeakDeriv.Mollify
import css_gwp.Magnetic.Analysis.WeakDeriv.Approx
import css_gwp.Gauge.Helmholtz.Classes

/-!
# Section 7: the gradient of a divergence free field in `L⁴` with curl in `L²`

The derivatives of the mollifications of the field are a Cauchy sequence in `L²`, by the div-curl
estimate. Their limits are the weak derivatives of the field.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

public section

namespace Magnetic

lemma exists_lp_limit {f : ℕ → Plane → ℝ} (hf : ∀ n, MemLp (f n) 2 volume)
    {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ n m, eLpNorm (f n - f m) 2 volume ≤ δ n + δ m) :
    ∃ g : Plane → ℝ, MemLp g 2 volume ∧
      Tendsto (fun n => eLpNorm (f n - g) 2 volume) atTop (𝓝 0) := by
  have hcau : CauchySeq fun n => (hf n).toLp (f n) := by
    refine EMetric.cauchySeq_iff.2 fun ε hε => ?_
    have h2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hδ.eventually_lt_const h2)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Lp.edist_toLp_toLp]
    refine (h m n).trans_lt ?_
    exact (ENNReal.add_lt_add (hN m hm) (hN n hn)).trans_eq (ENNReal.add_halves ε)
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨G, Lp.memLp G, ?_⟩
  have := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ G).1 hG
  refine this.congr fun n => eLpNorm_congr_ae ?_
  filter_upwards [(hf n).coeFn_toLp] with x hx
  simp [hx]

lemma tendsto_setLIntegral_of_eLpNorm {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    {u : ℕ → Plane → F} {f : Plane → F} (hu : ∀ n, AEStronglyMeasurable (u n - f) volume)
    (h : Tendsto (fun n => eLpNorm (u n - f) p volume) atTop (𝓝 0)) {K : Set Plane}
    (hK : IsCompact K) : Tendsto (fun n => ∫⁻ x in K, ‖u n x - f x‖ₑ) atTop (𝓝 0) := by
  set c : ℝ≥0∞ := (volume.restrict K) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) with hc
  have hctop : c ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ ?_
    · rcases eq_or_ne p 1 with h1 | h1
      · simp [h1]
      · have h2 : (1 : ℝ) ≤ p.toReal := by
          simpa using ENNReal.toReal_mono hp' hp
        rw [ENNReal.toReal_one, sub_nonneg]
        exact one_div_le_one_div_of_le one_pos h2
    · rw [Measure.restrict_apply_univ]
      exact hK.measure_lt_top.ne
  have hb : ∀ n, ∫⁻ x in K, ‖u n x - f x‖ₑ ≤ eLpNorm (u n - f) p volume * c := by
    intro n
    have hm := (hu n).restrict (s := K)
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict K) hp hm
    rw [eLpNorm_one_eq_lintegral_eNorm hm] at h1
    exact h1.trans (mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _)
  have hlim := ENNReal.Tendsto.mul_const (b := c) h (Or.inr hctop)
  rw [zero_mul] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) hb

private lemma contDiff_test (n : ℕ) (x : Plane) :
    ContDiff ℝ ∞ (fun y : Plane => mollifier n (x - y)) ∧
      HasCompactSupport (fun y : Plane => mollifier n (x - y)) :=
  ⟨(contDiff_mollifier n).comp (contDiff_const.sub contDiff_id),
    (hasCompactSupport_mollifier n).comp_homeomorph (Homeomorph.subLeft x)⟩

private lemma curl_moll_eq {B : Fin 2 → Plane → ℝ} (hB : ∀ k, LocallyIntegrable (B k))
    {F : Plane → ℝ} (hcurl : HasWeakCurl B F) (n : ℕ) (x : Plane) :
    fderiv ℝ (moll n (B 1)) x (e 0) - fderiv ℝ (moll n (B 0)) x (e 1) = moll n F x := by
  obtain ⟨hη, hc⟩ := contDiff_test n x
  set η := fun y : Plane => mollifier n (x - y) with hηdef
  have i : ∀ k (v : Plane), Integrable fun y => fderiv ℝ η y v * B k y := fun k v =>
    (hB k).integrable_smul_left_of_hasCompactSupport
      ((hη.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ v)
  have h := hcurl.2 η hη hc
  rw [integral_sub (i 1 _) (i 0 _)] at h
  rw [fderiv_moll_eq_neg_integral (hB 1), fderiv_moll_eq_neg_integral (hB 0), moll_apply]
  simp only [← hηdef, smul_eq_mul]
  have e1 : ∫ y, mollifier n (x - y) * F y = ∫ y, η y * F y := rfl
  rw [e1]
  linarith

private lemma div_moll_eq {B : Fin 2 → Plane → ℝ} (hB : ∀ k, LocallyIntegrable (B k))
    (hdiv : HasWeakDiv B 0) (n : ℕ) (x : Plane) :
    fderiv ℝ (moll n (B 0)) x (e 0) + fderiv ℝ (moll n (B 1)) x (e 1) = 0 := by
  obtain ⟨hη, hc⟩ := contDiff_test n x
  set η := fun y : Plane => mollifier n (x - y) with hηdef
  have i : ∀ k (v : Plane), Integrable fun y => fderiv ℝ η y v * B k y := fun k v =>
    (hB k).integrable_smul_left_of_hasCompactSupport
      ((hη.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ v)
  have h := hdiv.2 η hη hc
  rw [integral_add (i 0 _) (i 1 _)] at h
  simp only [Pi.zero_apply, mul_zero, integral_zero, neg_zero] at h
  rw [fderiv_moll_eq_neg_integral (hB 0), fderiv_moll_eq_neg_integral (hB 1)]
  simp only [← hηdef]
  linarith

/-- A divergence free field in `L⁴` whose curl is in `L²` has weak derivatives in `L²`. -/
theorem exists_weakDeriv_of_div_curl {B : Fin 2 → Plane → ℝ} (hB : ∀ k, MemLp (B k) 4 volume)
    {F : Plane → ℝ} (hF : MemLp F 2 volume) (hdiv : HasWeakDiv B 0) (hcurl : HasWeakCurl B F) :
    ∃ da : Fin 2 → Fin 2 → Plane → ℝ, (∀ j k, HasWeakDeriv univ (e j) (B k) (da j k)) ∧
      ∀ j k, MemLp (da j k) 2 volume := by
  obtain ⟨C, hC⟩ := eLpNorm_grad_le_div_curl
  have hBl : ∀ k, LocallyIntegrable (B k) := fun k => (hB k).locallyIntegrable (by norm_num)
  have hFl : LocallyIntegrable F := hF.locallyIntegrable one_le_two
  set w : ℕ → Fin 2 → Plane → ℝ := fun n k => moll n (B k) with hw
  have hws : ∀ n k, ContDiff ℝ ∞ (w n k) := fun n k => contDiff_moll n (hBl k)
  have hwd : ∀ n k, Differentiable ℝ (w n k) := fun n k => (hws n k).differentiable (by simp)
  have hw4 : ∀ n k, MemLp (w n k) 4 volume := fun n k =>
    memLp_moll (by norm_num) (by norm_num) n (hB k)
  set d : ℕ → Fin 2 → Fin 2 → Plane → ℝ := fun n j k x => fderiv ℝ (w n k) x (e j) with hd
  have hdc : ∀ n j k, Continuous (d n j k) := fun n j k =>
    ((hws n k).continuous_fderiv (by simp)).clm_apply continuous_const
  set δ : ℕ → ℝ≥0∞ := fun n => C * eLpNorm (moll n F - F) 2 volume with hδ
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (tendsto_eLpNorm_moll_sub (E := Plane) one_le_two
      ENNReal.ofNat_ne_top hF) (Or.inr (ENNReal.coe_ne_top (r := C)))
    rwa [mul_zero] at h
  have hkey : ∀ n m, ∑ j, ∑ k, eLpNorm (d n j k - d m j k) 2 volume ≤ δ n + δ m := by
    intro n m
    have h := hC (fun k x => w n k x - w m k x) (fun j k => d n j k - d m j k)
      (fun k => (hw4 n k).sub (hw4 m k)) (fun j k => by
        have h1 := hasWeakDeriv_of_contDiffOn (Ω := univ) isOpen_univ
          (((hws n k).sub (hws m k)).of_le (m := 1) (by exact_mod_cast le_top)).contDiffOn (e j)
        have e1 : (fun x => fderiv ℝ (fun y => w n k y - w m k y) x (e j)) =
            d n j k - d m j k := by
          funext x
          rw [fderiv_fun_sub (hwd n k x) (hwd m k x)]
          rfl
        rw [e1] at h1
        exact h1)
    have ec : (fun x => (d n 0 1 - d m 0 1) x - (d n 1 0 - d m 1 0) x) =
        (moll n F - F) - (moll m F - F) := by
      funext x
      have h1 := curl_moll_eq hBl hcurl n x
      have h2 := curl_moll_eq hBl hcurl m x
      simp only [hd, hw, Pi.sub_apply]
      linarith
    have ed : (fun x => (d n 0 0 - d m 0 0) x + (d n 1 1 - d m 1 1) x) = 0 := by
      funext x
      have h1 := div_moll_eq hBl hdiv n x
      have h2 := div_moll_eq hBl hdiv m x
      simp only [hd, hw, Pi.sub_apply, Pi.zero_apply]
      linarith
    rw [ec, ed, eLpNorm_zero, add_zero] at h
    refine h.trans ?_
    rw [hδ]
    simp only
    rw [← mul_add]
    exact mul_le_mul_right (eLpNorm_sub_le one_le_two) _
  have hcomp : ∀ n m j k, eLpNorm (d n j k - d m j k) 2 volume ≤ δ n + δ m := by
    intro n m j k
    refine le_trans ?_ (hkey n m)
    exact (Finset.single_le_sum (f := fun k => eLpNorm (d n j k - d m j k) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun j => ∑ k, eLpNorm (d n j k - d m j k) 2 volume)
        (fun _ _ => zero_le) (Finset.mem_univ j))
  have hdm : ∀ n j k, MemLp (d n j k) 2 volume := by
    intro n j k
    have hn : ∑ j, ∑ k, eLpNorm (d n j k) 2 volume ≤ C * eLpNorm (moll n F) 2 volume := by
      have h := hC (w n) (d n) (hw4 n) (fun j k => hasWeakDeriv_of_contDiffOn (Ω := univ)
        isOpen_univ ((hws n k).of_le (m := 1) (by exact_mod_cast le_top)).contDiffOn (e j))
      have ec : (fun x => d n 0 1 x - d n 1 0 x) = moll n F := by
        funext x
        exact curl_moll_eq hBl hcurl n x
      have ed : (fun x => d n 0 0 x + d n 1 1 x) = 0 := by
        funext x
        exact div_moll_eq hBl hdiv n x
      rwa [ec, ed, eLpNorm_zero, add_zero] at h
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
    refine lt_of_le_of_lt ((Finset.single_le_sum (f := fun k => eLpNorm (d n j k) 2 volume)
      (fun _ _ => zero_le) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun j => ∑ k, eLpNorm (d n j k) 2 volume)
        (fun _ _ => zero_le) (Finset.mem_univ j))) (hn.trans_lt ?_)
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top
      (memLp_moll (E := Plane) one_le_two ENNReal.ofNat_ne_top n hF).eLpNorm_lt_top
  have hlim : ∀ j k, ∃ g : Plane → ℝ, MemLp g 2 volume ∧
      Tendsto (fun n => eLpNorm (d n j k - g) 2 volume) atTop (𝓝 0) := fun j k =>
    exists_lp_limit (fun n => hdm n j k) hδ0 fun n m => hcomp n m j k
  choose g hg hgt using hlim
  refine ⟨g, fun j k => ?_, hg⟩
  refine HasWeakDeriv.of_forall_isCompact_tendsto ((hBl k).locallyIntegrableOn univ)
    (((hg j k).locallyIntegrable one_le_two).locallyIntegrableOn univ) fun K hK _ => ?_
  refine ⟨fun n => w n k, fun n => d n j k, fun n => hasWeakDeriv_of_contDiffOn (Ω := univ)
    isOpen_univ ((hws n k).of_le (m := 1) (by exact_mod_cast le_top)).contDiffOn (e j), ?_, ?_⟩
  · exact tendsto_setLIntegral_of_eLpNorm (p := 4) (by norm_num) (by norm_num)
      (fun n => (hw4 n k).aestronglyMeasurable.sub (hB k).aestronglyMeasurable)
      (tendsto_eLpNorm_moll_sub (E := Plane) (by norm_num) (by norm_num) (hB k)) hK
  · exact tendsto_setLIntegral_of_eLpNorm (p := 2) one_le_two ENNReal.ofNat_ne_top
      (fun n => (hdm n j k).aestronglyMeasurable.sub (hg j k).aestronglyMeasurable) (hgt j k) hK

end Magnetic
