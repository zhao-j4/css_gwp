/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Lemmas

/-!
Excerpt of the file `TauCeti/Analysis/Normed/Operator/Norming.lean` of the library Tau Ceti
(https://github.com/TauCetiProject/TauCeti, tag `v4.37.0-rc2`, commit `36c3a6a1a733`).
This file was changed: only the declarations needed in `strichartz/Classical.lean` are kept.
-/

public section

open Filter Metric Set Topology TopologicalSpace

section Countable

variable {𝕜 E F : Type*} [DenselyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A continuous linear map admits a sequence in the domain unit ball along which the norms
of its values tend to its operator norm. -/
theorem ContinuousLinearMap.exists_seq_norm_apply_tendsto_opNorm (f : E →L[𝕜] F) :
    ∃ v : ℕ → E, (∀ n, ‖v n‖ ≤ 1) ∧ Tendsto (fun n ↦ ‖f (v n)‖) atTop (𝓝 ‖f‖) := by
  have hb : BddAbove ((fun x ↦ ‖f x‖) '' ball 0 1) := by
    refine ⟨‖f‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact f.unit_le_opNorm x (mem_ball_zero_iff.mp hx).le
  obtain ⟨a, -, ha, hamem⟩ := exists_seq_tendsto_sSup
    ((nonempty_ball.mpr zero_lt_one).image (fun x ↦ ‖f x‖)) hb
  choose v hv hav using hamem
  refine ⟨v, fun n ↦ (mem_ball_zero_iff.mp (hv n)).le, ?_⟩
  simpa only [hav, f.sSup_unit_ball_eq_norm] using ha

/-- A norm-separable set of continuous linear maps admits a countable norming set in
the domain unit ball. The same set recovers the norm of every map in the
original set, even if the domain is not separable. -/
theorem TopologicalSpace.IsSeparable.exists_countable_norming
    {s : Set (E →L[𝕜] F)} (hs : IsSeparable s) :
    ∃ t : Set E, t.Countable ∧ t.Nonempty ∧ (∀ x ∈ t, ‖x‖ ≤ 1) ∧
      ∀ f ∈ s, ‖f‖ = sSup ((fun x ↦ ‖f x‖) '' t) := by
  obtain ⟨d, -, hd, hsd⟩ := hs.exists_countable_dense_subset
  obtain ⟨v, hv⟩ := (hd.insert 0).exists_eq_range (insert_nonempty 0 d)
  -- Choose countably many near-norming vectors for each member of a dense sequence.
  choose u hu hlim using fun n ↦ (v n).exists_seq_norm_apply_tendsto_opNorm
  let t : Set E := range (fun p : ℕ × ℕ ↦ u p.1 p.2)
  have ht (n m : ℕ) : u n m ∈ t := mem_range_self (n, m)
  have htunit : ∀ x ∈ t, ‖x‖ ≤ 1 := by
    rintro _ ⟨⟨n, m⟩, rfl⟩
    exact hu n m
  refine ⟨t, countable_range _, range_nonempty _, htunit, ?_⟩
  intro f hf
  let C := sSup ((fun x ↦ ‖f x‖) '' t)
  have hb : BddAbove ((fun x ↦ ‖f x‖) '' t) := by
    refine ⟨‖f‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact f.unit_le_opNorm x (htunit x hx)
  have hC (x : E) (hx : x ∈ t) : ‖f x‖ ≤ C := le_csSup hb (mem_image_of_mem _ hx)
  -- Uniformly bounded tests transfer a norm estimate from the dense sequence to `f`.
  have hdle (n : ℕ) : ‖v n‖ ≤ C + ‖v n - f‖ := by
    apply le_of_tendsto (hlim n)
    filter_upwards [] with m
    calc
      ‖v n (u n m)‖ ≤ ‖f (u n m)‖ + ‖(v n - f) (u n m)‖ := by
        simpa using norm_le_insert' (v n (u n m)) (f (u n m))
      _ ≤ C + ‖v n - f‖ := add_le_add (hC _ (ht n m))
        ((v n - f).unit_le_opNorm _ (hu n m))
  have hfclosure : f ∈ closure (range v) :=
    closure_mono (hv ▸ subset_insert 0 d) (hsd hf)
  have hclosed : IsClosed {g : E →L[𝕜] F | ‖g‖ ≤ C + ‖g - f‖} :=
    isClosed_le continuous_norm (continuous_const.add (continuous_id.sub continuous_const).norm)
  have hfle : ‖f‖ ≤ C := by
    have := closure_minimal (range_subset_iff.mpr hdle) hclosed hfclosure
    simpa using this
  exact le_antisymm hfle (csSup_le ((range_nonempty _).image _) (by
    rintro _ ⟨x, hx, rfl⟩
    exact f.unit_le_opNorm x (htunit x hx)))

end Countable

namespace TauCeti

end TauCeti
