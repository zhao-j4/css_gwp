module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# The pointwise and the numerical inequality in the estimate of the source
-/

public section

namespace Magnetic.RoughC

/-- The pointwise bound of the integrand by products of functions whose norms are controlled. -/
lemma pointwise {η n δ u b0 b1 p p' g g' P D Q R i : ℝ} (hη : 0 ≤ η) (hn : 0 ≤ n)
    (hnδ : n ≤ δ) (hu : 0 ≤ u) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hp : 0 ≤ p) (hp' : 0 ≤ p')
    (hg : p ≤ g + 2) (hg' : p' ≤ g' + 2) (hg0 : 0 ≤ g) (hg0' : 0 ≤ g') (hup : u ≤ p + p')
    (hP : 0 ≤ P) (hD : D ≤ P) (hQ : 0 ≤ Q) (hR : R ≤ Q)
    (hi : n ≠ 0 → i = 1) (hi0 : 0 ≤ i) :
    η ^ 2 * (u * (b0 + b1) * P + u * (b0 + b1) ^ 2 * (1 + p + p') +
          (u + (b0 + b1)) ^ 2 * (1 + p + p') ^ 2) +
        η * n * (u * D + u * (b0 + b1) * (1 + p + p') + (b0 + b1) * R) ≤
      (η * u) * (η * b0) * P + (η * u) * (η * b1) * P +
        18 * (25 * (η * u) ^ 2 + ((η * u) * g) ^ 2 + ((η * u) * g') ^ 2 +
          (25 * (η * b0) ^ 2 + ((η * b0) * g) ^ 2 + ((η * b0) * g') ^ 2) +
          (25 * (η * b1) ^ 2 + ((η * b1) * g) ^ 2 + ((η * b1) * g') ^ 2)) +
        δ * ((η * u) * P) +
        δ * ((η * u) * (5 * (i * b0) + b0 * g + b0 * g' + (5 * (i * b1) + b1 * g + b1 * g'))) +
        δ * ((η * b0) * Q + (η * b1) * Q) := by
  have hδ : 0 ≤ δ := hn.trans hnδ
  set β := b0 + b1 with hβ
  have hβ0 : 0 ≤ β := add_nonneg hb0 hb1
  set ρ := 1 + p + p' with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρg : ρ ≤ 5 + g + g' := by linarith
  have huρ : u ≤ ρ := by linarith
  have h2 : η ^ 2 * (u * β ^ 2 * ρ) ≤ η ^ 2 * ((u + β) ^ 2 * ρ ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    calc u * β ^ 2 * ρ ≤ ρ * β ^ 2 * ρ := by gcongr
      _ = β ^ 2 * ρ ^ 2 := by ring
      _ ≤ (u + β) ^ 2 * ρ ^ 2 := by
          gcongr
          linarith
  have h3 : η ^ 2 * ((u + β) ^ 2 * ρ ^ 2) ≤
      9 * (25 * (η * u) ^ 2 + ((η * u) * g) ^ 2 + ((η * u) * g') ^ 2 +
          (25 * (η * b0) ^ 2 + ((η * b0) * g) ^ 2 + ((η * b0) * g') ^ 2) +
          (25 * (η * b1) ^ 2 + ((η * b1) * g) ^ 2 + ((η * b1) * g') ^ 2)) := by
    have e1 : (u + β) ^ 2 ≤ 3 * (u ^ 2 + b0 ^ 2 + b1 ^ 2) := by
      rw [hβ]
      nlinarith [sq_nonneg (u - b0), sq_nonneg (u - b1), sq_nonneg (b0 - b1)]
    have e2 : ρ ^ 2 ≤ 3 * (25 + g ^ 2 + g' ^ 2) := by
      refine (pow_le_pow_left₀ hρ0 hρg 2).trans ?_
      nlinarith [sq_nonneg (5 - g), sq_nonneg (5 - g'), sq_nonneg (g - g')]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul e1 e2 (sq_nonneg _) (by positivity))
      (sq_nonneg η)).trans_eq ?_
    ring
  have h4 : η * n * (u * D) ≤ δ * ((η * u) * P) := by
    calc η * n * (u * D) ≤ η * n * (u * P) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hu) (mul_nonneg hη hn)
      _ ≤ η * δ * (u * P) := by gcongr
      _ = _ := by ring
  have h5 : η * n * (u * β * ρ) ≤
      δ * ((η * u) * (5 * (i * b0) + b0 * g + b0 * g' + (5 * (i * b1) + b1 * g + b1 * g'))) := by
    by_cases hn0 : n = 0
    · rw [hn0, mul_zero, zero_mul]
      positivity
    rw [hi hn0, one_mul, one_mul]
    have e : 5 * b0 + b0 * g + b0 * g' + (5 * b1 + b1 * g + b1 * g') = β * (5 + g + g') := by
      rw [hβ]
      ring
    rw [e]
    calc η * n * (u * β * ρ) = n * ((η * u) * (β * ρ)) := by ring
      _ ≤ δ * ((η * u) * (β * (5 + g + g'))) := by gcongr
  have h6 : η * n * (β * R) ≤ δ * ((η * b0) * Q + (η * b1) * Q) := by
    calc η * n * (β * R) ≤ η * n * (β * Q) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR hβ0) (mul_nonneg hη hn)
      _ ≤ η * δ * (β * Q) := by gcongr
      _ = _ := by
          rw [hβ]
          ring
  have h1 : η ^ 2 * (u * β * P) = (η * u) * (η * b0) * P + (η * u) * (η * b1) * P := by
    rw [hβ]
    ring
  rw [mul_add (η ^ 2), mul_add (η ^ 2), mul_add (η * n), mul_add (η * n)]
  linarith

/-- The arithmetic of the last step: absorb the linear terms into the dissipation. -/
lemma absorb {c1 c2 k Z a b c d : ℝ} (hc1 : 0 ≤ c1) (hZ : 0 ≤ Z) (hk : 0 ≤ k) :
    k * (c1 * Z + c2 * √Z * (a + b + (c + d))) ≤
      (a ^ 2 + b ^ 2 + (c ^ 2 + d ^ 2)) / 2 + (c1 + 2 * c2 ^ 2) * (1 + k) ^ 2 * Z := by
  have h : ∀ x : ℝ, k * c2 * √Z * x ≤ x ^ 2 / 2 + k ^ 2 * c2 ^ 2 * Z / 2 := fun x => by
    have h1 := sq_nonneg (x - k * c2 * √Z)
    have h2 : (k * c2 * √Z) ^ 2 = k ^ 2 * c2 ^ 2 * Z := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hZ]
    nlinarith
  have h3 : c1 * k * Z ≤ c1 * (1 + k) ^ 2 * Z := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc1) hZ
    nlinarith
  have h4 : 2 * c2 ^ 2 * k ^ 2 * Z ≤ 2 * c2 ^ 2 * (1 + k) ^ 2 * Z := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hZ
    exact pow_le_pow_left₀ hk (by linarith) 2
  nlinarith [h a, h b, h c, h d]

end Magnetic.RoughC
