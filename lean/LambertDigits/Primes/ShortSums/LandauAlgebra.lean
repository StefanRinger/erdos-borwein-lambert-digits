import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The quantitative three-four-one contradiction calculation

A purely real calculation. The analytic hypotheses are not asserted
here; in particular, this is not a proof of a zero-free region.
-/

namespace LambertDigits.Primes.ShortSums

/-- For a=7δ, the leading pole coefficients 3 and 4 leave a gap
1/(14δ). After multiplication by δ, the error must be strictly smaller. -/
theorem landau341_contradiction
    {δ d E P D₀ D₁ D₂ : ℝ}
    (hδ : 0 < δ) (hd : 0 < d) (hdhi : d ≤ 8 * δ)
    (h₀ : D₀ ≤ 1 / (7 * δ) + P)
    (h₁ : D₁ ≤ E - 1 / d) (h₂ : D₂ ≤ E)
    (h341 : 0 ≤ 3 * D₀ + 4 * D₁ + D₂)
    (hbudget : δ * (5 * E + 3 * P) < 1 / 14) : False := by
  have hrec : 1 / (8 * δ) ≤ 1 / d := one_div_le_one_div_of_le hd hdhi
  have hgap : 3 * (1 / (7 * δ)) - 4 * (1 / (8 * δ)) =
      -(1 / (14 * δ)) := by
    field_simp [ne_of_gt hδ]
    <;> ring
  have herror : 1 / (14 * δ) ≤ 5 * E + 3 * P := by linarith
  have hmul := mul_le_mul_of_nonneg_left herror hδ.le
  have heq : δ * (1 / (14 * δ)) = 1 / 14 := by
    field_simp [ne_of_gt hδ]
  rw [heq] at hmul
  exact (not_lt_of_ge hmul) hbudget

#print axioms landau341_contradiction

end LambertDigits.Primes.ShortSums
