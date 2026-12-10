import LambertDigits.Applications.Extensions.CarryPhaseDensities
import LambertDigits.Applications.Extensions.Assumptions

/-! Original phase moments bounded by the actual full
summable first-moment contract, for the later Fourier tail. -/

noncomputable section
open scoped Classical BigOperators
namespace LambertDigits.Applications.Extensions

/-- Paper: prop:carry-phase-d4 (Proposition D.2), each actual
phase-weighted mark mass is nonnegative and dominated by the full
two-phase weighted mass at the same original mark. -/
theorem d4PhaseWeightedDensityBounds (u a : ℕ) :
    0 ≤ (u : ℝ) * d4MarkDensity u (a % 2) ∧
      (u : ℝ) * d4MarkDensity u (a % 2) ≤
        (u : ℝ) * (d4MarkDensity u 0 + d4MarkDensity u 1) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg u) (d4MarkDensityNonnegative _ _), ?_⟩
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg u)
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases ha with ha | ha <;> rw [ha]
  · exact le_add_of_nonneg_right (d4MarkDensityNonnegative u 1)
  · exact le_add_of_nonneg_left (d4MarkDensityNonnegative u 0)

/-- Paper: prop:carry-phase-d4 (Proposition D.2), every actual
source-phase first moment is summable under the true full mark-moment
contract; no divergent totalized sum is used. -/
theorem d4PhaseMomentSummable (hMoment : D4FullMarkMomentBound d4MarkDensity)
    (a : ℕ) : Summable (fun u : ℕ => (u : ℝ) * d4MarkDensity u (a % 2)) :=
  Summable.of_nonneg_of_le (fun u => (d4PhaseWeightedDensityBounds u a).1)
    (fun u => (d4PhaseWeightedDensityBounds u a).2) hMoment.1

/-- Paper: prop:carry-phase-d4 (Proposition D.2), every actual
phase first moment is at most the same full original mark moment. -/
theorem d4PhaseMomentLe (hMoment : D4FullMarkMomentBound d4MarkDensity)
    (a : ℕ) : (∑' u : ℕ, (u : ℝ) * d4MarkDensity u (a % 2)) ≤ d4MarkMoment := by
  exact (d4PhaseMomentSummable hMoment a).tsum_le_tsum
    (fun u => (d4PhaseWeightedDensityBounds u a).2) hMoment.1

end LambertDigits.Applications.Extensions
