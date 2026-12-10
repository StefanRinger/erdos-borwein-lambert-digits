import LambertDigits.Pairs.FixedGap.HighFrequencies
import LambertDigits.Pairs.FixedGap.LowFrequencies
import LambertDigits.Pairs.FixedGap.ErrorBudget

/-! # The complete uniform fixed-gap progression law -/

noncomputable section
open Filter Finset
open scoped BigOperators Classical Topology

namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Arithmetic.Model

set_option backward.isDefEq.respectTransparency false

/-- Paper: lem:sg-progressions (Lemma C.2), the complete genuine
uniform progression estimate at every sufficiently large real scale.
Only the already closed fully active AS interface remains as a visible parameter. -/
theorem uniformProgressionLaw (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) : UniformProgressionLaw := by
  obtain ⟨K, R, H, hK, hR, hH, hlow⟩ := lowFrequencyProgressionBudget
  obtain ⟨a, A, ha, hA, hhigh⟩ := highFrequencyProgressionEstimate hAS
  intro c t d b hb m
  obtain ⟨C, hC, hbudget⟩ := lowFrequencyErrorBudget K R (recordedShiftConstant d m) H
    hK hR (recordedShiftConstantPositive d m) hH
  refine ⟨C+1, by linarith, ?_⟩
  filter_upwards [hlow d b hb m, hhigh d b hb m, hbudget,
    highFrequencyErrorBudget ha hA, eventually_gt_atTop (0 : ℝ)]
      with u hlowu hhighu hbudgetu hhighbudget hu
  intro W hW hWQ hWbound s
  let α : ℂ := (((W : ℝ) / u : ℝ) : ℂ)
  let S : ℂ := ∑ n ∈ initialClass u W (naturalResidue W s),
    trueLowPart d b m (LambertDigits.Collision.L₀ u) n
  let pD : ℂ := (centralMass u * classFactor d b m s W u : ℝ)
  have hl : ‖α*S-pD‖ ≤ C*centralMass u*relativeErrorRate u :=
    (hlowu W hW hWQ hWbound s).trans (hbudgetu W hWbound)
  have hh : ‖α*((progressionCount d b m s W u : ℂ)-S)‖ ≤
      centralMass u*relativeErrorRate u := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (W : ℝ) / u)]
    exact (hhighu W hW hWbound s).trans hhighbudget
  calc
    |(W : ℝ)*progressionMass d b m s W u-
        centralMass u*classFactor d b m s W u| =
      ‖(((W : ℝ)*progressionMass d b m s W u-
        centralMass u*classFactor d b m s W u : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖α*((progressionCount d b m s W u : ℂ)-S)+(α*S-pD)‖ := by
      congr 1
      dsimp only [α, pD, progressionMass]
      push_cast
      ring
    _ ≤ ‖α*((progressionCount d b m s W u : ℂ)-S)‖ + ‖α*S-pD‖ := norm_add_le _ _
    _ ≤ centralMass u*relativeErrorRate u + C*centralMass u*relativeErrorRate u :=
      add_le_add hh hl
    _ = (C+1)*centralMass u*relativeErrorRate u := by ring

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.uniformProgressionLaw
