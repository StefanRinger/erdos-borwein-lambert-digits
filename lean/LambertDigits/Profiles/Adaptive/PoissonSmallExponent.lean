import LambertDigits.Profiles.Adaptive.PoissonDeviation
import LambertDigits.Profiles.Adaptive.ExponentialGaussianMoment

/-! # The genuine small centered Poisson exponential moments -/
noncomputable section
open Real
open LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical
namespace LambertDigits.Profiles.Adaptive

/-- Paper: prop:bounded (Proposition F.33), Step 3.
The exact Poisson exponential series gives the small centered moment bound.
-/
theorem poissonCenteredExponentialBound {μ q : ℝ} (hμ : 0 ≤ μ) (hq : |q| ≤ 1) :
    (∑' n : ℕ, poissonWeight μ n * exp (q * ((n : ℝ) - μ))) ≤ exp (μ * q ^ 2) := by
  rw [(hasSum_poisson_centered_exponential μ q).tsum_eq]
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hq)) hμ

/-- Paper: prop:bounded (Proposition F.33), Step 3.
The absolute centered Poisson exponential is summable for every real exponent.
-/
theorem poissonAbsoluteExponentialSummable {μ : ℝ} (hμ : 0 ≤ μ) (q : ℝ) :
    Summable (fun n : ℕ => poissonWeight μ n * exp (q * |(n : ℝ) - μ|)) := by
  have hs := (hasSum_poisson_centered_exponential μ q).summable.add
    (hasSum_poisson_centered_exponential μ (-q)).summable
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg (poissonWeight_nonneg hμ n) (exp_pos _).le) _ hs
  intro n
  have h := mul_le_mul_of_nonneg_left
    (exponentialAbsLeSignedSum q ((n : ℝ) - μ)) (poissonWeight_nonneg hμ n)
  simpa only [mul_add] using h

/-- Paper: prop:bounded (Proposition F.33), Step 3.
Both signed moments bound the literal absolute centered Poisson moment.
-/
theorem poissonAbsoluteExponentialBound {μ q : ℝ} (hμ : 0 ≤ μ) (hq : |q| ≤ 1) :
    (∑' n : ℕ, poissonWeight μ n * exp (q * |(n : ℝ) - μ|)) ≤
      2 * exp (μ * q ^ 2) := by
  have hs := (hasSum_poisson_centered_exponential μ q).summable.add
    (hasSum_poisson_centered_exponential μ (-q)).summable
  have hpoint (n : ℕ) :
      poissonWeight μ n * exp (q * |(n : ℝ) - μ|) ≤
        poissonWeight μ n * exp (q * ((n : ℝ) - μ)) +
          poissonWeight μ n * exp ((-q) * ((n : ℝ) - μ)) := by
    simpa only [mul_add] using mul_le_mul_of_nonneg_left
      (exponentialAbsLeSignedSum q ((n : ℝ) - μ)) (poissonWeight_nonneg hμ n)
  have hsum := (poissonAbsoluteExponentialSummable hμ q).tsum_le_tsum hpoint hs
  rw [((hasSum_poisson_centered_exponential μ q).summable).tsum_add
    (hasSum_poisson_centered_exponential μ (-q)).summable] at hsum
  have hpos := poissonCenteredExponentialBound hμ hq
  have hneg := poissonCenteredExponentialBound hμ (by simpa only [abs_neg] using hq : |-q| ≤ 1)
  simp only [neg_sq] at hneg
  linarith

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.poissonCenteredExponentialBound
#print axioms LambertDigits.Profiles.Adaptive.poissonAbsoluteExponentialSummable
#print axioms LambertDigits.Profiles.Adaptive.poissonAbsoluteExponentialBound
