import LambertDigits.Profiles.Adaptive.BoundedCounterTest
import LambertDigits.Profiles.Adaptive.PoissonSmallExponent

/-! # The truncated centered exponential moment of the actual prime counter -/
noncomputable section
open Filter MeasureTheory ProbabilityTheory Finset Real
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Averages LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical Topology BigOperators NNReal
namespace LambertDigits.Profiles.Adaptive
open DiscreteLaw

/-- Paper: prop:bounded (Proposition F.33), Step 3. The literal bounded test.
-/
def truncatedCenteredExponential (μ q a : ℝ) (k : ℕ) : ℝ :=
  if |(k : ℝ) - μ| ≤ a then exp (q * |(k : ℝ) - μ|) else 0

/-- Paper: prop:bounded (Proposition F.33), Step 3.
-/
theorem truncatedCenteredExponentialBounds (μ q a : ℝ) (hq : 0 ≤ q) (k : ℕ) :
    0 ≤ truncatedCenteredExponential μ q a k ∧
      truncatedCenteredExponential μ q a k ≤ exp (q * a) := by
  unfold truncatedCenteredExponential
  split_ifs with h
  · exact ⟨(exp_pos _).le, exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hq)⟩
  · exact ⟨le_rfl, (exp_pos _).le⟩

/-- Paper: prop:bounded (Proposition F.33), Step 3.
The literal bounded test is dominated by the proved full Poisson moment.
-/
theorem truncatedPoissonExponentialBound {μ q : ℝ} (hμ : 0 ≤ μ) (hq : |q| ≤ 1) (a : ℝ) :
    (∫ k : ℕ, truncatedCenteredExponential μ q a k ∂poissonMeasure ⟨μ, hμ⟩) ≤
      2 * exp (μ * q ^ 2) := by
  rw [← poissonDistributionToMeasure, integralToMeasure]
  change (∑' k : ℕ, poissonWeight μ k * truncatedCenteredExponential μ q a k) ≤ _
  have hpoint (k : ℕ) :
      poissonWeight μ k * truncatedCenteredExponential μ q a k ≤
        poissonWeight μ k * exp (q * |(k : ℝ) - μ|) := by
    apply mul_le_mul_of_nonneg_left _ (poissonWeight_nonneg hμ k)
    unfold truncatedCenteredExponential
    split_ifs <;> first | exact le_rfl | exact (exp_pos _).le
  have hnonneg (k : ℕ) : 0 ≤ poissonWeight μ k * truncatedCenteredExponential μ q a k := by
    apply mul_nonneg (poissonWeight_nonneg hμ k)
    unfold truncatedCenteredExponential
    split_ifs <;> positivity
  have hs := Summable.of_nonneg_of_le hnonneg hpoint (poissonAbsoluteExponentialSummable hμ q)
  exact (hs.tsum_le_tsum hpoint (poissonAbsoluteExponentialSummable hμ q)).trans
    (poissonAbsoluteExponentialBound hμ hq)

namespace Window
open LambertDigits.Arithmetic.Model.PaperParameter (lambda)

/-- Paper: prop:bounded (Proposition F.33), Step 3.
The actual source's truncated counter moment, with its exact coupling cost.
-/
theorem truncatedCounterExponentialBound {B : ℕ} {Y : ℝ} (hY : 2 ≤ Y)
    (C : ArithmeticCoupling Y (lambda Y) 1 (offsets B Y) (primeWindow Y) (0 : Fin 1))
    (j : Offset (offsets B Y)) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (a : ℝ) :
    (sourceSample Y hY).mean (fun n =>
      truncatedCenteredExponential (mu Y) q a
        (count (offsets B Y) (primeWindow Y) n j)) ≤
      2 * exp (mu Y * q ^ 2) + 4 * exp (q * a) / lambda Y ^ 4 := by
  have htest := boundedCounterTest hY C j
    (truncatedCenteredExponential (mu Y) q a) (exp_pos (q * a)).le
    (truncatedCenteredExponentialBounds (mu Y) q a hq)
  have hmodel := truncatedPoissonExponentialBound (q := q) (muNonneg Y)
    (by simpa only [abs_of_nonneg hq] using hq1) a
  apply htest.trans
  have h := add_le_add hmodel (le_refl (exp (q * a) * (4 / lambda Y ^ 4)))
  convert! h using 1 <;> ring

end Window
end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.truncatedCenteredExponentialBounds
#print axioms LambertDigits.Profiles.Adaptive.truncatedPoissonExponentialBound
#print axioms LambertDigits.Profiles.Adaptive.Window.truncatedCounterExponentialBound
