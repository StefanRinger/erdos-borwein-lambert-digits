import LambertDigits.Foundations.Analytic.RealOutsideStatistics
import LambertDigits.Foundations.Analytic.RealAdditiveCenter

/-! literal real additive statistics. Literal additive the corresponding statement over all real
scales, real source sizes, unchanged window and common rounded center.
-/
noncomputable section
open Finset Filter Real
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential.PaperVariance
open scoped Classical BigOperators Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:rest, lem:var (Lemma F.2), all five omitted-prime
statistics over the literal real additive source. Lambda is exactly loglogY;
the all-prime datum is used only to specify which primes are counted. -/
theorem realAdditiveOmittedPrimeStatistics :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop,
      ∃ hN : 2 * (LambertDigits.Foundations.Entropy.frameworkModulus (LambertDigits.Arithmetic.Model.PaperParameter.D Y) : ℝ) ≤
        LambertDigits.Arithmetic.Model.PaperParameter.N Y,
      RealOutsideStatisticsAt (D := LambertDigits.Arithmetic.Model.PaperParameter.D Y) additivePrimeCountData
        (LambertDigits.Foundations.Entropy.ExampleParameters.primeWindowSet Y)
        (LambertDigits.Foundations.Entropy.framework_modulus_pos (LambertDigits.Arithmetic.Model.PaperParameter.D Y)) hN
        (LambertDigits.Arithmetic.Model.PaperParameter.nu Y) C (realAdditiveVarianceCenter Y) := by
  obtain ⟨C₀, hC₀, hmean⟩ := realAdditiveOutsideCenterBound
  refine ⟨2 * C₀ + 30, by positivity, ?_⟩
  filter_upwards [hmean, realAdditiveSampleAdmissible, realAdditiveVarianceCutSize,
    realAdditiveVariancePrimeBoundary,
    LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto.eventually_ge_atTop (C₀ + 1)]
      with Y hσ hN hsize hboundary hν
  refine ⟨hN, ?_⟩
  have hh := realOutsideStatisticsAtOfFinite additivePrimeCountData
    (LambertDigits.Foundations.Entropy.ExampleParameters.primeWindowSet Y)
    (LambertDigits.Foundations.Entropy.framework_modulus_pos (LambertDigits.Arithmetic.Model.PaperParameter.D Y)) hN
    (realFrameModulusPrimeSupport (LambertDigits.Arithmetic.Model.PaperParameter.D Y)) hsize
    (LambertDigits.Arithmetic.Model.PaperParameter.nu Y) C₀ hC₀ hν hσ hboundary
  simpa only [realAdditiveVariancePrimes, realAdditiveVarianceMean,
    realAdditiveVarianceCenter] using hh

end LambertDigits.Foundations.Analytic
