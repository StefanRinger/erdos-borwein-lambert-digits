import LambertDigits.Partial.GaussianNatural
import LambertDigits.Partial.QuadraticCharacterLaws
import LambertDigits.Distribution.GaussianDistance
import LambertDigits.Distribution.HalfCases

/-! # Closed natural laws of the original Gaussian ideal Lambert series -/

noncomputable section
open Filter LambertDigits.Applications.Classical LambertDigits.Partial
open scoped Classical NumberField Topology
namespace LambertDigits.Distribution

/-- Paper: cor:galois-ternary (Corollary G.6), all original
Gaussian counting, circle and natural word laws in every base 3^r. Every analytic provider is discharged.
-/
theorem gaussianOriginalNaturalLaws (r : ℕ) (hr : 1 ≤ r) :
    OriginalNaturalLaws gaussianData r :=
  LambertDigits.Partial.gaussianOriginalNaturalLawsOfCharacter halfPolynomialCorrelation
    LambertDigits.Primes.SiegelWalfisz.powers_block_transfer_without_additional_assumption LambertDigits.Primes.SiegelWalfisz.small_l_quotient_bound r hr

/-- Paper: cor:galois-ternary (Corollary G.6), the actual marked
Gaussian hitting laws on every real scale and for every retained class modulus.
-/
theorem gaussianOriginalJointCounting (r : ℕ) (hr : 1 ≤ r) :
    ∀ R : ℕ, 0 < R → LambertDigits.Pairs.Arithmetic.OriginalJointCountingLaw gaussianData r R atTop :=
  (gaussianOriginalNaturalLaws r hr).jointCounting

/-- Paper: cor:galois-ternary (Corollary G.6), the natural circle
law of the actual Gaussian ideal Lambert value at every real scale.
-/
theorem gaussianCircleEveryScale (r : ℕ) (hr : 1 ≤ r) :
    Tendsto (LambertDigits.Binary.phaseEmpirical (3 ^ r) 1 0
      (idealLambertValue GaussianNumberField ((3 ^ r : ℕ) : ℝ))) atTop
      (𝓝 (gaussianData.circleLaw r 0)) :=
  LambertDigits.Partial.gaussianCircleEveryScale halfPolynomialCorrelation
    LambertDigits.Primes.SiegelWalfisz.powers_block_transfer_without_additional_assumption LambertDigits.Primes.SiegelWalfisz.small_l_quotient_bound r hr

/-- Paper: cor:galois-ternary (Corollary G.6), every word of the
actual Gaussian ideal Lambert value has positive natural frequency,
equal to the original Poisson model cylinder mass.
-/
theorem gaussianWordNatural (r : ℕ) (hr : 1 ≤ r) (L v : ℕ)
    (hv : v < (3 ^ r) ^ L) :
    0 < gaussianWordMass r L v ∧
      Tendsto (LambertDigits.Binary.wordNaturalFrequency (3 ^ r)
        (idealLambertValue GaussianNumberField ((3 ^ r : ℕ) : ℝ)) L v) atTop
        (𝓝 (gaussianWordMass r L v)) :=
  LambertDigits.Partial.gaussianWordNatural halfPolynomialCorrelation
    LambertDigits.Primes.SiegelWalfisz.powers_block_transfer_without_additional_assumption LambertDigits.Primes.SiegelWalfisz.small_l_quotient_bound r hr L v hv

/-- Paper: cor:galois-ternary (Corollary G.6), the actual Gaussian
ideal Lambert value is not normal in any base 3^r, r>=1.
-/
theorem gaussianNotNormal (r : ℕ) (hr : 1 ≤ r) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (3 ^ r)
      (idealLambertValue GaussianNumberField ((3 ^ r : ℕ) : ℝ)) :=
  LambertDigits.Partial.gaussianNotNormal halfPolynomialCorrelation
    LambertDigits.Primes.SiegelWalfisz.powers_block_transfer_without_additional_assumption LambertDigits.Primes.SiegelWalfisz.small_l_quotient_bound r hr

end LambertDigits.Distribution
