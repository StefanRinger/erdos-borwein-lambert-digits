import LambertDigits.Partial.GaussianModel
import LambertDigits.Partial.OriginalNaturalLaws

/-! # The actual ternary Gaussian natural laws

The half-density criterion is discharged with the proved fixed-character
mismatch estimate. Every arithmetic object remains the original Gaussian
ideal-divisor coefficient or its actual Lambert value. Analytic providers
are explicit here and discharged in LambertDigits.Distribution.
-/

noncomputable section
open Filter Finset LambertDigits.Applications.Classical
open scoped Classical NumberField BigOperators Topology
namespace LambertDigits.Partial

variable (hHalf : HalfPolynomialCorrelationSource)
  (hTransfer : LambertDigits.Primes.SiegelWalfisz.powersBlockTransfer)
  (hQuotient : LambertDigits.Primes.SiegelWalfisz.smallLQuotientBound)
include hHalf hTransfer hQuotient

/-- Paper: cor:galois-ternary (Corollary G.6), all original
Gaussian counting, circle and natural word laws in every base 3^r,
with positive mass for every word and no exceptional scale set.
-/
theorem gaussianOriginalNaturalLaws (r : ℕ) (hr : 1 ≤ r) :
    OriginalNaturalLaws gaussianData r := by
  obtain ⟨C_AS, _, hLaw⟩ := halfOriginalNaturalLaws hHalf
  apply hLaw gaussianData gaussianDataDensity 1 (by norm_num) ?_ r (by omega)
  simpa only [gaussianDataActiveSet] using gaussianMismatchDominatesLog hTransfer hQuotient 1 C_AS

/-- Paper: cor:galois-ternary (Corollary G.6), the actual marked
Gaussian hitting laws hold on every real scale and for every retained class modulus.
-/
theorem gaussianOriginalJointCounting (r : ℕ) (hr : 1 ≤ r) :
    ∀ R : ℕ, 0 < R → LambertDigits.Pairs.Arithmetic.OriginalJointCountingLaw gaussianData r R atTop :=
  (gaussianOriginalNaturalLaws hHalf hTransfer hQuotient r hr).jointCounting

/-- Paper: cor:galois-ternary (Corollary G.6), the circle law of
the actual Gaussian ideal Lambert value in base 3^r at all real scales.
-/
theorem gaussianCircleEveryScale (r : ℕ) (hr : 1 ≤ r) :
    Tendsto (LambertDigits.Binary.phaseEmpirical (3 ^ r) 1 0
      (idealLambertValue GaussianNumberField ((3 ^ r : ℕ) : ℝ))) atTop
      (𝓝 (gaussianData.circleLaw r 0)) := by
  have hB : 2 ≤ 3 ^ r := (by norm_num : 2 ≤ (3 : ℕ)).trans
    (by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hr)
  have hphase : 0 < LambertDigits.Binary.phasePeriod r 1 := by rw [gaussianPhasePeriod]; decide
  have hh := (gaussianOriginalNaturalLaws hHalf hTransfer hQuotient r hr).allScale 0 hphase
  simpa only [gaussianDataSeries _ hB, gaussianPhasePeriod] using hh

/-- Paper: cor:galois-ternary (Corollary G.6), every word of the
actual Gaussian ideal Lambert value has positive natural frequency,
equal to the original Poisson model cylinder mass.
-/
theorem gaussianWordNatural (r : ℕ) (hr : 1 ≤ r) (L v : ℕ)
    (hv : v < (3 ^ r) ^ L) :
    0 < gaussianWordMass r L v ∧
      Tendsto (LambertDigits.Binary.wordNaturalFrequency (3 ^ r)
        (idealLambertValue GaussianNumberField ((3 ^ r : ℕ) : ℝ)) L v) atTop
        (𝓝 (gaussianWordMass r L v)) := by
  have hB : 2 ≤ 3 ^ r := (by norm_num : 2 ≤ (3 : ℕ)).trans
    (by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hr)
  have hh := originalPositiveWordNatural gaussianData
    (gaussianOriginalNaturalLaws hHalf hTransfer hQuotient r hr) L v hv
  simpa only [gaussianDataSeries _ hB, gaussianMeanWordMass r hr L v] using hh

/-- Paper: cor:galois-ternary (Corollary G.6), the actual Gaussian
ideal Lambert value is not normal in any of the bases 3^r, r>=1.
-/
theorem gaussianNotNormal (r : ℕ) (hr : 1 ≤ r) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (3 ^ r)
      (idealLambertValue GaussianNumberField ((3 ^ r : ℕ) : ℝ)) := by
  have hB : 2 ≤ 3 ^ r := (by norm_num : 2 ≤ (3 : ℕ)).trans
    (by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hr)
  simpa only [gaussianDataSeries _ hB] using
    (gaussianOriginalNaturalLaws hHalf hTransfer hQuotient r hr).notNormal

end LambertDigits.Partial
