import LambertDigits.Partial.QuadraticCharacterLaws
import LambertDigits.Distribution.GaussianDistance
import LambertDigits.Distribution.HalfCases

/-! # Closed analytic assembly for an actual quadratic split-prime character

Only the concrete arithmetic identification remains. No existence of the
character is asserted for a general quadratic field in this module.
-/

noncomputable section
open Filter LambertDigits.Applications.Classical LambertDigits.Partial
open scoped Classical NumberField Topology
universe u
namespace LambertDigits.Distribution

variable (K : Type u) [Field K] [NumberField K]

/-- Paper: cor:galois-ternary (Corollary G.6), all original natural
laws for actual quadratic K, with all analytical providers discharged and
only the explicit split-prime/character identification retained.
-/
theorem quadraticCharacterOriginalNaturalLaws (hdegree : Module.finrank ℚ K = 2)
    {m : ℕ} (hm : 0 < m) (χ : DirichletCharacter ℂ m) (hχ : χ.IsQuadratic)
    (B : ℝ) (hactive : ∀ p : ℕ, p.Prime → B < (p : ℝ) →
      (p ∈ idealCompletelySplitPrimes K ↔ χ (p : ZMod m) = 1))
    (r : ℕ) (hr : 1 ≤ r) :
    OriginalNaturalLaws (quadraticIdealData K hdegree) r :=
  LambertDigits.Partial.quadraticCharacterOriginalNaturalLaws K hdegree halfPolynomialCorrelation
    LambertDigits.Primes.SiegelWalfisz.powers_block_transfer_without_additional_assumption LambertDigits.Primes.SiegelWalfisz.small_l_quotient_bound
    hm χ hχ B hactive r hr

/-- Paper: cor:galois-ternary (Corollary G.6), the actual quadratic
Lambert circle law on every real scale under the explicit arithmetic identification.
-/
theorem quadraticCharacterCircleEveryScale (hdegree : Module.finrank ℚ K = 2)
    {m : ℕ} (hm : 0 < m) (χ : DirichletCharacter ℂ m) (hχ : χ.IsQuadratic)
    (B : ℝ) (hactive : ∀ p : ℕ, p.Prime → B < (p : ℝ) →
      (p ∈ idealCompletelySplitPrimes K ↔ χ (p : ZMod m) = 1))
    (r : ℕ) (hr : 1 ≤ r) :
    Tendsto (LambertDigits.Binary.phaseEmpirical (3 ^ r) 1 0
      (idealLambertValue K ((3 ^ r : ℕ) : ℝ))) atTop
      (𝓝 ((quadraticIdealData K hdegree).circleLaw r 0)) :=
  LambertDigits.Partial.quadraticCharacterCircleEveryScale K hdegree halfPolynomialCorrelation
    LambertDigits.Primes.SiegelWalfisz.powers_block_transfer_without_additional_assumption LambertDigits.Primes.SiegelWalfisz.small_l_quotient_bound
    hm χ hχ B hactive r hr

/-- Paper: cor:galois-ternary (Corollary G.6), positive original
quadratic word frequencies under the explicit arithmetic identification.
-/
theorem quadraticCharacterWordNatural (hdegree : Module.finrank ℚ K = 2)
    {m : ℕ} (hm : 0 < m) (χ : DirichletCharacter ℂ m) (hχ : χ.IsQuadratic)
    (B : ℝ) (hactive : ∀ p : ℕ, p.Prime → B < (p : ℝ) →
      (p ∈ idealCompletelySplitPrimes K ↔ χ (p : ZMod m) = 1))
    (r : ℕ) (hr : 1 ≤ r) (L v : ℕ) (hv : v < (3 ^ r) ^ L) :
    0 < (quadraticIdealData K hdegree).naturalWordMass r 0 L v ∧
      Tendsto (LambertDigits.Binary.wordNaturalFrequency (3 ^ r)
        (idealLambertValue K ((3 ^ r : ℕ) : ℝ)) L v) atTop
        (𝓝 ((quadraticIdealData K hdegree).naturalWordMass r 0 L v)) :=
  LambertDigits.Partial.quadraticCharacterWordNatural K hdegree halfPolynomialCorrelation
    LambertDigits.Primes.SiegelWalfisz.powers_block_transfer_without_additional_assumption LambertDigits.Primes.SiegelWalfisz.small_l_quotient_bound
    hm χ hχ B hactive r hr L v hv

/-- Paper: cor:galois-ternary (Corollary G.6), original quadratic
nonnormality under the explicit arithmetic identification.
-/
theorem quadraticCharacterNotNormal (hdegree : Module.finrank ℚ K = 2)
    {m : ℕ} (hm : 0 < m) (χ : DirichletCharacter ℂ m) (hχ : χ.IsQuadratic)
    (B : ℝ) (hactive : ∀ p : ℕ, p.Prime → B < (p : ℝ) →
      (p ∈ idealCompletelySplitPrimes K ↔ χ (p : ZMod m) = 1))
    (r : ℕ) (hr : 1 ≤ r) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (3 ^ r) (idealLambertValue K ((3 ^ r : ℕ) : ℝ)) :=
  LambertDigits.Partial.quadraticCharacterNotNormal K hdegree halfPolynomialCorrelation
    LambertDigits.Primes.SiegelWalfisz.powers_block_transfer_without_additional_assumption LambertDigits.Primes.SiegelWalfisz.small_l_quotient_bound
    hm χ hχ B hactive r hr

end LambertDigits.Distribution
