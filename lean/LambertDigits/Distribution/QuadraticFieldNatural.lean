import LambertDigits.Partial.QuadraticFieldNatural
import LambertDigits.Distribution.QuadraticCharacterLaws

/-! # Closed natural laws for every quadratic ideal Lambert series

The actual arithmetic character and all existing analytic providers are
discharged. The inherited conditional heads remain unchanged. -/

noncomputable section
open Filter Finset MeasureTheory LambertDigits.Applications.Classical LambertDigits.Partial
open scoped Classical NumberField BigOperators Topology
universe u
namespace LambertDigits.Distribution
variable (K : Type u) [Field K] [NumberField K]

/-- Paper: cor:galois-ternary (Corollary G.6), all original natural
laws for every actual quadratic number field, with no supplied character
or split-prime identification.
-/
theorem quadraticOriginalNaturalLaws (hdegree : Module.finrank ℚ K = 2)
    (r : ℕ) (hr : 1 ≤ r) :
    OriginalNaturalLaws (quadraticIdealData K hdegree) r :=
  LambertDigits.Partial.quadraticOriginalNaturalLaws K hdegree halfPolynomialCorrelation
    LambertDigits.Primes.SiegelWalfisz.powers_block_transfer_without_additional_assumption LambertDigits.Primes.SiegelWalfisz.small_l_quotient_bound
    r hr

/-- Paper: cor:galois-ternary (Corollary G.6), the actual marked
hitting laws hold on every real scale and for every retained class modulus.
-/
theorem quadraticOriginalJointCounting (hdegree : Module.finrank ℚ K = 2)
    (r : ℕ) (hr : 1 ≤ r) :
    ∀ R : ℕ, 0 < R →
      LambertDigits.Pairs.Arithmetic.OriginalJointCountingLaw (quadraticIdealData K hdegree) r R atTop :=
  LambertDigits.Partial.quadraticOriginalJointCounting K hdegree halfPolynomialCorrelation
    LambertDigits.Primes.SiegelWalfisz.powers_block_transfer_without_additional_assumption LambertDigits.Primes.SiegelWalfisz.small_l_quotient_bound
    r hr

/-- Paper: cor:galois-ternary (Corollary G.6), the original quadratic
ideal Lambert series has its exact circle law on every real scale.
-/
theorem quadraticCircleEveryScale (hdegree : Module.finrank ℚ K = 2)
    (r : ℕ) (hr : 1 ≤ r) :
    Tendsto (LambertDigits.Binary.phaseEmpirical (3 ^ r) 1 0
      (idealLambertValue K ((3 ^ r : ℕ) : ℝ))) atTop
      (𝓝 ((quadraticIdealData K hdegree).circleLaw r 0)) :=
  LambertDigits.Partial.quadraticCircleEveryScale K hdegree halfPolynomialCorrelation
    LambertDigits.Primes.SiegelWalfisz.powers_block_transfer_without_additional_assumption LambertDigits.Primes.SiegelWalfisz.small_l_quotient_bound
    r hr

/-- Paper: cor:galois-ternary (Corollary G.6), every word of the
actual quadratic ideal Lambert value has strictly positive natural
frequency with the exact original model mass.
-/
theorem quadraticWordNatural (hdegree : Module.finrank ℚ K = 2)
    (r : ℕ) (hr : 1 ≤ r) (L v : ℕ) (hv : v < (3 ^ r) ^ L) :
    0 < quadraticWordMass K hdegree r L v ∧
      Tendsto (LambertDigits.Binary.wordNaturalFrequency (3 ^ r)
        (idealLambertValue K ((3 ^ r : ℕ) : ℝ)) L v) atTop
        (𝓝 (quadraticWordMass K hdegree r L v)) :=
  LambertDigits.Partial.quadraticWordNatural K hdegree halfPolynomialCorrelation
    LambertDigits.Primes.SiegelWalfisz.powers_block_transfer_without_additional_assumption LambertDigits.Primes.SiegelWalfisz.small_l_quotient_bound
    r hr L v hv

/-- Paper: cor:galois-ternary (Corollary G.6), every actual quadratic
ideal Lambert value E_K(3^r) is not normal to base 3^r.
-/
theorem quadraticNotNormal (hdegree : Module.finrank ℚ K = 2)
    (r : ℕ) (hr : 1 ≤ r) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (3 ^ r)
      (idealLambertValue K ((3 ^ r : ℕ) : ℝ)) :=
  LambertDigits.Partial.quadraticNotNormal K hdegree halfPolynomialCorrelation
    LambertDigits.Primes.SiegelWalfisz.powers_block_transfer_without_additional_assumption LambertDigits.Primes.SiegelWalfisz.small_l_quotient_bound
    r hr

/-- Paper: cor:galois-ternary (Corollary G.6), the exact original quadratic model.
Source declaration: LambertDigits.Partial.quadraticNaturalWordMass.
-/
theorem quadraticNaturalWordMass (hdegree : Module.finrank ℚ K = 2)
    (r : ℕ) (hr : 1 ≤ r) (L v : ℕ) :
    (quadraticIdealData K hdegree).naturalWordMass r 0 L v =
      quadraticWordMass K hdegree r L v :=
  LambertDigits.Partial.quadraticNaturalWordMass K hdegree r hr L v

/-- Paper: cor:galois-ternary (Corollary G.6), the exact original quadratic model.
Source declaration: LambertDigits.Partial.quadraticModelProperties.
-/
theorem quadraticModelProperties (hdegree : Module.finrank ℚ K = 2)
    (r : ℕ) (hr : 1 ≤ r) :
    IsProbabilityMeasure ((quadraticIdealData K hdegree).circleMeasure r 0) ∧
      NullSingletonClass ((quadraticIdealData K hdegree).circleMeasure r 0) ∧
      LambertDigits.Digits.Laws.circleFourier ((quadraticIdealData K hdegree).circleMeasure r 0) 1 ≠ 0 :=
  LambertDigits.Partial.quadraticModelProperties K hdegree r hr

/-- Paper: cor:galois-ternary (Corollary G.6), positive mass of every
word in the exact quadratic model. Provider:
LambertDigits.Partial.quadraticWordMassPositive.
-/
theorem quadraticWordMassPositive (hdegree : Module.finrank ℚ K = 2)
    (r : ℕ) (hr : 1 ≤ r) (L v : ℕ) (hv : v < (3 ^ r) ^ L) :
    0 < quadraticWordMass K hdegree r L v :=
  LambertDigits.Partial.quadraticWordMassPositive K hdegree r hr L v hv

end LambertDigits.Distribution

#print axioms LambertDigits.Distribution.quadraticOriginalNaturalLaws
#print axioms LambertDigits.Distribution.quadraticOriginalJointCounting
#print axioms LambertDigits.Distribution.quadraticCircleEveryScale
#print axioms LambertDigits.Distribution.quadraticWordNatural
#print axioms LambertDigits.Distribution.quadraticNotNormal
#print axioms LambertDigits.Distribution.quadraticNaturalWordMass
#print axioms LambertDigits.Distribution.quadraticModelProperties

#print axioms LambertDigits.Distribution.quadraticWordMassPositive
