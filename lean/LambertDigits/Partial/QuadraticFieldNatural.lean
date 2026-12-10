import LambertDigits.Partial.QuadraticFieldCharacter
import LambertDigits.Partial.QuadraticCharacterLaws
import LambertDigits.Partial.QuadraticFieldModel

/-! # Natural laws of every actual quadratic ideal Lambert series

The fixed arithmetic character is constructed from the number field.
Only the existing analytic providers are parameters here; the assembly
layer supplies their already proved values. -/

noncomputable section
open Filter Finset LambertDigits.Applications.Classical
open scoped Classical NumberField BigOperators Topology
universe u
namespace LambertDigits.Partial

variable (K : Type u) [Field K] [NumberField K]

/-- Paper: cor:galois-ternary (Corollary G.6), all original natural
laws for every actual quadratic number field, with no supplied character
or split-prime identification.
-/
theorem quadraticOriginalNaturalLaws (hdegree : Module.finrank ℚ K = 2)
    (hHalf : HalfPolynomialCorrelationSource)
    (hTransfer : LambertDigits.Primes.SiegelWalfisz.powersBlockTransfer)
    (hQuotient : LambertDigits.Primes.SiegelWalfisz.smallLQuotientBound)
    (r : ℕ) (hr : 1 ≤ r) :
    OriginalNaturalLaws (quadraticIdealData K hdegree) r := by
  obtain ⟨m, hm, χ, hχ, B, hactive⟩ := existsQuadraticFieldCharacter K hdegree
  exact quadraticCharacterOriginalNaturalLaws K hdegree hHalf hTransfer hQuotient
    hm χ hχ B hactive r hr

/-- Paper: cor:galois-ternary (Corollary G.6), the actual marked
hitting laws hold on every real scale and for every retained class modulus.
-/
theorem quadraticOriginalJointCounting (hdegree : Module.finrank ℚ K = 2)
    (hHalf : HalfPolynomialCorrelationSource)
    (hTransfer : LambertDigits.Primes.SiegelWalfisz.powersBlockTransfer)
    (hQuotient : LambertDigits.Primes.SiegelWalfisz.smallLQuotientBound)
    (r : ℕ) (hr : 1 ≤ r) :
    ∀ R : ℕ, 0 < R →
      LambertDigits.Pairs.Arithmetic.OriginalJointCountingLaw (quadraticIdealData K hdegree) r R atTop :=
  (quadraticOriginalNaturalLaws K hdegree hHalf hTransfer hQuotient r hr).jointCounting

/-- Paper: cor:galois-ternary (Corollary G.6), the original quadratic
ideal Lambert series has its exact circle law on every real scale.
-/
theorem quadraticCircleEveryScale (hdegree : Module.finrank ℚ K = 2)
    (hHalf : HalfPolynomialCorrelationSource)
    (hTransfer : LambertDigits.Primes.SiegelWalfisz.powersBlockTransfer)
    (hQuotient : LambertDigits.Primes.SiegelWalfisz.smallLQuotientBound)
    (r : ℕ) (hr : 1 ≤ r) :
    Tendsto (LambertDigits.Binary.phaseEmpirical (3 ^ r) 1 0
      (idealLambertValue K ((3 ^ r : ℕ) : ℝ))) atTop
      (𝓝 ((quadraticIdealData K hdegree).circleLaw r 0)) := by
  obtain ⟨m, hm, χ, hχ, B, hactive⟩ := existsQuadraticFieldCharacter K hdegree
  exact quadraticCharacterCircleEveryScale K hdegree hHalf hTransfer hQuotient
    hm χ hχ B hactive r hr

/-- Paper: cor:galois-ternary (Corollary G.6), every word of the
actual quadratic ideal Lambert value has strictly positive natural
frequency with the exact original model mass.
-/
theorem quadraticWordNatural (hdegree : Module.finrank ℚ K = 2)
    (hHalf : HalfPolynomialCorrelationSource)
    (hTransfer : LambertDigits.Primes.SiegelWalfisz.powersBlockTransfer)
    (hQuotient : LambertDigits.Primes.SiegelWalfisz.smallLQuotientBound)
    (r : ℕ) (hr : 1 ≤ r) (L v : ℕ) (hv : v < (3 ^ r) ^ L) :
    0 < quadraticWordMass K hdegree r L v ∧
      Tendsto (LambertDigits.Binary.wordNaturalFrequency (3 ^ r)
        (idealLambertValue K ((3 ^ r : ℕ) : ℝ)) L v) atTop
        (𝓝 (quadraticWordMass K hdegree r L v)) := by
  obtain ⟨m, hm, χ, hχ, B, hactive⟩ := existsQuadraticFieldCharacter K hdegree
  simpa only [quadraticNaturalWordMass K hdegree r hr L v] using
    quadraticCharacterWordNatural K hdegree hHalf hTransfer hQuotient
      hm χ hχ B hactive r hr L v hv

/-- Paper: cor:galois-ternary (Corollary G.6), every actual quadratic
ideal Lambert value E_K(3^r) is not normal to base 3^r.
-/
theorem quadraticNotNormal (hdegree : Module.finrank ℚ K = 2)
    (hHalf : HalfPolynomialCorrelationSource)
    (hTransfer : LambertDigits.Primes.SiegelWalfisz.powersBlockTransfer)
    (hQuotient : LambertDigits.Primes.SiegelWalfisz.smallLQuotientBound)
    (r : ℕ) (hr : 1 ≤ r) :
    ¬ LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal (3 ^ r)
      (idealLambertValue K ((3 ^ r : ℕ) : ℝ)) := by
  obtain ⟨m, hm, χ, hχ, B, hactive⟩ := existsQuadraticFieldCharacter K hdegree
  exact quadraticCharacterNotNormal K hdegree hHalf hTransfer hQuotient
    hm χ hχ B hactive r hr

end LambertDigits.Partial

#print axioms LambertDigits.Partial.quadraticOriginalNaturalLaws
#print axioms LambertDigits.Partial.quadraticCircleEveryScale
#print axioms LambertDigits.Partial.quadraticWordNatural
#print axioms LambertDigits.Partial.quadraticNotNormal

#print axioms LambertDigits.Partial.quadraticOriginalJointCounting
