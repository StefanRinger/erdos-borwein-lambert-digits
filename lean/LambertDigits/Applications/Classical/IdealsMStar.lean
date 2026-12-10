import LambertDigits.Applications.Classical.IdealsMStarKernel
import LambertDigits.Applications.Classical.IdealsNormFibers

/-!
# Actual ideal coefficients in the extended class

The proved norm-fiber equivalences are used here. The only remaining
analytic hypothesis is the exact Mertens law for completely split primes.
The polynomial bounds require neither the Galois property nor this
Mertens law.
-/

noncomputable section
open scoped NumberField
universe u
namespace LambertDigits.Applications.Classical

variable (K : Type u) [Field K] [NumberField K]

def actualIdealPrimeNormEquivalences : IdealPrimeNormEquivalences K :=
  fun _ hp v => idealNormFiber_prime_pow_equiv K hp v

theorem idealDivisorCount_polynomial_le {n : ℕ} (hn : 0 < n) :
    idealDivisorCount K n ≤ n ^ (Module.finrank ℚ K + 1) :=
  idealDivisorCount_polynomial_le_of_normEquivalences K
    (actualIdealPrimeNormEquivalences K) hn

theorem idealNormCount_polynomial_le {n : ℕ} (hn : 0 < n) :
    idealNormCount K n ≤ n ^ (Module.finrank ℚ K + 1) :=
  idealNormCount_polynomial_le_of_normEquivalences K
    (actualIdealPrimeNormEquivalences K) hn

theorem idealDivisorCoefficients_polynomial_le {n : ℕ} (hn : 0 < n) :
    |(idealDivisorCoefficients K n : ℝ)| ≤ (n : ℝ) ^ (Module.finrank ℚ K + 1) :=
  idealDivisorCoefficients_polynomial_le_of_normEquivalences K
    (actualIdealPrimeNormEquivalences K) hn

theorem idealDivisorCoefficients_isMStar [IsGalois ℚ K]
    (hMertens : LambertDigits.Resonance.ZeroBlocks.ActiveMertens (idealCompletelySplitPrimes K)
      (1 / (Module.finrank ℚ K : ℝ))) :
    LambertDigits.Resonance.ZeroBlocks.IsMStar (Module.finrank ℚ K + 1) (idealDivisorCoefficients K) :=
  idealDivisorCoefficients_isMStar_of_normEquivalences K
    (actualIdealPrimeNormEquivalences K) hMertens

end LambertDigits.Applications.Classical

#print axioms LambertDigits.Applications.Classical.idealDivisorCount_polynomial_le
#print axioms LambertDigits.Applications.Classical.idealNormCount_polynomial_le
#check @LambertDigits.Applications.Classical.idealDivisorCoefficients_isMStar
#print axioms LambertDigits.Applications.Classical.idealDivisorCoefficients_isMStar
