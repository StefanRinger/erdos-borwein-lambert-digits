import LambertDigits.PisotWordRate
import LambertDigits.Applications.Classical.IdealsSeries
import LambertDigits.Applications.Classical.IdealsMertens

/-! # The Pisot rate for Galois ideal Lambert series

`rem:rate-pisot`: the existing completely split prime Mertens law
supplies the coefficient-class hypothesis for the actual ideal sum.
-/

noncomputable section
open Filter LambertDigits.Pisot.Geometry
open scoped Classical Topology NumberField
universe u

namespace LambertDigits

/-- `rem:rate-pisot`: all Galois degrees, with the actual ideal
Lambert value and the printed iterated-logarithm rate.
-/
theorem galois_pisot_word_rate (K : Type u)
    [Field K] [NumberField K] [IsGalois ℚ K] {β : ℝ}
    (hβ : IsPisot β) (hq : 2 ≤ pisotDegree β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        |prefixRadixWordFrequency β (LambertDigits.Applications.Classical.idealLambertValue K β) r N w -
          (parryMeasure β).real (greedyCylinder β r w)| ≤ C * pisotIteratedLogRate N := by
  rw [LambertDigits.Applications.Classical.idealLambertValue_eq_betaSeries K hβ.1]
  exact pisot_word_rate_mertens_class hβ hq
    (LambertDigits.Applications.Classical.idealDivisorCoefficients_isMStar K
      (LambertDigits.Applications.Classical.idealCompletelySplitPrimes_activeMertens K))

end LambertDigits

#print axioms LambertDigits.galois_pisot_word_rate
