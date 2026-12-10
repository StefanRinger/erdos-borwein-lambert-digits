import LambertDigits.Pisot.Transfer.GoldenPisot
import LambertDigits.Pisot.Transfer.Corollary94

/-! # Corollary: the complete Lambert-series half

The base is the explicit golden ratio and the algebraic and degree premises
are discharged.  The series starts at one.  The reciprocal-Fibonacci series
is a separate statement and is not asserted by this module.
-/

noncomputable section
open Filter
open scoped goldenRatio Topology

namespace LambertDigits.Pisot.Transfer

/-- The Lambert half of Corollary, as a two-dimensional torus orbit.
-/
theorem corollary_10_8_lambert_torus
    (hStandard : standardTorusMaximalEntropy)
    (hBaker : standardBakerAlgebraicLogarithms) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit φ
      (∑' n : ℕ+, (1 : ℝ) / (φ ^ (n : ℕ) - 1)) 2) := by
  have hH := corollary_9_4_lambert_torus hStandard hBaker φ goldenRatio_isPisot
    goldenRatio_not_integer
  exact goldenRatio_pisotDegree ▸ hH

/-- The Lambert half of Corollary, for the full greedy expansion.
-/
theorem corollary_10_8_lambert
    (hBM : LambertDigits.Pisot.Geometry.bertrandMathis1996Noninteger)
    (hStandard : standardTorusMaximalEntropy)
    (hBaker : standardBakerAlgebraicLogarithms) :
    LambertDigits.Pisot.Geometry.IsBetaNormal φ (∑' n : ℕ+, (1 : ℝ) / (φ ^ (n : ℕ) - 1)) :=
  corollary_9_4_lambert hBM hStandard hBaker φ goldenRatio_isPisot
    goldenRatio_not_integer

/-- Every actual greedy word has its Parry frequency; this includes all
admissible words, and assigns zero to empty cylinders. -/
theorem corollary_10_8_lambert_word_frequency
    (hBM : LambertDigits.Pisot.Geometry.bertrandMathis1996Noninteger)
    (hStandard : standardTorusMaximalEntropy)
    (hBaker : standardBakerAlgebraicLogarithms)
    (r : ℕ) (w : Fin r → ℕ) :
    Tendsto (LambertDigits.Pisot.Geometry.greedyFrequency φ
      (LambertDigits.Pisot.Geometry.normalizedValue φ (∑' n : ℕ+, (1 : ℝ) / (φ ^ (n : ℕ) - 1))) r w)
      atTop (𝓝 ((LambertDigits.Pisot.Geometry.parryMeasure φ).real (LambertDigits.Pisot.Geometry.greedyCylinder φ r w))) :=
  (corollary_10_8_lambert hBM hStandard hBaker).2 r w

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.corollary_10_8_lambert_torus
#print axioms LambertDigits.Pisot.Transfer.corollary_10_8_lambert
#print axioms LambertDigits.Pisot.Transfer.corollary_10_8_lambert_word_frequency
