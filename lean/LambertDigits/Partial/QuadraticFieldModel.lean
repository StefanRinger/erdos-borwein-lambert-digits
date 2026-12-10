import LambertDigits.Partial.QuadraticIdealData
import LambertDigits.Partial.GaloisPureData

/-! # Exact original quadratic model cylinders

The model is attached to the unchanged actual ideal-divisor coefficients.
Nonnegativity identifies its cylinder mass with the natural digit mass. -/

noncomputable section
open MeasureTheory
open scoped Classical NumberField NNReal
universe u
namespace LambertDigits.Partial

variable (K : Type u) [Field K] [NumberField K]

/-- Paper: cor:galois-ternary (Corollary G.6), the literal original
quadratic Poisson model mass of a base-3^r word cylinder.
-/
def quadraticWordMass (hdegree : Module.finrank ℚ K = 2) (r L v : ℕ) : ℝ :=
  (((quadraticIdealData K hdegree).circleLaw r 0
    (LambertDigits.Digits.Laws.circleCylinder ((v : ℝ) / ((3 ^ r : ℕ) : ℝ) ^ L)
      (((v : ℝ) + 1) / ((3 ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ)

/-- Paper: cor:galois-ternary (Corollary G.6), natural digit mass
is the unreflected original model mass for every actual quadratic field.
-/
theorem quadraticNaturalWordMass (hdegree : Module.finrank ℚ K = 2)
    (r : ℕ) (hr : 1 ≤ r) (L v : ℕ) :
    (quadraticIdealData K hdegree).naturalWordMass r 0 L v =
      quadraticWordMass K hdegree r L v := by
  letI : Algebra.IsQuadraticExtension ℚ K := { finrank_eq_two' := hdegree }
  simpa only [quadraticWordMass] using
    galoisPureNaturalMass K (quadraticIdealData K hdegree)
      (by simp [hdegree]) rfl r hr 0 L v

/-- Paper: cor:galois-ternary (Corollary G.6), every word has
strictly positive mass in the exact quadratic model, independently of
any correlation or natural-law provider.
-/
theorem quadraticWordMassPositive (hdegree : Module.finrank ℚ K = 2)
    (r : ℕ) (hr : 1 ≤ r) (L v : ℕ) (hv : v < (3 ^ r) ^ L) :
    0 < quadraticWordMass K hdegree r L v :=
  originalCircleWordMassPositive (quadraticIdealData K hdegree) hr 0 L v hv

/-- Paper: cor:galois-ternary (Corollary G.6), the original quadratic
circle law is a probability, is atomless and has nonzero first Fourier
coefficient. No arithmetic correlation input is needed for this model fact.
-/
theorem quadraticModelProperties (hdegree : Module.finrank ℚ K = 2)
    (r : ℕ) (hr : 1 ≤ r) :
    IsProbabilityMeasure ((quadraticIdealData K hdegree).circleMeasure r 0) ∧
      NullSingletonClass ((quadraticIdealData K hdegree).circleMeasure r 0) ∧
      LambertDigits.Digits.Laws.circleFourier ((quadraticIdealData K hdegree).circleMeasure r 0) 1 ≠ 0 :=
  (quadraticIdealData K hdegree).circleModelProperties hr 0
    (by simp [LambertDigits.Binary.phasePeriod])

end LambertDigits.Partial

#print axioms LambertDigits.Partial.quadraticNaturalWordMass
#print axioms LambertDigits.Partial.quadraticModelProperties

#print axioms LambertDigits.Partial.quadraticWordMassPositive
