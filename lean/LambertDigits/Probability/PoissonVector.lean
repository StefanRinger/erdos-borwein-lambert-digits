import Mathlib.Probability.Distributions.Poisson.Basic

/-! The actual independent Poisson product measure for the fixed target vector. -/
noncomputable section
open scoped BigOperators Classical ENNReal NNReal
open Finset MeasureTheory ProbabilityTheory WithLp
namespace LambertDigits.Probability

/-- Independent Poisson coordinates, as a measure on finite-dimensional real space. -/
def poissonVectorMass {r : ℕ} (mu : Fin r → ℝ≥0) : Measure (EuclideanSpace ℝ (Fin r)) :=
  (Measure.pi (fun j => (poissonMeasure (mu j)).map (Nat.cast : ℕ → ℝ))).map (toLp 2)

instance poissonVectorMassProbability {r : ℕ} (mu : Fin r → ℝ≥0) :
    IsProbabilityMeasure (poissonVectorMass mu) := by
  unfold poissonVectorMass
  exact (Measure.isProbabilityMeasure_map_iff
    ((MeasurableEquiv.toLp 2 (Fin r → ℝ)).measurable.aemeasurable)).mpr inferInstance

/-- The product Poisson characteristic function is exactly the exponential kernel used in the core. -/
theorem poisson_vector_mass_char_fun {r : ℕ} (mu : Fin r → ℝ≥0)
    (theta : EuclideanSpace ℝ (Fin r)) :
    charFun (poissonVectorMass mu) theta =
      Complex.exp (∑ j, (mu j : ℂ) *
        (Complex.exp (Complex.I * (theta j : ℂ)) - 1)) := by
  rw [poissonVectorMass, charFun_pi]
  simp_rw [charFun_map_cast_poissonMeasure]
  rw [← Complex.exp_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (theta j : ℂ) Complex.I]

#print axioms poisson_vector_mass_char_fun
end LambertDigits.Probability
