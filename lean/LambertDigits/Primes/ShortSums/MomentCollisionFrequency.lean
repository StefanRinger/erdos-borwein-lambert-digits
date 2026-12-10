import LambertDigits.Primes.ShortSums.MomentScaling

/-! # A fixed coordinate collision as an exact frequency system -/

noncomputable section
open Finset MeasureTheory Complex
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

/-- The first two equal variables are combined into a doubled frequency. -/
def collisionFrequency {I D : Type*} (f : I → D → ℤ) (b : ℕ)
    (x : I × (Fin (b - 2) → I)) : D → ℤ :=
  (2 : ℤ) • f x.1 + tupleFrequency f x.2

/-- Exact pair count for the frequency system of a fixed collision. -/
def collisionEnergy {I D : Type*} [Fintype I] [Fintype D]
    (f : I → D → ℤ) (b : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset ((I × (Fin (b - 2) → I)) × (I × (Fin (b - 2) → I)))).filter
    (fun xy => collisionFrequency f b xy.1 = collisionFrequency f b xy.2)).card

/-- The collision polynomial is the product of the doubled frequency and the remaining power. -/
theorem fourier_polynomial_collision_frequency {I D : Type*} [Fintype I] [Fintype D]
    (f : I → D → ℤ) (b : ℕ) (α : UnitAddTorus D) :
    fourierPolynomial (collisionFrequency f b) α =
      fourierPolynomial (fun i => (2 : ℤ) • f i) α * (fourierPolynomial f α) ^ (b - 2) := by
  simp only [fourier_polynomial_apply]
  rw [m_fourier_sum_power]
  simp only [collisionFrequency, Fintype.sum_prod_type, UnitAddTorus.mFourier_add,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The analytic collision energy is exactly the finite pair count. -/
theorem integral_collision_eq_count {I D : Type*} [Fintype I] [Fintype D]
    (f : I → D → ℤ) (b : ℕ) :
    (∫ α : UnitAddTorus D,
      ‖fourierPolynomial (fun i => (2 : ℤ) • f i) α * (fourierPolynomial f α) ^ (b - 2)‖ ^ (2 : ℕ)
        ∂torusHaar D) = (collisionEnergy f b : ℝ) := by
  have h := integral_fourier_energy (collisionFrequency f b)
  simpa only [← fourier_polynomial_apply, fourier_polynomial_collision_frequency, collisionEnergy] using h

#print axioms fourier_polynomial_collision_frequency
#print axioms integral_collision_eq_count

end LambertDigits.Primes.ShortSums
