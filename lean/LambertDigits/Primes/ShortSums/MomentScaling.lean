import LambertDigits.Primes.ShortSums.MomentIntegral

/-! # Injective scaling of integer frequencies preserves every moment -/

noncomputable section
open Finset MeasureTheory Complex
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

/-- A finite Fourier sum as a continuous map. -/
def fourierPolynomial {I D : Type*} [Fintype I] [Fintype D]
    (f : I → D → ℤ) : C(UnitAddTorus D, ℂ) :=
  ∑ i : I, UnitAddTorus.mFourier (f i)

@[simp] theorem fourier_polynomial_apply {I D : Type*} [Fintype I] [Fintype D]
    (f : I → D → ℤ) (α : UnitAddTorus D) :
    fourierPolynomial f α = ∑ i : I, UnitAddTorus.mFourier (f i) α := by
  simp only [fourierPolynomial, ContinuousMap.sum_apply]

/-- Orthogonality in the form convenient for analytic norm inequalities. -/
theorem moment_fourier_polynomial {I D : Type*} [Fintype I] [Fintype D]
    (f : I → D → ℤ) (s : ℕ) :
    (∫ α : UnitAddTorus D, ‖fourierPolynomial f α‖ ^ (2 * s) ∂torusHaar D) =
      (frequencyEnergy f s : ℝ) := by
  simpa only [fourier_polynomial_apply] using integral_fourier_moment f s

/-- No Haar dilation: counting energy is invariant under injective
integer scaling. -/
theorem frequency_energy_smul {I D : Type*} [Fintype I] [Fintype D]
    (f : I → D → ℤ) (a : ℤ) (ha : a ≠ 0) (s : ℕ) :
    frequencyEnergy (fun i => a • f i) s = frequencyEnergy f s := by
  classical
  have htuple (x : Fin s → I) :
      tupleFrequency (fun i => a • f i) x = a • tupleFrequency f x := by
    simp only [tupleFrequency, Finset.smul_sum]
  unfold frequencyEnergy
  congr 1
  apply Finset.filter_congr
  intro xy _
  rw [htuple, htuple]
  constructor
  · intro h
    ext j
    have hj := congrFun h j
    exact mul_left_cancel₀ ha (by simpa only [Pi.smul_apply, smul_eq_mul] using hj)
  · intro h
    rw [h]

/-- Exact moment invariance, including for negative nonzero factors. -/
theorem moment_fourier_polynomial_smul {I D : Type*} [Fintype I] [Fintype D]
    (f : I → D → ℤ) (a : ℤ) (ha : a ≠ 0) (s : ℕ) :
    (∫ α : UnitAddTorus D, ‖fourierPolynomial (fun i => a • f i) α‖ ^ (2 * s) ∂torusHaar D) =
      ∫ α : UnitAddTorus D, ‖fourierPolynomial f α‖ ^ (2 * s) ∂torusHaar D := by
  rw [moment_fourier_polynomial, moment_fourier_polynomial, frequency_energy_smul f a ha s]

#print axioms frequency_energy_smul
#print axioms moment_fourier_polynomial_smul

end LambertDigits.Primes.ShortSums
