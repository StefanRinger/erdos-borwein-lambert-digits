import LambertDigits.Primes.ShortSums.MomentOrthogonality

/-! # The Vinogradov integral counts the power-sum solutions exactly -/

noncomputable section
open Finset MeasureTheory Complex
open scoped BigOperators ComplexConjugate

namespace LambertDigits.Primes.ShortSums

/-- A power of a Fourier sum as the sum of tuple frequencies. -/
theorem m_fourier_sum_power {I D : Type*} [Fintype I] [Fintype D]
    (f : I → D → ℤ) (s : ℕ) (α : UnitAddTorus D) :
    (∑ i : I, UnitAddTorus.mFourier (f i) α) ^ s =
      ∑ x : Fin s → I, UnitAddTorus.mFourier (tupleFrequency f x) α := by
  simpa only [tupleFrequency] using
    character_sum_power (fun n : D → ℤ => UnitAddTorus.mFourier n α)
      (by simp only [UnitAddTorus.mFourier_zero, ContinuousMap.one_apply])
      (fun _ _ => UnitAddTorus.mFourier_add) f s

/-- Every even power is exactly the energy of the tuple frequencies. -/
theorem integral_fourier_moment {I D : Type*} [Fintype I] [Fintype D]
    (f : I → D → ℤ) (s : ℕ) :
    (∫ α : UnitAddTorus D,
      ‖∑ i : I, UnitAddTorus.mFourier (f i) α‖ ^ (2 * s) ∂torusHaar D) =
        (frequencyEnergy f s : ℝ) := by
  have hpoint (α : UnitAddTorus D) :
      ‖∑ i : I, UnitAddTorus.mFourier (f i) α‖ ^ (2 * s) =
      ‖∑ x : Fin s → I, UnitAddTorus.mFourier (tupleFrequency f x) α‖ ^ (2 : ℕ) := by
    rw [← m_fourier_sum_power, norm_pow, ← pow_mul, Nat.mul_comm s 2]
  simp_rw [hpoint]
  exact integral_fourier_energy (fun x : Fin s → I => tupleFrequency f x)

/-- The classical Vinogradov integral on the normalized k-torus. -/
def vinogradovIntegral (s k N : ℕ) : ℝ :=
  ∫ α : UnitAddTorus (Fin k),
    ‖∑ n : Fin N, UnitAddTorus.mFourier (powerFrequency k N n) α‖ ^ (2 * s)
      ∂torusHaar (Fin k)

/-- Orthogonality without restrictions on s,k,N, including every boundary case. -/
theorem vinogradovIntegral_eq_count (s k N : ℕ) :
    vinogradovIntegral s k N = (vinogradovCount s k N : ℝ) := by
  rw [vinogradovIntegral, integral_fourier_moment, frequency_energy_power_eq]

#print axioms m_fourier_sum_power
#print axioms integral_fourier_moment
#print axioms vinogradovIntegral_eq_count

end LambertDigits.Primes.ShortSums
