import LambertDigits.Primes.ShortSums.FejerMultidimensional

/-! # The polynomial double sum from the contract in torus notation -/

noncomputable section
open Finset Complex
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

theorem power_m_fourier_eq_exp {k m : ℕ} (γ : Fin k → ℝ) (x y : Fin m) :
    UnitAddTorus.mFourier (powerFrequency k m x)
      (torusProduct γ (powerFrequency k m y)) =
      Complex.exp (Complex.I * ((2 * Real.pi *
        ∑ j : Fin k, γ j * ((x.val + 1 : ℕ) : ℝ) ^ (j.val + 1) *
          ((y.val + 1 : ℕ) : ℝ) ^ (j.val + 1) : ℝ) : ℂ)) := by
  unfold UnitAddTorus.mFourier torusProduct powerFrequency
  simp only [ContinuousMap.coe_mk, fourier_coe_apply, Complex.ofReal_mul,
    Complex.ofReal_one, div_one, Int.cast_pow, Int.cast_natCast, Complex.ofReal_pow,
    Complex.ofReal_natCast]
  rw [← Complex.exp_sum]
  congr 1
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_ofNat, mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem korobov_double_sum_eq_fourier {k m : ℕ} (γ : Fin k → ℝ) :
    korobovDoubleSum k m γ =
      ∑ y : Fin m, ∑ x : Fin m,
        UnitAddTorus.mFourier (powerFrequency k m x)
          (torusProduct γ (powerFrequency k m y)) := by
  unfold korobovDoubleSum
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  exact (power_m_fourier_eq_exp γ x y).symm

#print axioms korobov_double_sum_eq_fourier

end LambertDigits.Primes.ShortSums
