import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Fourier.PhaseGrid
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.PrimePhaseBasic

/-! # Deterministic shifts of arithmetic phases

The mean far remainder and dilation correction in Proposition contribute
only a deterministic vector. Its character has norm one, so the arithmetic
Fourier estimate is unchanged.
-/

open Finset

namespace LambertDigits.Averages.Sample

variable {ι : Type*} (S : Sample ι)

/-- A deterministic vector shift factors out of the arithmetic characteristic
function.
-/
theorem phaseVectorMean_add_const {T : ℕ} (A : ι → Fin T → ℝ)
    (τ : Fin T → ℝ) (a : Fin T → ℤ) :
    S.phaseVectorMean (fun i j => A i j + τ j) a =
      S.phaseVectorMean A a * phaseChar (∑ j, (a j : ℝ) * τ j) := by
  simp only [phaseVectorMean, complexMean, mul_add, sum_add_distrib,
    phaseChar_add, ← mul_assoc, ← sum_mul]

/-- Deterministic vector shifts preserve characteristic-function magnitudes.
-/
theorem norm_phaseVectorMean_add_const {T : ℕ} (A : ι → Fin T → ℝ)
    (τ : Fin T → ℝ) (a : Fin T → ℤ) :
    ‖S.phaseVectorMean (fun i j => A i j + τ j) a‖ = ‖S.phaseVectorMean A a‖ := by
  rw [S.phaseVectorMean_add_const, norm_mul, norm_phaseChar, mul_one]

end LambertDigits.Averages.Sample
