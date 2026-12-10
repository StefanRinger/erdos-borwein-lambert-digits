import LambertDigits.Foundations.Analytic.ActiveAntipinningRate
import LambertDigits.Foundations.Analytic.ActivePoissonMaximumLogarithm
import LambertDigits.Resonance.ZeroBlocks.Coefficients

/-! # The printed antipinning rate for the original full-prime model -/

noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model
open scoped Topology Classical
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

/-- Paper: eq:arith-antipin (Equation B.40), identification of the original
full-prime mean with the actual active mean for all primes. -/
theorem activeAllPrimesMeanEqualsOriginal (Y : ℝ) :
    LambertDigits.NumberFields.Galois.ActiveSourceModel.mean {p : ℕ | Nat.Prime p} Y =
      poissonMean Y := by
  classical
  unfold LambertDigits.NumberFields.Galois.ActiveSourceModel.mean
    LambertDigits.NumberFields.Galois.ActiveSourceModel.activePrimes
  rw [← ModelImport.mean_paper_eq_poisson_mean Y]
  congr 1
  ext p
  simp only [Finset.mem_filter, Set.mem_setOf_eq]
  exact and_iff_left_of_imp (fun hp =>
    (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2)

/-- Paper: eq:arith-antipin (Equation B.40), the full displayed rate for
the unchanged full-prime Poisson majorant on real scales. -/
theorem originalAntipinningMajorantBound {A h : ℝ} (hA : 0 ≤ A) (hh : 0 < h) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ Y : ℝ in atTop,
      2 * Real.sqrt (eta0 Y) + 3 * m1 Y * normBudget A h Y /
        Real.log (1 / eta0 Y) ≤ B * arithmeticAntipinningRate Y := by
  simpa only [LambertDigits.NumberFields.Galois.ActiveSourceModel.eta,
    activeAllPrimesMeanEqualsOriginal, eta0] using
    activeAntipinningMajorantBound (by norm_num : (0 : ℝ) < 1)
      LambertDigits.Resonance.ZeroBlocks.activeMertens_all_primes hA hh

/-- Paper: eq:arith-antipin (Equation B.40), the exact surrounding
logarithmic asymptotic for the original full-prime maximum atom. -/
theorem originalMaximumLogarithm :
    (fun Y : ℝ => Real.log (1 / poissonMaximumAtom (poissonMean Y)) - nu Y / 2)
      =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  simpa only [activeAllPrimesMeanEqualsOriginal] using
    arithmeticPoissonMaximumLogarithmIsBigO (by norm_num : (0 : ℝ) < 1)
      LambertDigits.Resonance.ZeroBlocks.activeMertens_all_primes

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.activeAllPrimesMeanEqualsOriginal
#print axioms LambertDigits.Foundations.Analytic.originalAntipinningMajorantBound
#print axioms LambertDigits.Foundations.Analytic.originalMaximumLogarithm
