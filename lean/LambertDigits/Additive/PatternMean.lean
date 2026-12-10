import LambertDigits.Additive.PatternTruncation
import LambertDigits.Additive.GroupedPatternExterior

/-! # Exact dyadic mean of the original nonvalue pattern -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
bounded pattern test has exactly the paper's original all-scale counting
normalization, with no shift of the sampled height. -/
theorem patternVoidDyadicMean (w : ℕ → ℕ) (F : Finset ℕ) (Y : ℝ) :
    dyadicMean (patternVoidIndicator w F) Y=(patternDyadicVoidCount w F Y : ℝ)/Y := by
  simp only [dyadicMean,intervalSum,patternVoidIndicator,patternDyadicVoidCount,
    dyadicCount,Finset.sum_boole]
  congr 3 <;> ext m <;> simp

end LambertDigits.Additive
#print axioms LambertDigits.Additive.patternVoidDyadicMean
