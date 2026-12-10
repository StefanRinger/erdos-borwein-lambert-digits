import LambertDigits.Partial.GaussianCharacterMismatch
import LambertDigits.Primes.SiegelWalfisz.Assembly

/-! # Closed actual Gaussian half-density mismatch estimates -/

noncomputable section
open Filter LambertDigits.Correlation.Interface LambertDigits.Applications.Classical
open scoped Classical Topology
namespace LambertDigits.Distribution

/-- Paper: cor:galois-ternary (Corollary G.6), the literal
Gaussian mismatch has the proved linear lower bound 3 lambda/40-C.
-/
theorem gaussianMismatchRate :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, ∀ᶠ X : ℝ in atTop,
      (3 / 40 : ℝ) * lam X - C ≤
        halfMismatch (idealCompletelySplitPrimes GaussianNumberField) A X := by
  obtain ⟨C, hC, hRate⟩ := LambertDigits.Partial.negativeCharacterMismatchRate
    LambertDigits.Primes.SiegelWalfisz.powers_block_transfer_without_additional_assumption LambertDigits.Primes.SiegelWalfisz.small_l_quotient_bound
  exact ⟨C, hC, fun A => hRate _ 4 (by norm_num)
    LambertDigits.Partial.gaussianCharacter LambertDigits.Partial.gaussianCharacterQuadratic 0
    (fun p hp _ => LambertDigits.Partial.gaussianSplitPrimeCharacter hp) A⟩

/-- Paper: cor:galois-ternary (Corollary G.6) and prop:half-import
(Proposition E.16), the actual Gaussian mismatch meets every fixed
logarithmic threshold, with all analytic providers discharged.
-/
theorem gaussianMismatchDominatesLog (A K : ℝ) :
    ∀ᶠ X : ℝ in atTop, K * Real.log (lam X) ≤
      halfMismatch (idealCompletelySplitPrimes GaussianNumberField) A X :=
  LambertDigits.Partial.gaussianMismatchDominatesLog
    LambertDigits.Primes.SiegelWalfisz.powers_block_transfer_without_additional_assumption LambertDigits.Primes.SiegelWalfisz.small_l_quotient_bound A K

end LambertDigits.Distribution
