import LambertDigits.Partial.QuadraticFieldMismatch
import LambertDigits.Primes.SiegelWalfisz.Assembly

/-! # Closed half-density distance criterion for every quadratic field

The actual arithmetic character and both existing analytic providers are
proved. No extra arithmetic, analytic or literature hypothesis remains. -/

noncomputable section
open Filter LambertDigits.Correlation.Interface
open scoped Classical NumberField Topology
universe u
namespace LambertDigits.Distribution

/-- Paper: cor:galois-ternary (Corollary G.6), the literal mismatch
lower bound with one positive absolute constant before every quadratic
field and window parameter.
-/
theorem quadraticFieldMismatchRate :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type u) [Field K] [NumberField K],
      Module.finrank ℚ K = 2 → ∀ A : ℝ, ∀ᶠ X : ℝ in atTop,
        (3 / 40 : ℝ) * lam X - C ≤
          halfMismatch (LambertDigits.Applications.Classical.idealCompletelySplitPrimes K) A X :=
  LambertDigits.Partial.quadraticFieldMismatchRate
    LambertDigits.Primes.SiegelWalfisz.powers_block_transfer_without_additional_assumption
    LambertDigits.Primes.SiegelWalfisz.small_l_quotient_bound

/-- Paper: cor:galois-ternary (Corollary G.6) and cor:galois-pure-resonance
(Corollary G.7), the actual quadratic split-prime set satisfies every
fixed logarithmic half-density threshold, with no supplied character.
-/
theorem quadraticFieldMismatchDominatesLog
    (K : Type u) [Field K] [NumberField K]
    (hdegree : Module.finrank ℚ K = 2) (A C_AS : ℝ) :
    ∀ᶠ X : ℝ in atTop, C_AS * Real.log (lam X) ≤
      halfMismatch (LambertDigits.Applications.Classical.idealCompletelySplitPrimes K) A X :=
  LambertDigits.Partial.quadraticFieldMismatchDominatesLog K hdegree
    LambertDigits.Primes.SiegelWalfisz.powers_block_transfer_without_additional_assumption
    LambertDigits.Primes.SiegelWalfisz.small_l_quotient_bound A C_AS

end LambertDigits.Distribution

#print axioms LambertDigits.Distribution.quadraticFieldMismatchRate
#print axioms LambertDigits.Distribution.quadraticFieldMismatchDominatesLog
