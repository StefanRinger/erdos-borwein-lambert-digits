import LambertDigits.Partial.QuadraticFieldCharacter
import LambertDigits.Partial.NegativeCharacterMismatchRate

/-! # The half-density distance criterion for every quadratic field

The arithmetic character of the actual split-prime set is constructed
internally. The existing analytic providers are the only remaining inputs;
the mismatch and its real source are unchanged. -/

noncomputable section
open Filter LambertDigits.Correlation.Interface
open scoped Classical NumberField Topology
universe u
namespace LambertDigits.Partial

/-- Paper: cor:galois-ternary (Corollary G.6), the literal linear
mismatch lower bound for every quadratic field. The positive absolute
constant precedes the field, its degree proof and the window parameter;
only the eventual threshold may depend on those data.
-/
theorem quadraticFieldMismatchRate
    (hTransfer : LambertDigits.Primes.SiegelWalfisz.powersBlockTransfer)
    (hQuotient : LambertDigits.Primes.SiegelWalfisz.smallLQuotientBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type u) [Field K] [NumberField K],
      Module.finrank ℚ K = 2 → ∀ A : ℝ, ∀ᶠ X : ℝ in atTop,
        (3 / 40 : ℝ) * lam X - C ≤
          halfMismatch (LambertDigits.Applications.Classical.idealCompletelySplitPrimes K) A X := by
  obtain ⟨C, hC, hRate⟩ := negativeCharacterMismatchRate hTransfer hQuotient
  refine ⟨C, hC, ?_⟩
  intro K _ _ hdegree A
  obtain ⟨m, hm, χ, hχ, B, hactive⟩ := existsQuadraticFieldCharacter K hdegree
  exact hRate (LambertDigits.Applications.Classical.idealCompletelySplitPrimes K) m hm χ hχ B hactive A

/-- Paper: cor:galois-ternary (Corollary G.6) and cor:galois-pure-resonance
(Corollary G.7), the actual quadratic split-prime set satisfies every
fixed logarithmic threshold required by the half-density natural laws.
No character or split-prime identification is supplied as a hypothesis.
-/
theorem quadraticFieldMismatchDominatesLog
    (K : Type u) [Field K] [NumberField K]
    (hdegree : Module.finrank ℚ K = 2)
    (hTransfer : LambertDigits.Primes.SiegelWalfisz.powersBlockTransfer)
    (hQuotient : LambertDigits.Primes.SiegelWalfisz.smallLQuotientBound) (A C_AS : ℝ) :
    ∀ᶠ X : ℝ in atTop, C_AS * Real.log (lam X) ≤
      halfMismatch (LambertDigits.Applications.Classical.idealCompletelySplitPrimes K) A X := by
  obtain ⟨m, hm, χ, hχ, B, hactive⟩ := existsQuadraticFieldCharacter K hdegree
  exact negativeCharacterMismatchDominatesLog hTransfer hQuotient
    (LambertDigits.Applications.Classical.idealCompletelySplitPrimes K) hm χ hχ B hactive A C_AS

end LambertDigits.Partial

#print axioms LambertDigits.Partial.quadraticFieldMismatchRate
#print axioms LambertDigits.Partial.quadraticFieldMismatchDominatesLog
