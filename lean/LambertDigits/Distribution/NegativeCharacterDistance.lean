import LambertDigits.Partial.NegativeCharacterMismatchRate
import LambertDigits.Primes.SiegelWalfisz.Assembly

/-! # Closed negative-character distance on the literal quadratic window -/
noncomputable section
open Filter LambertDigits.Correlation.Interface
open scoped Classical Topology
namespace LambertDigits.Distribution

/-- Paper: cor:galois-ternary (Corollary G.6), the uniform reciprocal
character block on the literal window and at every product modulus D Q_X.
-/
theorem quadraticWindowPrimeBlockBound :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 0 < D →
      ∀ᶠ X : ℝ in atTop,
        ∀ q : ℕ, 0 < q → (q : ℝ) ≤ D * Real.log X ^ (1 / 125 : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          ‖LambertDigits.PrimeInputs.primeBlockSum χ 0
            (Real.exp (Real.log X ^ (1 / 4 : ℝ)))
            (Real.exp (Real.log X ^ (2 / 5 : ℝ)))‖ ≤ C :=
  LambertDigits.Partial.quadraticWindowPrimeBlockBound
    LambertDigits.Primes.SiegelWalfisz.powers_block_transfer_without_additional_assumption
    LambertDigits.Primes.SiegelWalfisz.small_l_quotient_bound

/-- Paper: cor:galois-ternary (Corollary G.6), the actual mismatch
lower bound with a positive absolute constant before all prime sets,
characters, exceptional thresholds and prescribed exponents.
-/
theorem negativeCharacterMismatchRate :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Set ℕ) (m : ℕ), 0 < m →
      ∀ χ : DirichletCharacter ℂ m, χ.IsQuadratic →
      ∀ B : ℝ, (∀ p : ℕ, p.Prime → B < (p : ℝ) →
        (p ∈ P ↔ χ (p : ZMod m) = 1)) →
      ∀ A : ℝ, ∀ᶠ X : ℝ in atTop,
        (3 / 40 : ℝ) * lam X - C ≤ halfMismatch P A X :=
  LambertDigits.Partial.negativeCharacterMismatchRate
    LambertDigits.Primes.SiegelWalfisz.powers_block_transfer_without_additional_assumption
    LambertDigits.Primes.SiegelWalfisz.small_l_quotient_bound

/-- Paper: cor:galois-ternary (Corollary G.6) and prop:half-import
(Proposition E.16), the literal negative-character mismatch satisfies
every fixed logarithmic threshold of the half-density theorem.
-/
theorem negativeCharacterMismatchDominatesLog
    (P : Set ℕ) {m : ℕ} (hm : 0 < m)
    (χ : DirichletCharacter ℂ m) (hχ : χ.IsQuadratic)
    (B : ℝ) (hactive : ∀ p : ℕ, p.Prime → B < (p : ℝ) →
      (p ∈ P ↔ χ (p : ZMod m) = 1)) (A K : ℝ) :
    ∀ᶠ X : ℝ in atTop, K * Real.log (lam X) ≤ halfMismatch P A X :=
  LambertDigits.Partial.negativeCharacterMismatchDominatesLog
    LambertDigits.Primes.SiegelWalfisz.powers_block_transfer_without_additional_assumption
    LambertDigits.Primes.SiegelWalfisz.small_l_quotient_bound P hm χ hχ B hactive A K

end LambertDigits.Distribution
