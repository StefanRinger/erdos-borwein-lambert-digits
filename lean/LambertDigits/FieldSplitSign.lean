import LambertDigits.NumberFields.Words.SplitSignInitial

/-! # The uniform split-prime character bound from the first cutoff -/
noncomputable section
open LambertDigits.NumberFields.Binary.TwistedIdeals
namespace LambertDigits

/-- `lem:fields-split-sign`,  the fixed exceptional prime support,
uniformity in every primitive quadratic conductor and character, and the
one-sided bound for every real cutoff at least three.
-/
theorem split_prime_character_bound
    (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L] :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧
      ∃ C : ℝ, 0 < C ∧
      ∀ q : ℕ, ∀ hq : NeZero q, ∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive → χ.IsQuadratic → ¬ q.primeFactors ⊆ S →
      ∀ x : ℝ, 3 ≤ x →
      twistedSplitReciprocalSum L χ x ≤
        C * (1 + Real.log (Real.log (3 * (q : ℝ)))) :=
  LambertDigits.NumberFields.Words.split_prime_character_bound L

#print axioms split_prime_character_bound
end LambertDigits
