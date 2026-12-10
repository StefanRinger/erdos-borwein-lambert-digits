import LambertDigits.Applications.Natural.MainPisot

noncomputable section
open Finset LambertDigits.Resonance.ZeroBlocks LambertDigits.Binary.PrimeFactorPowers
open scoped Classical BigOperators
namespace LambertDigits.Distribution

/-- Paper: thm:main-pisot (Main Theorem), both parts and all named
examples, with full greedy Parry normality and no analytic premise. Source: LambertDigits.Applications.Natural.mainPisot.
-/
theorem mainPisot :
    (∀ (β : ℝ), LambertDigits.Pisot.Geometry.IsPisot β → ¬LambertDigits.Pisot.Geometry.IsIntegerBase β →
      (∀ (a : ℕ) (g : ℕ → ℤ), IsM a g → LambertDigits.Pisot.Geometry.IsBetaNormal β (LambertDigits.Pisot.Geometry.betaSeries β g)) ∧
      (∀ a : ℕ, 2 ≤ a →
        LambertDigits.Pisot.Geometry.IsBetaNormal β (∑' n : ℕ+, (a : ℝ) ^ LambertDigits.Digits.Laws.omega (n : ℕ) / β ^ (n : ℕ)) ∧
        LambertDigits.Pisot.Geometry.IsBetaNormal β
          (∑' n : ℕ+, (a : ℝ) ^ ArithmeticFunction.cardFactors (n : ℕ) / β ^ (n : ℕ))) ∧
      (∀ k : ℕ, 2 ≤ k → LambertDigits.Pisot.Geometry.IsBetaNormal β
        (∑' n : ℕ+, (LambertDigits.Applications.Classical.orderedDivisorCount k (n : ℕ) : ℝ) / β ^ (n : ℕ))) ∧
      LambertDigits.Pisot.Geometry.IsBetaNormal β (LambertDigits.Pisot.Transfer.erdosBorweinBeta β)) ∧
    (∀ (β : ℝ), LambertDigits.Pisot.Geometry.IsPisot β → ∀ f : ℕ → ℤ,
      (∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n) →
      (∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j → |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ)) →
      (LambertDigits.Pisot.Geometry.IsBetaNormal β (LambertDigits.Pisot.Geometry.betaSeries β f) ↔
        ¬Summable (fun p : Nat.Primes =>
          if f (p : ℕ) = 0 then (0 : ℝ) else ((p : ℕ) : ℝ)⁻¹))) :=
  LambertDigits.Applications.Natural.mainPisot

end LambertDigits.Distribution
#print axioms LambertDigits.Distribution.mainPisot
