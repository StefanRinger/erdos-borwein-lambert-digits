

import LambertDigits.Applications.Extensions.ThinPisot

noncomputable section
open LambertDigits.Pisot.Geometry LambertDigits.Averages
open scoped Classical BigOperators symmDiff

namespace LambertDigits.Distribution

/-- Paper: cor:thin (Corollary 7.4), the complete literal positive-index
normality criterion and consequent field exclusion, with the inherited
closed Pisot sources discharged. -/
theorem thinPisot
    (β : ℝ) (hβ : IsPisot β) (f : ℕ → ℤ)
    (hf : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m * n) = f m + f n)
    (hgrowth : ∃ C : ℝ, ∀ p j : ℕ, p.Prime → 1 ≤ j →
      |(f (p ^ j) : ℝ)| ≤ C * (j : ℝ))
    (c : ℕ → ℤ) (hc : Summable (fun a : ℕ => |(c a : ℝ)| / a)) :
    (IsBetaNormal β
      (∑' n : ℕ+, ((f (n : ℕ) + fullDivisorSum c (n : ℕ) : ℤ) : ℝ) /
        β ^ (n : ℕ)) ↔
      ¬ Summable (fun p : Nat.Primes =>
        if f (p : ℕ) = 0 then (0 : ℝ) else ((p : ℕ) : ℝ)⁻¹)) ∧
    ((¬ Summable (fun p : Nat.Primes =>
        if f (p : ℕ) = 0 then (0 : ℝ) else ((p : ℕ) : ℝ)⁻¹)) →
      (∑' n : ℕ+, ((f (n : ℕ) + fullDivisorSum c (n : ℕ) : ℤ) : ℝ) /
        β ^ (n : ℕ)) ∉ IntermediateField.adjoin ℚ ({β} : Set ℝ)) :=
  LambertDigits.Applications.Extensions.thinPisot β hβ f hf hgrowth c hc

/-- Paper: cor:thin (Corollary 7.4), the complete literal positive-index
normality criterion and consequent field exclusion, with the inherited
closed Pisot sources discharged. -/
theorem thinSetPisot
    (β : ℝ) (hβ : IsPisot β) (A P : Set ℕ)
    (hP : ∀ p ∈ P, p.Prime)
    (hthin : Summable (fun n : ℕ => if n ∈ A ∆ P then (n : ℝ)⁻¹ else 0)) :
    (IsBetaNormal β
      (∑' a : ℕ+, if (a : ℕ) ∈ A then 1 / (β ^ (a : ℕ) - 1) else 0) ↔
      ¬ Summable (fun p : ℕ => if p ∈ P then (p : ℝ)⁻¹ else 0)) ∧
    ((¬ Summable (fun p : ℕ => if p ∈ P then (p : ℝ)⁻¹ else 0)) →
      (∑' a : ℕ+, if (a : ℕ) ∈ A then 1 / (β ^ (a : ℕ) - 1) else 0) ∉
        IntermediateField.adjoin ℚ ({β} : Set ℝ)) :=
  LambertDigits.Applications.Extensions.thinSetPisot β hβ A P hP hthin

end LambertDigits.Distribution

#print axioms LambertDigits.Distribution.thinPisot
#print axioms LambertDigits.Distribution.thinSetPisot
