import LambertDigits.Divisors.RightReturnEquivalence

/-! # The literal one-sided radix-return equivalence -/
noncomputable section
open Filter
open scoped Classical Topology
namespace LambertDigits

/-- the one-sided paragraph after `thm:pisot-large-divisors`:
strict right returns modulo one are equivalent to infinitely many
recurrences of every actual initial radix block with a larger continuation.
-/
theorem integer_base_right_returns_iff_initial_digit_blocks
    {B : ℕ} (hB : 2 ≤ B) (x : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
      1 ≤ N ∧ ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ ∃ z : ℤ,
        (B : ℝ)^N*x = x+δ+z) ↔
    (∀ k : ℕ, ∃ᶠ N : ℕ in atTop, 1 ≤ N ∧
      Int.fract x < Int.fract ((B : ℝ)^N*x) ∧
      ∀ j : ℕ, j < k →
        LambertDigits.Averages.digit B ((B : ℝ)^(N+j)*x) =
          LambertDigits.Averages.digit B ((B : ℝ)^j*x)) :=
  LambertDigits.Divisors.right_returns_iff_initial_digit_blocks hB x

#print axioms integer_base_right_returns_iff_initial_digit_blocks
end LambertDigits
