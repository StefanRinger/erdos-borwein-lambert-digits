import LambertDigits.Pisot.Geometry.Definitions
import LambertDigits.Resonance.ZeroBlocks.Definitions

/-! Exact positive-index series and the active-prime divergence criterion. -/

noncomputable section

namespace LambertDigits.Pisot.Geometry

/-- The real number in Theorem, with exactly the positive indices.
-/
def betaSeries (β : ℝ) (u : ℕ → ℤ) : ℝ :=
  ∑' n : ℕ+, (u (n : ℕ) : ℝ) / β ^ (n : ℕ)

/-- This is the existing series at an integer base, without reindexing. -/
theorem betaSeries_natCast (B : ℕ) (u : ℕ → ℤ) :
    betaSeries (B : ℝ) u = LambertDigits.Resonance.ZeroBlocks.seriesValue B u := rfl

/-- Divergence of the nonnegative reciprocal-prime series over active primes.
For a nonnegative series, nonsummability is precisely divergence to infinity. -/
def ActivePrimeDivergence (f : ℕ → ℤ) : Prop :=
  ¬ Summable (fun p : Nat.Primes =>
    if f (p : ℕ) = 0 then (0 : ℝ) else ((p : ℕ) : ℝ)⁻¹)

end LambertDigits.Pisot.Geometry
