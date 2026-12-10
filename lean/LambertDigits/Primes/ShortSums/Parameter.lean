import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Two fixed scales for the unchanged high-height block. -/
noncomputable section
namespace LambertDigits.Primes.ShortSums

/-- A separate width for the unchanged block starting at exp((log X)^(3/4)). -/
def width (X : ℝ) : ℝ :=
  (1 / 1000 : ℝ) * (Real.log X) ^ (-(17 / 24 : ℝ))

/-- A disk radius sufficient for the slightly narrower box. -/
def landauRadius (X : ℝ) : ℝ := (Real.log X) ^ (-(2 / 3 : ℝ))

end LambertDigits.Primes.ShortSums
