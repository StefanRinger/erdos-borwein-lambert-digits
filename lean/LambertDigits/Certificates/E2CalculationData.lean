import LambertDigits.Certificates.Q2Calculation

open Finset
open scoped BigOperators

namespace LambertDigits.Certificates

/-- Exact unnormalised coefficient of an additive mark sum. -/
def e2FiniteSumCoefficient (C m : ℕ) (w : Fin (C + 1) → ℚ) (n : ℕ) : ℚ :=
  ∑ a : Fin m → Fin (C + 1),
    if (∑ j, (a j).val) = n then ∏ j, w (a j) else 0

/-- Finite Poisson-count lower coefficient, retaining counts zero through M. -/
def e2FinitePoissonCoefficient (C M : ℕ) (e : ℚ)
    (w : Fin (C + 1) → ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (M + 1), e / (k.factorial : ℚ) * e2FiniteSumCoefficient C k w n

/-- Exact finite carry-even coefficient for arbitrary column lower weights. -/
def e2FiniteCarryEvenCoefficient (C J : ℕ) (w : Fin (C + 1) → ℚ) : ℚ :=
  ∑ a : Fin J → Fin (C + 1),
    if carryNat J (boundedColumnVector a) % 2 = 0 then ∏ j, w (a j) else 0

/-- Complementary carry event, with no zero/one ambiguity at integer boundaries. -/
def e2FiniteCarryOddCoefficient (C J : ℕ) (w : Fin (C + 1) → ℚ) : ℚ :=
  ∑ a : Fin J → Fin (C + 1),
    if carryNat J (boundedColumnVector a) % 2 ≠ 0 then ∏ j, w (a j) else 0

end LambertDigits.Certificates
