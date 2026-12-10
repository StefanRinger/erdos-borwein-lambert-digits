import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Root
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! # Shared definitions for the elementary Erdős–Borwein obstruction

All sums in the arithmetic mean arguments are over positive integers. In
particular the harmless convention `h 0 = 1` is never used in such a sum.
`oddSquareRoot` is the square root in the divisibility lattice, not `Nat.sqrt`.
-/

namespace LambertDigits.Digits.Foundation.BinaryObstruction

/-- The sum of the canonical binary digits. -/
def bitSum (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-- Number of positive divisors, with Mathlib's convention `tau 0 = 0`. -/
def tau (n : ℕ) : ℕ := n.divisors.card

/-- Cost of the contribution of the prime 2 to the divisor function. -/
def h (n : ℕ) : ℕ := bitSum (n.factorization 2 + 1)

/-- Its positive divisors are precisely the odd square divisors of `n`. -/
def oddSquareRoot (n : ℕ) : ℕ := Nat.floorRoot 2 (ordCompl[2] n)

end LambertDigits.Digits.Foundation.BinaryObstruction
