import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Ring.GeomSum

/-! # Literal coefficients of the quadratic reciprocal identities -/

noncomputable section
namespace LambertDigits.NumberFields.Quadratic

/-- The nonprincipal character modulo four, as an arithmetic function. -/
def chi4AF : ArithmeticFunction ℤ :=
  ⟨fun n => ZMod.χ₄ (n : ZMod 4), rfl⟩

/-- The actual character divisor sum. Its odd-divisor form is proved separately. -/
def h : ArithmeticFunction ℤ := chi4AF * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)

def hOdd (n : ℕ) : ℤ := if Odd n then h n else 0

def hEven (n : ℕ) : ℤ := if Even n then h n else 0

/-- The divisor-count function restricted to odd positive indices. -/
def oddTau (n : ℕ) : ℤ := if Odd n then (n.divisors.card : ℤ) else 0

end LambertDigits.NumberFields.Quadratic
