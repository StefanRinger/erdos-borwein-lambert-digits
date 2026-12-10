import LambertDigits.Pisot.Twist.BasicData
import LambertDigits.NumberFields.Quadratic.Fibonacci

/-! # Literal quadratic and Fibonacci prime-index sums -/

noncomputable section
open LambertDigits.Pisot.Geometry
open scoped Classical BigOperators

namespace LambertDigits.Pisot.Twist

def primeUSeries (k ε : ℤ) (A : Set ℕ) : ℝ :=
  ∑' p : ℕ+, if (p : ℕ) ∈ A then
    (1 : ℝ) / (LambertDigits.Pisot.Transfer.quadraticU k ε (p : ℕ) : ℝ) else 0

def primeVSeries (k ε : ℤ) (A : Set ℕ) : ℝ :=
  ∑' p : ℕ+, if (p : ℕ) ∈ A then
    (1 : ℝ) / (LambertDigits.Pisot.Transfer.quadraticV k ε (p : ℕ) : ℝ) else 0

def fibonacciPrimeSeries (A : Set ℕ) : ℝ :=
  ∑' p : ℕ+, if (p : ℕ) ∈ A then
    (1 : ℝ) / (Nat.fib (p : ℕ) : ℝ) else 0

def lucasNumbers : ℕ → ℤ := LambertDigits.Pisot.Transfer.quadraticV 1 (-1)

def lucasPrimeSeries (A : Set ℕ) : ℝ :=
  ∑' p : ℕ+, if (p : ℕ) ∈ A then (1 : ℝ) / (lucasNumbers (p : ℕ) : ℝ) else 0

/-- The complete literal conclusion of Corollary, including its examples.
-/
def primeIndexStatement : Prop :=
  (∀ (k ε : ℤ), LambertDigits.Pisot.Transfer.QuadraticParameters k ε →
    ∀ (A : Set ℕ), (∀ p ∈ A, p.Prime) →
      (IsBetaNormal (LambertDigits.Pisot.Transfer.quadraticBeta k ε) (primeUSeries k ε A) ↔
        PrimeReciprocalDivergence A) ∧
      (IsBetaNormal (LambertDigits.Pisot.Transfer.quadraticBeta k ε) (primeVSeries k ε A) ↔
        PrimeReciprocalDivergence A) ∧
      (PrimeReciprocalDivergence A →
        primeUSeries k ε A ∉ IntermediateField.adjoin ℚ
          ({LambertDigits.Pisot.Transfer.quadraticBeta k ε} : Set ℝ) ∧
        primeVSeries k ε A ∉ IntermediateField.adjoin ℚ
          ({LambertDigits.Pisot.Transfer.quadraticBeta k ε} : Set ℝ))) ∧
  (IsBetaNormal Real.goldenRatio (fibonacciPrimeSeries {p : ℕ | p.Prime}) ∧
    IsBetaNormal Real.goldenRatio (lucasPrimeSeries {p : ℕ | p.Prime}) ∧
    fibonacciPrimeSeries {p : ℕ | p.Prime} ∉
      IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ) ∧
    lucasPrimeSeries {p : ℕ | p.Prime} ∉
      IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ)) ∧
  (∀ (β : ℝ), IsPisot β → ∀ (A : Set ℕ), (∀ p ∈ A, p.Prime) →
    (IsBetaNormal β (primePlusSeries β A) ↔ PrimeReciprocalDivergence A))

end LambertDigits.Pisot.Twist
