import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Order.Interval.Finset.Nat

/-! # Basic notions for the correlation theorem

These definitions fix the conventions of the correlation proposition. In particular, multiplicativity is
required only for coprime arguments, not complete multiplicativity.
The value at zero is unspecified.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical

namespace LambertDigits.Collision

/-- `e(v) = exp(2πiv)`, paper line 2071. -/
def ePhase (v : ℝ) : ℂ := Complex.exp (((2 * Real.pi * v : ℝ) : ℂ) * Complex.I)

/-- The closed unit disk; zeros are allowed.
Paper 2087–2088, 2110–2113. -/
def OneBoundedMultiplicative (g : ℕ → ℂ) : Prop :=
  (∀ n : ℕ, ‖g n‖ ≤ 1) ∧ g 1 = 1 ∧
    ∀ m n : ℕ, Nat.Coprime m n → g (m * n) = g m * g n

/-- `δ ≤ ‖θ‖_(ℝ/ℤ)` written out without choosing a nearest integer
representative: every `k ∈ ℤ` is at distance at least `δ`.
This is exactly the distance condition from paper 2092. -/
def distanceOfIntegers (δ θ : ℝ) : Prop := ∀ k : ℤ, δ ≤ |θ - (k : ℝ)|

/-- The outer quantity `λ` depends exclusively on `X`. -/
def lambda (X : ℝ) : ℝ := Real.log (Real.log X)

/-- Extension by zero to nonpositive integer arguments. In the application
range, all shifted sources are positive (paper 2434), so this extension
introduces neither an additional prime value condition nor a boundary
convention for the theorem. -/
def integerValuedExtension (g : ℕ → ℂ) (n : ℤ) : ℂ :=
  if 0 < n then g n.toNat else 0

/-- The arithmetic average in Proposition, paper 2103–2104.
Here `b` denotes the residue class, not the later source gap.
The source convention is literally `u < n ≤ 2u`.
-/
def normalizedCorrelation (g₁ g₂ : ℕ → ℂ) (W : ℕ) (b h₁ h₂ : ℤ)
    (u : ℝ) : ℂ :=
  ((W : ℂ) / (u : ℂ)) *
    ∑ n ∈ (Ioc ⌊u⌋₊ ⌊2 * u⌋₊).filter
      (fun n : ℕ => (n : ℤ) % (W : ℤ) = b % (W : ℤ)),
      integerValuedExtension g₁ ((n : ℤ) + h₁) *
        integerValuedExtension g₂ ((n : ℤ) + h₂)

/-- The logarithmic integral in the paper, with fixed outer `X`.
The endpoints of the Lebesgue integral do not affect its value; `Icc`
denotes the same integral as the printed interval notation.
The norm is inside the integral. -/
def logarithmicMean (F : ℝ → ℝ) (X : ℝ) : ℝ :=
  (∫ u in Set.Icc (Real.sqrt X) X, F u / u) / Real.log X

end LambertDigits.Collision
