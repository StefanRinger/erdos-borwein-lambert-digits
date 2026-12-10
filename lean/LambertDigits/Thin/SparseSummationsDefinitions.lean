import LambertDigits.Thin.SparseEvents
import LambertDigits.Thin.SparseRoughness

/-! # The four literal right-hand sides and their finite sum -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Thin

def sparseFirstShiftBound (a b z T X : ℕ) (i : ℤ) : ℝ :=
  (if (Nat.gcd a b : ℤ) ∣ i then 1 else 0) *
    (Nat.gcd a b : ℝ) * smallPrimeWeight z a / a +
    (if a ≤ X then (1 : ℝ) / T else 0)

def sparseFirstCenterBound (a b z T X : ℕ) : ℝ :=
  (if IsZRough z (a / Nat.gcd a b) then 1 else 0) *
    (1 / ((a / Nat.gcd a b : ℕ) : ℝ) + (if a ≤ X then (1 : ℝ) / T else 0))

def sparseSecondShiftBound (a b M z T X : ℕ) (i : ℤ) : ℝ :=
  (if (Nat.gcd (Nat.gcd a b) M : ℤ) ∣ i then 1 else 0) *
    (Nat.gcd (Nat.gcd a b) M : ℝ) * (smallPrimeWeight z a) ^ 2 / a +
    (if a ≤ 2 * X then (1 : ℝ) / T else 0)

def sparseSecondCenterBound (a b M z T X : ℕ) : ℝ :=
  (if IsZRough z (a / Nat.gcd a M) then 1 else 0) *
    ((Nat.gcd (Nat.gcd a b) M : ℝ) * smallPrimeWeight z a / a +
      (if a ≤ X then (1 : ℝ) / T else 0))

/-- The four paper bounds in the order E₁,E₂,E₃. A is later instantiated
as the positive remainder-support prefix up to 2X. -/
def sparseRhsSum (A : Finset ℕ) (b M z T X L₁ L₂ : ℕ) : ℝ :=
  (∑ a ∈ A, ∑ i ∈ sparseWindowOffsets L₁ L₂, sparseFirstShiftBound a b z T X i) +
  (∑ a ∈ A.erase b, sparseFirstCenterBound a b z T X) +
  (∑ a ∈ A, (sparseSecondCenterBound a b M z T X +
    ∑ i ∈ sparseWindowOffsets L₁ L₂, sparseSecondShiftBound a b M z T X i))

end LambertDigits.Thin
