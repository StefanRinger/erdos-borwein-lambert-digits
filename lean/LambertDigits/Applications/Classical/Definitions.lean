import LambertDigits.Foundations.Canonical.Facades.Foundations_Entropy.PreparationKernel
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Nat.Factorial.Basic

/-! # Definitions for thin Lambert series

The Lambert series includes all positive indices, in particular `a = 1`.
The additional natural index zero contributes zero because of division by
zero in Lean. The thinness assumption is always explicit; a nonconvergent
`tsum` is not used as a series.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Applications.Classical

/-- The weighted absolute summability.
-/
def IsThin (c : ℕ → ℤ) : Prop :=
  Summable (fun a : ℕ => |(c a : ℝ)| / a)

/-- The actual full Lambert series; its term at zero is zero. -/
def lambertSeries (B : ℕ) (c : ℕ → ℤ) : ℝ :=
  ∑' a : ℕ, (c a : ℝ) / ((B : ℝ) ^ a - 1)

/-- The remainder quotient `u_a(N)` in the joint congruence (9.1). -/
def displacementKernel (B N a : ℕ) : ℝ :=
  ((B : ℝ) ^ (N % a) - 1) / ((B : ℝ) ^ a - 1)

/-- The signed shift `D_N` from (9.1). -/
def thinDisplacement (B : ℕ) (c : ℕ → ℤ) (N : ℕ) : ℝ :=
  ∑' a : ℕ, (c a : ℝ) * displacementKernel B N a

/-- The nonnegative majorant in (9.2), before truncation. -/
def thinMajorant (B : ℕ) (c : ℕ → ℤ) (N : ℕ) : ℝ :=
  ∑' a : ℕ, |(c a : ℝ)| * displacementKernel B N a

/-- All but finitely many coefficients have the same weak sign. -/
def EventuallyOneSign (c : ℕ → ℤ) : Prop :=
  (∃ k : ℕ, ∀ a : ℕ, k < a → 0 ≤ c a) ∨
    (∃ k : ℕ, ∀ a : ℕ, k < a → c a ≤ 0)

/-- The exact strict approximation bound of Proposition.
-/
def BadicApproximationBound (B : ℕ) (x : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ h₀ : ℕ, 1 ≤ h₀ ∧
    ∀ h : ℕ, h₀ ≤ h → ∀ p : ℤ,
      (B : ℝ) ^ (-(1 + η) * (h : ℝ)) <
        |x - (p : ℝ) / (B : ℝ) ^ h|

/-- The indicator sequence of a set of natural indices. -/
def setCoefficients (A : Set ℕ) (a : ℕ) : ℤ :=
  if a ∈ A then 1 else 0

/-- `X_A` from Erdős' Problem 257; the possible index zero contributes nothing. -/
def erdos257Series (A : Set ℕ) : ℝ :=
  lambertSeries 2 (setCoefficients A)

/-- Reciprocal divergence. The terms are nonnegative; zero contributes nothing. -/
def ReciprocalDivergence (A : Set ℕ) : Prop :=
  ¬ Summable (fun a : ℕ => if a ∈ A then (1 : ℝ) / a else 0)

end LambertDigits.Applications.Classical
