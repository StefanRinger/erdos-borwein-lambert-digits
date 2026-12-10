import LambertDigits.PrimeInputs.Foundations
import LambertDigits.Foundations.Canonical.Collision.Assumptions
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-! # Literature and explicitly named inputs

`def...: Prop` does not postulate a proof. Every use of an input named
here is visible in the theorem statement.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical

namespace LambertDigits.PrimeInputs

/-- The nonpretentious case of TT Theorem.

One positive absolute c suffices. The positive constants for the hypothesis,
both errors and the O-shifts ALL precede X,L,g₁,g₂. E precedes all test
parameters. The scale range X≥2 is the literal start of the theorem,
without an additional asymptotic threshold. `δ_N = 0` has already been inserted.
-/
def TaoTeraevainen31ii : Prop :=
  ∃ c K C_E C_K H : ℝ,
    0 < c ∧ 0 < K ∧ 0 < C_E ∧ 0 < C_K ∧ 0 < H ∧
    ∀ X : ℝ, 2 ≤ X →
      ∀ (g₁ g₂ : ℕ → ℂ),
        LambertDigits.Collision.OneBoundedMultiplicative g₁ →
        LambertDigits.Collision.OneBoundedMultiplicative g₂ →
        ∀ L : ℝ, 1 ≤ L → L ≤ Real.log X →
          K * L ≤ Real.exp (M g₁ (X ^ (2 : ℕ)) (modulusBound X)) →
          ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (Real.sqrt X) X ∧
            (∫ u in E, (1 : ℝ) / u) / Real.log X ≤ C_E * L ^ (-c) ∧
            ∀ (W : ℕ) (b h₁ h₂ : ℤ), 1 ≤ W →
              (W : ℝ) ≤ L ^ c →
              |(b : ℝ)| ≤ H * L ^ c →
              |(h₁ : ℝ)| ≤ H * L ^ c →
              |(h₂ : ℝ)| ≤ H * L ^ c → h₁ ≠ h₂ →
              ∀ N : ℝ, N ∈ Set.Icc (Real.sqrt X) X → N ∉ E →
                ‖LambertDigits.Collision.normalizedCorrelation g₁ g₂ W b h₁ h₂ N‖ ≤
                  C_K * L ^ (-c)

/-- Paper (3.58): one absolute constant c₁; only X₀ may depend on A. -/
def primeDistance : Prop :=
  ∃ c₁ : ℝ, 0 < c₁ ∧
    ∀ A : ℝ, 1 ≤ A → ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ (g : ℕ → ℂ) (ϑ : ℝ),
        primeValueHypothesis A X g ϑ →
        c₁ * Real.sqrt (LambertDigits.Collision.lambda X) ≤
          M g (X ^ (2 : ℕ)) (modulusBound X)

/-- The von Mangoldt sum in a natural-number residue class; it is the
classes, not the Dirichlet characters used, that are primitive in the theorem. -/
def progressionPsi (x : ℝ) (q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % q = a % q),
    ArithmeticFunction.vonMangoldt n

/-- Siegel–Walfisz in progression form from Tao, 254A Notes 2, Exercise 64,
first display: exponential error for q ≤ log^A x. Constants may depend
on A and are not asserted to be effective. -/
def SiegelWalfisz : Prop :=
  ∀ A : ℝ, 0 < A → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ x : ℝ, 2 ≤ x → ∀ q a : ℕ, 1 ≤ q → Nat.Coprime a q →
      (q : ℝ) ≤ (Real.log x) ^ A →
      |progressionPsi x q a - x / (Nat.totient q : ℝ)| ≤
        C * x * Real.exp (-c * Real.sqrt (Real.log x))

/-- A consequence of SW sufficient for our partial summation.
Fixed error power 2, uniformly for every character modulo q≤log y.
This is named as an intermediate contract, not as an additional literature citation. -/
def primeLogSiegelWalfisz : Prop :=
  ∃ C y₀ : ℝ, 0 < C ∧ Real.exp 1 ≤ y₀ ∧
    ∀ y : ℝ, y₀ ≤ y → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log y →
      ∀ χ : DirichletCharacter ℂ q,
        ‖primeLogSum χ y - (if χ = 1 then (y : ℂ) else 0)‖ ≤
          C * y / (Real.log y) ^ (2 : ℕ)

/-- Khale, Q. J. Math. 75 (2024), Theorem 1.1, first range.
This explicitly uses the analytic continuation `LFunction`, rather than
the Dirichlet series totalized outside its half-plane of convergence. -/
def khaleZeroFree : Prop :=
  ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ (χ : DirichletCharacter ℂ q) (s : ℂ),
    10 ≤ |s.im| →
    1 - 1 / ((21 / 2 : ℝ) * Real.log (q : ℝ) +
      (123 / 2 : ℝ) * (Real.log |s.im|) ^ (2 / 3 : ℝ) *
        (Real.log (Real.log |s.im|)) ^ (1 / 3 : ℝ)) ≤ s.re →
    χ.LFunction s ≠ 0

/-- Paper (3.59), small height and a nonprincipal character.
This is our own intermediate analytic step, not a literature citation. -/
def primeBlockSmallHeight : Prop :=
  ∃ C X₀ : ℝ, 0 < C ∧ Real.exp (Real.exp 1) ≤ X₀ ∧
    ∀ X : ℝ, X₀ ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ modulusBound X →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ,
        |t| < 10 * LambertDigits.Collision.lambda X →
        ‖primeBlockSum χ t (blockLowerBound X) X‖ ≤ C

/-- Paper (3.59), large height and an arbitrary character.
-/
def primeBlockLargeHeight : Prop :=
  ∃ C X₀ : ℝ, 0 < C ∧ Real.exp (Real.exp 1) ≤ X₀ ∧
    ∀ X : ℝ, X₀ ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ modulusBound X →
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
        10 * LambertDigits.Collision.lambda X ≤ |t| → |t| ≤ X ^ (2 : ℕ) →
        ‖primeBlockSum χ t (blockLowerBound X) X‖ ≤ C

/-- The medium-height principal-character case of the paper proof:
the oscillatory prime reciprocal sum in the window used there is uniformly bounded. -/
def primeBlockMeanHeight : Prop :=
  ∃ C X₀ : ℝ, 0 < C ∧ Real.exp (Real.exp 1) ≤ X₀ ∧
    ∀ X : ℝ, X₀ ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ modulusBound X →
      ∀ t : ℝ, (Real.log X) ^ (-1 / 2 : ℝ) ≤ |t| →
        |t| < 10 * LambertDigits.Collision.lambda X →
        ‖primeBlockSum (1 : DirichletCharacter ℂ q) t
          (meanLowerBound X) (X ^ (2 : ℕ))‖ ≤ C

/-- Named reduction contract, fully established in the reduction module.
It is not a remaining hypothesis of the final result. -/
def correlationReduction : Prop :=
  TaoTeraevainen31ii → primeDistance → LambertDigits.Collision.correlationImport

end LambertDigits.PrimeInputs
