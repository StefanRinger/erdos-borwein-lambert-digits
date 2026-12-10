import LambertDigits.Primes.SiegelWalfisz.LDefinitions
import LambertDigits.Primes.SiegelWalfisz.LambertKernel
import LambertDigits.Primes.SiegelWalfisz.LambertDefinitions
import LambertDigits.Foundations.Canonical.PrimeInputs.Assumptions
import LambertDigits.PrimeInputs.LargeHeightPrimePowers
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The proof note was completed before these files. Target contracts
are imported unchanged from the canonical LambertDigits.PrimeInputs.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical

namespace LambertDigits.Primes.SiegelWalfisz

/-- The right horizontal integration endpoint; only `x≥2` is used. -/
def sigmaBoundary (x : ℝ) : ℝ := 1 + 1 / Real.log x

/-- The sign is `-t`, matching `LambertDigits.PrimeInputs.archPhase t`.
-/
def horizontalLogIntegral {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t a b : ℝ) : ℂ :=
  ∫ σ in sigmaBoundary b..sigmaBoundary a, -(lQuotient χ σ (-t))

/-- The weight after elementary integration of `n^(-σ)` in σ. -/
def powerWeight (a b : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (-1 / Real.log b) - (n : ℝ) ^ (-1 / Real.log a)

def powerEulerTerm {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t a b : ℝ) (n : ℕ) : ℂ :=
  LambertDigits.PrimeInputs.logEulerCoeff χ t n * (powerWeight a b n : ℂ)

def powerEulerBlock {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t a b : ℝ) : ℂ :=
  ∑' n : ℕ, powerEulerTerm χ t a b n

/-- A completely real error coefficient independent of the character. -/
def primeWeightError (a b : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then
    |powerWeight a b n - (if a < (n : ℝ) ∧ (n : ℝ) ≤ b then 1 else 0)| /
      (n : ℝ)
  else 0

end LambertDigits.Primes.SiegelWalfisz
