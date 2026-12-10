module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-! # Common L-function definitions for the right-half-plane route

The three definitions are the complex point with prescribed real
and imaginary parts, the logarithmic derivative of the L-function
and the regularized zeta function.
-/

@[expose] public section

noncomputable section

namespace LambertDigits.Primes.SiegelWalfisz

def complexPoint (σ τ : ℝ) : ℂ := (σ : ℂ) + (τ : ℂ) * Complex.I

/-- The logarithmic derivative of the analytic continuation. -/
def lQuotient {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (σ τ : ℝ) : ℂ :=
  deriv χ.LFunction (complexPoint σ τ) / χ.LFunction (complexPoint σ τ)

/-- The analytically removed zeta pole has value 1 at 1, not 0. -/
def regularizedZeta (s : ℂ) : ℂ :=
  if s = 1 then 1 else (s - 1) * riemannZeta s

end LambertDigits.Primes.SiegelWalfisz
