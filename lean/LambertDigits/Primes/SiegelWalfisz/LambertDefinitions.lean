module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-! # Definitions of the regularized Lambert series

A separate public import process checked their unfolding with rfl
and their axiom lists.
-/

@[expose] public section

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Primes.SiegelWalfisz

/-- Index `n` represents the positive integer `n+1`. -/
def lambertTerm {q : ℕ} (χ : DirichletCharacter ℂ q)
    (x σ : ℝ) (n : ℕ) : ℂ :=
  χ ((n + 1 : ℕ) : ZMod q) *
    (((((n + 1 : ℕ) : ℝ) ^ (1 - σ)) /
      (Real.exp (((n + 1 : ℕ) : ℝ) / x) - 1) : ℝ) : ℂ)

/-- The regularized Lambert series, absolutely convergent for `x>0, σ≥1`. -/
def lambertH {q : ℕ} (χ : DirichletCharacter ℂ q) (x σ : ℝ) : ℂ :=
  ∑' n : ℕ, lambertTerm χ x σ n

/-- The finite divisor sum. No second notion of Dirichlet character is used. -/
def lambertCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, χ (d : ZMod q)

/-- The absolutely convergent exponentially weighted convolution series, only for n≥1. -/
def lambertS {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑' n : ℕ, lambertCoeff χ (n + 1) *
    (Real.exp (-((n + 1 : ℕ) : ℝ) / x) : ℂ)

/-- The concrete scale from the positive lower bound: `(6q)^2`. -/
def l1TestScale (q : ℕ) : ℝ := 36 * (q : ℝ) ^ (2 : ℕ)

end LambertDigits.Primes.SiegelWalfisz
