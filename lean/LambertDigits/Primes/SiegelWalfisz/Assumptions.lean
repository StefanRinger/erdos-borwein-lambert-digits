import LambertDigits.Primes.SiegelWalfisz.Foundations

/-! Each definition is a proposition, not an axiom declaration. The assembly module supplies a proof of each component.
The statements below specify the individual estimates.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical

namespace LambertDigits.Primes.SiegelWalfisz

/-- Full periods vanish; the remaining partial period has at most q terms. -/
def characterPartialSum : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ N : ℕ, ‖∑ n ∈ Finset.range N, χ ((n + 1 : ℕ) : ZMod q)‖ ≤ (q : ℝ)

/-- Nonnegativity of the real convolution coefficients. -/
def lambertCoeffPositive : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ^ (2 : ℕ) = 1 →
    ∀ n : ℕ, 0 ≤ (lambertCoeff χ n).re

/-- On squares, every local factor is at least one. -/
def lambertSquareCoeff : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ^ (2 : ℕ) = 1 →
    ∀ m : ℕ, 1 ≤ m → 1 ≤ (lambertCoeff χ (m ^ (2 : ℕ))).re

/-- Absolute summability of the exponential convolution series. -/
def lambertSeriesSummable : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ), 0 < x →
    Summable (fun n : ℕ => lambertCoeff χ (n + 1) *
      (Real.exp (-((n + 1 : ℕ) : ℝ) / x) : ℂ))

/-- Absolute summability of the regularized Lambert series. -/
def lambertRegularizedSummable : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (x σ : ℝ),
    0 < x → 1 ≤ σ → Summable (lambertTerm χ x σ)

/-- Finite Abel summation and absolute series for σ>1, NOT a boundary tsum. -/
def lambertAbelBound : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ x : ℝ, 0 < x → ∀ σ : ℝ, 1 < σ →
      ‖lambertH χ x σ - (x : ℂ) * χ.LFunction (σ : ℂ)‖ ≤ (q : ℝ)

/-- Dominated convergence with a geometric majorant independent of σ. -/
def lambertLimit : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ), 0 < x →
    Tendsto (fun σ : ℝ => lambertH χ x σ) (𝓝[>] (1 : ℝ))
      (𝓝 (lambertH χ x 1))

/-- Absolute Fubini reordering by the product of positive natural numbers. -/
def lambertConvolution : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ), 0 < x →
    lambertH χ x 1 = lambertS χ x

/-- Finite selection of the 6q distinct square terms; no L-function. -/
def lambertSquareBound : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ^ (2 : ℕ) = 1 →
    2 * (q : ℝ) ≤ (lambertS χ (l1TestScale q)).re

/-- The intermediate target for every real nonprincipal χ, including imprimitive ones. -/
def realL1LowerBound : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    χ ^ (2 : ℕ) = 1 → 1 / (36 * (q : ℝ)) ≤ ‖χ.LFunction 1‖

/-- Periodic Abel continuation and differentiation on the closed strip. -/
def nonPrincipalCharacterGrowth : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ σ τ : ℝ, 1 ≤ σ → σ ≤ 2 →
      ‖χ.LFunction (complexPoint σ τ)‖ ≤ (q : ℝ) * (|τ| + 2) ∧
      ‖deriv χ.LFunction (complexPoint σ τ)‖ ≤ 2 * (q : ℝ) * (|τ| + 2)

/-- Uniform local analysis on the entire right strip, without X or a prime block. -/
def smallLQuotientBound : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ σ τ : ℝ, 1 < σ → σ ≤ 2 →
        ‖lQuotient χ σ τ‖ ≤ C * ((q : ℝ) * (|τ| + 2)) ^ (7 : ℕ)

/-- The zeta bound away from the pole, from three-four-one and elementary continuation. -/
def zetaFarQuotientBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ σ τ : ℝ, 1 < σ → σ ≤ 2 → 1 ≤ |τ| →
    ‖lQuotient (1 : DirichletCharacter ℂ 1) σ τ‖ ≤
      C * (|τ| + 2) ^ (5 : ℕ)

/-- A compact remainder after explicit pole removal; σ>1 excludes the pole value. -/
def zetaPoleRemainderBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ σ τ : ℝ, 1 < σ → σ ≤ 2 → |τ| ≤ 1 →
    ‖lQuotient (1 : DirichletCharacter ℂ 1) σ τ +
      1 / (complexPoint σ τ - 1)‖ ≤ C

/-- A purely real weight estimate from the existing Mertens upper bound,
for arbitrary endpoints. The alternative hand argument uses Chebyshev. -/
def primePowersWeightError : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, 2 ≤ a → a ≤ b →
    Summable (primeWeightError a b) ∧
      (∑' n : ℕ, primeWeightError a b n) ≤ C

/-- Exact integration of the Mangoldt series on a compact σ interval. -/
def horizontalEulerIdentity : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t a b : ℝ),
    2 ≤ a → a ≤ b →
      Summable (powerEulerTerm χ t a b) ∧
      horizontalLogIntegral χ t a b = powerEulerBlock χ t a b

/-- Universal transfer, independent of q, χ, t and both endpoints. -/
def powersBlockTransfer : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t a b : ℝ),
      2 ≤ a → a ≤ b →
        ‖LambertDigits.PrimeInputs.primeBlockSum χ t a b - horizontalLogIntegral χ t a b‖ ≤ C

end LambertDigits.Primes.SiegelWalfisz
