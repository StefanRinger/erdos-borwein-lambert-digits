import LambertDigits.Primes.ShortSums.PowerSumsJacobi
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.HurwitzZeta
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! These propositions do not postulate proofs. Initially they were explicit
parameters in conditional theorems; every analytic interface needed here
now has an unconditional instance in LambertDigits.Primes.ShortSums. The definitions remain
as modular contracts. Neither a renamed block bound nor a box hypothesis
counts as an independent analytic component.
-/

noncomputable section
open Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Primes.ShortSums

/-- Counting form of the Vinogradov integral, with variables in `{1,...,N}`. -/
def vinogradovCount (s k N : ℕ) : ℕ :=
  ((Finset.univ : Finset ((Fin s → Fin N) × (Fin s → Fin N))).filter
    (fun xy => ∀ j ∈ Finset.Icc 1 k,
      (∑ i : Fin s, ((xy.1 i).val + 1) ^ j) =
        ∑ i : Fin s, ((xy.2 i).val + 1) ^ j)).card

/-- Classical mean value theorem with an intentionally coarse defect.
The absolute degree constant A precedes k and N; arbitrary C_k do not
suffice. Established by `vinogradov_mean`, including the singular branch. -/
def vinogradovMean : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ k N : ℕ, 2 ≤ k → 1 ≤ N →
    (vinogradovCount (10 * k ^ 2) k N : ℝ) ≤
      (k : ℝ) ^ (A * (k : ℝ) ^ 3) *
        (N : ℝ) ^ (20 * (k : ℝ) ^ 2 - (k : ℝ) * ((k : ℝ) + 1) / 2 +
          (k : ℝ) ^ 2 / 1000)

/-- Uniform in the shift and interval endpoint; exactly the
logarithmic exponential-sum contract required for partial summation. -/
def logarithmicSums : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ N R : ℕ, 2 ≤ N → N ≤ R → R ≤ 2 * N →
      ∀ u t : ℝ, 0 < u → u ≤ 1 → (N : ℝ) ≤ |t| →
        ‖∑ n ∈ Finset.Ioc N R,
          Complex.exp (-Complex.I * (t : ℂ) * (Real.log ((n : ℝ) + u) : ℂ))‖ ≤
          C * (N : ℝ) * Real.exp
            (-c * (Real.log (N : ℝ)) ^ (3 : ℕ) /
              (Real.log |t|) ^ (2 : ℕ))

/-- Korobov double sums and Taylor reduction. Established by
`mean_to_sums`, not merely a renaming of the mean value theorem. -/
def meanToSums : Prop := vinogradovMean → logarithmicSums

/-- Growth including dependence on the modulus and both sides
of Re s=1. The region to the right of 1 is needed for the Landau disks. -/
def lFunctionGrowth : Prop :=
  ∃ C B : ℝ, 0 < C ∧ 0 < B ∧
    ∀ (q : ℕ) [NeZero q], 1 ≤ q → ∀ χ : DirichletCharacter ℂ q,
      ∀ σ t : ℝ, (1 / 2 : ℝ) ≤ σ → σ ≤ 2 → 3 ≤ |t| →
        ‖χ.LFunction ⟨σ, t⟩‖ ≤
          C * (q : ℝ) ^ (max 0 (1 - σ)) *
            Real.exp (B * (max 0 (1 - σ)) ^ (3 / 2 : ℝ) * Real.log |t|) *
              (1 + Real.log (q : ℝ) + Real.log |t|)

/-- Partial summation, Hurwitz continuation, and residue-class
decomposition. Established by `sums_to_l_growth`. -/
def sumsToLGrowth : Prop := logarithmicSums → lFunctionGrowth

/-- Negative real logarithmic derivative, used meaningfully
only at points known to be nonvanishing. -/
def negReLogDeriv (f : ℂ → ℂ) (z : ℂ) : ℝ := -(deriv f z / f z).re

/-- Generic local Landau lemma with an explicitly specified zero.
No L-function, prime, or zero-free region is assumed. The constant C is absolute. -/
def localLandauLemma : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → ℂ) (z₀ : ℂ) (R M : ℝ),
    0 < R → 1 ≤ M → DifferentiableOn ℂ f (Metric.ball z₀ R) →
    f z₀ ≠ 0 →
    (∀ z ∈ Metric.ball z₀ R, ‖f z‖ ≤ Real.exp M * ‖f z₀‖) →
    (∀ z ∈ Metric.ball z₀ R, f z = 0 → z.re ≤ z₀.re) →
    negReLogDeriv f z₀ ≤ C * M / R ∧
      ∀ ρ ∈ Metric.ball z₀ (R / 4), f ρ = 0 → ρ.im = z₀.im →
        ρ.re < z₀.re →
        negReLogDeriv f z₀ ≤ C * M / R - 1 / (z₀.re - ρ.re)

/-- Pure logical connection of the three analytic interfaces.
Their individual proofs appear in the respective following modules. -/
theorem l_function_growth_of_mean
    (hMittelwert : vinogradovMean) (hSummen : meanToSums)
    (hWachstum : sumsToLGrowth) : lFunctionGrowth :=
  hWachstum (hSummen hMittelwert)

#print axioms l_function_growth_of_mean

/-! ## Separate route-check block: weak Hurwitz truncation -/

/-- Precise continuation step in the growth bridge.
The real representative `u ∈ (0,1]` is explicitly mapped to `UnitAddCircle`;
u=1 represents the zero class. The separated first summand remains
`(u: ℂ)^(-s)`, hence is exactly 1 when u=1.

This proposition asserts no information about zeros. The constant 6
follows from the cell calculation in `hurwitz_truncation`.
-/
def hurwitzTruncation : Prop :=
  ∀ u σ t : ℝ, 0 < u → u ≤ 1 → (1 / 2 : ℝ) ≤ σ → σ ≤ 2 → 3 ≤ |t| →
    ‖HurwitzZeta.hurwitzZeta (u : UnitAddCircle) (⟨σ, t⟩ : ℂ) -
      (u : ℂ) ^ (-(⟨σ, t⟩ : ℂ)) -
      ∑ n ∈ Finset.Icc 1 (Nat.ceil (|t| ^ (2 : ℕ))),
        ((n : ℂ) + (u : ℂ)) ^ (-(⟨σ, t⟩ : ℂ))‖ ≤ 6

/-! End of the route-check block. -/

/-- Classical conditioning and one recursion step; established
by `classical_moment_recursion`. An absolute threshold exponent suffices;
r is needed only up to 10k. The two alternatives are collision dominance
or a good prime. This is an actual recursion statement, not a renamed final bound. -/
def classicalMomentRecursion : Prop :=
  ∃ C : ℕ, 16 ≤ C ∧ ∀ k r N : ℕ,
    2 ≤ k → 2 ≤ r → r ≤ 10 * k → (k : ℝ) ^ (C * k) < N →
      (vinogradovCount (r * k) k N : ℝ) ≤ (4 * (k : ℝ) ^ (4 : ℕ)) ^ (r * k) ∨
        ∃ p : ℕ, p.Prime ∧ k < p ∧
          (N : ℝ) ^ (1 / (k : ℝ)) < p ∧
          (p : ℝ) ≤ 16 * (N : ℝ) ^ (1 / (k : ℝ)) ∧
          (vinogradovCount (r * k) k N : ℝ) ≤
            4 * (k : ℝ) ^ (6 : ℕ) * (k.factorial : ℝ) * (N : ℝ) ^ k *
              (p : ℝ) ^ (2 * ((r - 1) * k) + k * (k - 1) / 2) *
                (vinogradovCount ((r - 1) * k) k (N / p + 1) : ℝ)

/-- Finite polynomial double sum with normalization e(x)=exp(2πix).
This kernel contains neither logarithmic phases nor L-functions. -/
def korobovDoubleSum (k m : ℕ) (γ : Fin k → ℝ) : ℂ :=
  ∑ x : Fin m, ∑ y : Fin m,
    Complex.exp (Complex.I * ((2 * Real.pi *
      ∑ j : Fin k, γ j * ((x.val + 1 : ℕ) : ℝ) ^ (j.val + 1) *
        ((y.val + 1 : ℕ) : ℝ) ^ (j.val + 1) : ℝ) : ℂ))

/-- Elementary Diophantine factor after finite Fejér majorization.
The absolute total constant is quantified separately in the kernel contract. -/
def korobovFactor {k : ℕ} (m r s : ℕ) (γ : Fin k → ℝ) (j : Fin k) : ℝ :=
  min (2 * (s : ℝ) * (m : ℝ) ^ (j.val + 1))
    ((s : ℝ) * (m : ℝ) ^ (j.val + 1) /
        ((r : ℝ) * (m : ℝ) ^ (j.val + 1)) +
      (s : ℝ) * (m : ℝ) ^ (j.val + 1) * |γ j| +
      2 / ((r : ℝ) * (m : ℝ) ^ (j.val + 1) * |γ j|) + 2)

/-- Precise Korobov and Fourier kernel, established by
`korobov_polynomial_sums` with C₀=64. Both mean values lie under the later
root 1/(2rs); the constant C₀ is absolute and chosen before all degrees.
The exponents are nonnegative natural numbers to avoid hidden divisions
and rounding losses. Structural source: Ford (2002), Lemma;
the finite Fejér variant is a separate calculation.
-/
def korobovPolynomialSums : Prop :=
  ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ k m r s : ℕ, 1 ≤ k → 1 ≤ m → 1 ≤ r → 1 ≤ s →
    ∀ γ : Fin k → ℝ, (∀ j, γ j ≠ 0) →
      ‖korobovDoubleSum k m γ‖ ^ (2 * r * s) ≤
        (C₀ * (r : ℝ)) ^ k *
          (m : ℝ) ^ ((r - 1) * (2 * s) + r * (2 * s - 2) + k * (k + 1) / 2) *
            (vinogradovCount r k m : ℝ) * (vinogradovCount s k m : ℝ) *
              ∏ j : Fin k, korobovFactor m r s γ j

/-- Exact intermediate contract after the numerical choice of
Korobov parameters. The coefficients are explicitly divided by 2π in
radian normalization. The later Taylor and shift adapter is established separately. -/
def normalizedTaylorDoubleSums : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ t : ℝ, (N : ℝ) ≤ t →
    let Λ := Real.log t / Real.log (N : ℝ)
    let k := Nat.ceil (5 * Λ)
    let m := Nat.floor ((N : ℝ) ^ (2 / 5 : ℝ))
    ∀ v : ℝ, (N : ℝ) ≤ v → v ≤ 3 * (N : ℝ) →
      ‖korobovDoubleSum k m (fun j =>
        -t * (-1 : ℝ) ^ j.val / ((j.val + 1 : ℕ) : ℝ) /
          v ^ (j.val + 1) / (2 * Real.pi))‖ ≤
        C * (m : ℝ) ^ (2 : ℕ) *
          (N : ℝ) ^ (-1 / (3000000 * Λ ^ (2 : ℕ)))

end LambertDigits.Primes.ShortSums
