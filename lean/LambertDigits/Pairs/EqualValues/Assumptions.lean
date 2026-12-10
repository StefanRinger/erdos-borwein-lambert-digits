import LambertDigits.Pairs.EqualValues.Foundations
import LambertDigits.Arithmetic.Model.Assumptions

/-! # Explicit intermediate contracts in the EPS proof

These are definitions of propositions, not axioms. A parameter of such
a type is not established by this declaration until an actually built theorem supplies it.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues

def distanceDecomposition (F : ℝ → ℕ) (A : ℝ → ℕ → ℕ) : Prop :=
  ∀ x : ℝ, F x = ∑ k ∈ Icc 1 (Nat.log 2 ⌊x⌋₊), A x k

def distanceDecompositionPlus : Prop := distanceDecomposition LambertDigits.Arithmetic.Model.F gapPlus

def distanceDecompositionMinus : Prop := distanceDecomposition LambertDigits.Arithmetic.Model.Fminus gapMinus

def eulerWeightMean : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∀ K : ℕ,
    (∑ k ∈ Icc 1 K, primeWeight B k) ≤ Real.exp B * (K : ℝ)

def weightedKernelSum : Prop :=
  ∀ w : ℕ → ℝ, (∀ k : ℕ, 0 ≤ w k) →
    ∀ L : ℝ, 0 ≤ L →
      (∀ K : ℕ, (∑ k ∈ Icc 1 K, w k) ≤ L * (K : ℝ)) →
        ∀ R : ℝ, 0 < R → ∀ K : ℕ,
          (∑ k ∈ Icc 1 K, w k * collisionKernel R k) ≤ L

/-- An actual local arithmetic bound for every gap, with an explicitly
fixed width. A conditional conclusion alone does not establish
the arithmetic bound used as its hypothesis.
-/
def localBound (A : ℝ → ℕ → ℕ) : Prop :=
  ∃ B C : ℝ, 0 ≤ B ∧ 0 < C ∧ ∃ x₀ : ℝ, 1 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ k : ℕ,
      1 ≤ k → k ≤ Nat.log 2 ⌊x⌋₊ →
        (A x k : ℝ) ≤ C * x * primeWeight B k * collisionKernel (epsScale x) k

def localPlusBound : Prop := localBound gapPlus

def localMinusBound : Prop := localBound gapMinus

/-- The narrower arithmetic input from (7.6) still to be formalized:
only large sources and gaps up to `100 log log x`. Small sources,
larger gaps, the kernel majorization, and the endpoint summation are
separate elementary tasks. Both preimages are still counted up to
the original bound. -/
def largeSourcesGaussBound (h : ℕ → ℕ) : Prop :=
  ∃ B C : ℝ, 0 ≤ B ∧ 0 < C ∧ ∃ x₀ : ℝ, 1 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ k : ℕ,
      1 ≤ k → k ≤ Nat.log 2 ⌊x⌋₊ →
      (k : ℝ) ≤ 100 * Real.log (Real.log x) →
        (((gapSet h x k).filter
          (fun n => 2 * Real.sqrt x < ((n + k : ℕ) : ℝ))).card : ℝ) ≤
          C * x * primeWeight B k *
            (Real.exp (-((1 / 40000 : ℝ) * (k : ℝ) ^ 2 /
                Real.log (Real.log x))) / Real.sqrt (Real.log (Real.log x)))

def largeSourcesPlusBound : Prop := largeSourcesGaussBound LambertDigits.Arithmetic.Model.hPlus

def largeSourcesMinusBound : Prop := largeSourcesGaussBound LambertDigits.Arithmetic.Model.hMinus

end LambertDigits.Pairs.EqualValues
