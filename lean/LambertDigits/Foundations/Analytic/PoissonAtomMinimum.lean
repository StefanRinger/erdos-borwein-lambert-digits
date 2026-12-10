import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Positivity

/-! # The finite Poisson minimum in the quantitative full-support bound -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper  lem:res-full-support (Lemma 3.7), the literal minimum of
`exp (-λ) * λ^k / k!` over all integers `0 ≤ k ≤ K`.
-/
def poissonAtomMinimum (rate : ℝ≥0) (K : ℕ) : ℝ :=
  (Finset.range (K + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩
    (fun k => Real.exp (-(rate : ℝ)) * (rate : ℝ) ^ k / (k.factorial : ℝ))

/-- Paper  lem:res-full-support (Lemma 3.7), the finite minimum is
strictly positive for every positive rate.
-/
theorem poissonAtomMinimumPositive (rate : ℝ≥0) (hrate : 0 < rate) (K : ℕ) :
    0 < poissonAtomMinimum rate K := by
  unfold poissonAtomMinimum
  rw [Finset.lt_inf'_iff]
  intro k _hk
  positivity

/-- Paper  lem:res-full-support (Lemma 3.7), every Poisson atom up to
`K` is bounded below by the same literal finite minimum.
-/
theorem poissonAtomMinimumLeAtom (rate : ℝ≥0) (K k : ℕ) (hk : k ≤ K) :
    ENNReal.ofReal (poissonAtomMinimum rate K) ≤ (poissonMeasure rate) {k} := by
  rw [poissonMeasure_singleton]
  apply ENNReal.ofReal_le_ofReal
  exact Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.poissonAtomMinimumPositive
#print axioms LambertDigits.Foundations.Analytic.poissonAtomMinimumLeAtom
