import LambertDigits.Foundations.Analytic.PoissonArcLowerBound

/-! # The literal quantitative full-support lemma from
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal

namespace LambertDigits.Distribution

/-- Paper  lem:res-full-support (Lemma 3.7), the exact displayed
finite Poisson-minimum lower bound for an open arc and its strict positivity.
-/
theorem poissonArcLowerBound {ι : Type*} [Countable ι]
    (rate : ι → ℝ≥0) (jump : ι → ℝ)
    (hmoment : Summable (fun i => (rate i : ℝ) * ‖(jump i : UnitAddCircle)‖))
    (i : ι) (hrate : 0 < rate i) (hjump : 0 < |jump i|)
    {L : ℝ} (hsmall : |jump i| < L) (hL : L ≤ 1) (s : ℝ) :
    LambertDigits.Foundations.Analytic.poissonAtomMinimum (rate i) ⌈1 / |jump i|⌉₊ ≤
        (LambertDigits.Binary.poissonCircleLaw rate jump (LambertDigits.Foundations.Analytic.openCircleArc s L)).toReal ∧
      0 < LambertDigits.Foundations.Analytic.poissonAtomMinimum (rate i) ⌈1 / |jump i|⌉₊ :=
  LambertDigits.Foundations.Analytic.poissonCircleArcLowerBoundPositive rate jump hmoment i hrate hjump hsmall hL s

/-- Paper  lem:res-full-support (Lemma 3.7), full support of the same
countable Poisson circle sum when positive-rate jumps approach zero.
-/
theorem poissonModelFullSupport {ι : Type*} [Countable ι]
    (rate : ι → ℝ≥0) (jump : ι → ℝ)
    (hmoment : Summable (fun i => (rate i : ℝ) * ‖(jump i : UnitAddCircle)‖))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ i,
      0 < rate i ∧ jump i ≠ 0 ∧ |jump i| < ε) :
    IsOpenPosMeasure (LambertDigits.Binary.poissonCircleLaw rate jump) :=
  LambertDigits.Foundations.Analytic.poissonCircleFullSupport rate jump hmoment hsmall

end LambertDigits.Distribution

#print axioms LambertDigits.Distribution.poissonArcLowerBound
#print axioms LambertDigits.Distribution.poissonModelFullSupport
