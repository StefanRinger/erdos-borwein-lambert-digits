import LambertDigits.Foundations.Analytic.CircleArcCover
import LambertDigits.Foundations.Analytic.PoissonAtomMinimum
import LambertDigits.Foundations.Canonical.Binary.PoissonFullSupport

/-! # The quantitative Poisson arc bound of Lemma

`poissonCircleLaw` is the law of the actual countable independent Poisson
sum. Its existing coordinate-splitting theorem uses exactly the circle
distance moment in the paper. We retain the entire independent remainder
and integrate a uniform one-coordinate bound; no tail is discarded.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
open MeasureTheory.Measure
open scoped Topology NNReal ENNReal BigOperators

namespace LambertDigits.Foundations.Analytic
open LambertDigits.Binary
set_option backward.isDefEq.respectTransparency false

/-- Paper  lem:res-full-support (Lemma 3.7), the single-coordinate
arc bound is uniform in the value of the independent remainder.
-/
theorem poissonTranslatedArcLowerBound (rate : ℝ≥0) {v L : ℝ}
    (hv : v ≠ 0) (hvL : |v| < L) (s : ℝ) (y : UnitAddCircle) :
    ENNReal.ofReal (poissonAtomMinimum rate ⌈1 / |v|⌉₊) ≤
      (poissonMeasure rate)
        {k : ℕ | (((k : ℝ) * v : ℝ) : UnitAddCircle) + y ∈ openCircleArc s L} := by
  obtain ⟨k, hk, hmem⟩ := existsBoundedCircleStep hv hvL s y
  apply (poissonAtomMinimumLeAtom rate _ k hk).trans
  apply measure_mono
  intro n hn
  rcases Set.mem_singleton_iff.mp hn with rfl
  exact hmem

/-- Paper  lem:res-full-support (Lemma 3.7), the literal finite-minimum
lower bound for a countable independent Poisson circle sum. The moment
condition is on circle distance, as in the paper.
-/
theorem poissonCircleArcLowerBound {ι : Type*} [Countable ι]
    (rate : ι → ℝ≥0) (jump : ι → ℝ)
    (hmoment : Summable (fun i => (rate i : ℝ) * ‖(jump i : UnitAddCircle)‖))
    (i : ι) (hjump : jump i ≠ 0) {L : ℝ} (hsmall : |jump i| < L) (s : ℝ) :
    ENNReal.ofReal (poissonAtomMinimum (rate i) ⌈1 / |jump i|⌉₊) ≤
      poissonCircleLaw rate jump (openCircleArc s L) := by
  obtain ⟨ν, hν, heq⟩ := poissonCircleLaw_split_coordinate rate jump hmoment i
  letI := hν
  have hmeas : MeasurableSet (openCircleArc s L) := (openCircleArcIsOpen s L).measurableSet
  rw [heq, Measure.map_apply (by fun_prop) hmeas,
    Measure.prod_apply_symm (hmeas.preimage (by fun_prop))]
  calc
    ENNReal.ofReal (poissonAtomMinimum (rate i) ⌈1 / |jump i|⌉₊) =
        ∫⁻ _y : UnitAddCircle,
          ENNReal.ofReal (poissonAtomMinimum (rate i) ⌈1 / |jump i|⌉₊) ∂ν := by simp
    _ ≤ _ := by
      apply lintegral_mono
      intro y
      exact poissonTranslatedArcLowerBound (rate i) hjump hsmall s y

/-- Paper  lem:res-full-support (Lemma 3.7), the displayed real-valued
bound with `K = ceil (1 / |v|)`, together with strict positivity of that
minimum, for every open arc of length at most one.
-/
theorem poissonCircleArcLowerBoundPositive {ι : Type*} [Countable ι]
    (rate : ι → ℝ≥0) (jump : ι → ℝ)
    (hmoment : Summable (fun i => (rate i : ℝ) * ‖(jump i : UnitAddCircle)‖))
    (i : ι) (hrate : 0 < rate i) (hjump : 0 < |jump i|)
    {L : ℝ} (hsmall : |jump i| < L) (_hL : L ≤ 1) (s : ℝ) :
    poissonAtomMinimum (rate i) ⌈1 / |jump i|⌉₊ ≤
        (poissonCircleLaw rate jump (openCircleArc s L)).toReal ∧
      0 < poissonAtomMinimum (rate i) ⌈1 / |jump i|⌉₊ := by
  have hpos := poissonAtomMinimumPositive (rate i) hrate ⌈1 / |jump i|⌉₊
  refine ⟨?_, hpos⟩
  have h := poissonCircleArcLowerBound rate jump hmoment i (abs_pos.mp hjump) hsmall s
  have ht := ENNReal.toReal_mono (measure_ne_top _ _) h
  simpa only [ENNReal.toReal_ofReal hpos.le] using ht

/-- Paper  lem:res-full-support (Lemma 3.7), arbitrarily small nonzero
positive-rate coordinates give full support of the same countable model.
Source: LambertDigits.Binary.poissonCircleLaw_isOpenPosMeasure.
-/
theorem poissonCircleFullSupport {ι : Type*} [Countable ι]
    (rate : ι → ℝ≥0) (jump : ι → ℝ)
    (hmoment : Summable (fun i => (rate i : ℝ) * ‖(jump i : UnitAddCircle)‖))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ i,
      0 < rate i ∧ jump i ≠ 0 ∧ |jump i| < ε) :
    IsOpenPosMeasure (poissonCircleLaw rate jump) :=
  poissonCircleLaw_isOpenPosMeasure rate jump hmoment hsmall

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.poissonTranslatedArcLowerBound
#print axioms LambertDigits.Foundations.Analytic.poissonCircleArcLowerBound
#print axioms LambertDigits.Foundations.Analytic.poissonCircleArcLowerBoundPositive
#print axioms LambertDigits.Foundations.Analytic.poissonCircleFullSupport
