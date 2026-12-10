import LambertDigits.Digits.Laws.CompoundPoisson
import LambertDigits.Digits.Laws.MarksDensitiesExistence
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.IndependentSymmetric
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The finite periodic mark law

The period is the one already established in the elementary density
construction. Mass is not renormalized after truncation.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology
open LambertDigits.Digits.Laws LambertDigits.Averages

namespace LambertDigits.Certificates

noncomputable section

instance markPeriod_neZero (K : ℕ) : NeZero (markPeriod K) :=
  ⟨(markPeriod_pos K).ne'⟩

def periodicMarkLaw (K : ℕ) : Measure ℕ :=
  Measure.sum (fun a : ZMod (markPeriod K) =>
    ENNReal.ofReal (1 / (markPeriod K : ℝ)) • Measure.dirac (periodicMark K a.val))

instance periodicMarkLaw_probability (K : ℕ) : IsProbabilityMeasure (periodicMarkLaw K) := by
  classical
  constructor
  rw [periodicMarkLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [tsum_fintype]
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have hpos : (0 : ℝ) < markPeriod K := by exact_mod_cast markPeriod_pos K
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (le_of_lt hpos)]
  simp [hpos.ne']

theorem integral_periodicMarkLaw (K : ℕ) (f : ℕ → ℝ) :
    (∫ u, f u ∂periodicMarkLaw K) =
      uniformMean (fun a : ZMod (markPeriod K) => f (periodicMark K a.val)) := by
  classical
  rw [periodicMarkLaw, integral_sum_dirac (by simp),
    tsum_fintype]
  have hnonneg : (0 : ℝ) ≤ 1 / (markPeriod K : ℝ) := by positivity
  simp only [ENNReal.toReal_ofReal hnonneg, smul_eq_mul, ← mul_sum,
    uniformMean, ZMod.card]
  ring

#print axioms periodicMarkLaw_probability
#print axioms integral_periodicMarkLaw

end
end LambertDigits.Certificates
