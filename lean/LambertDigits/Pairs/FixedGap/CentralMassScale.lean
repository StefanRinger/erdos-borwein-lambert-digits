import LambertDigits.Pairs.FixedGap.MeanEstimates

/-! # The actual central mass is comparable to λ⁻¹ᐟ² -/

noncomputable section
open Filter Real
open scoped Topology

namespace LambertDigits.Pairs.FixedGap

/-- Paper: lem:sg-progressions (Lemma C.2), the actual Poisson
central mass has a positive uniform lower and upper bound at scale √λ. -/
theorem centralMassScaledBounds :
    ∀ᶠ u : ℝ in atTop,
      (1 / 4 : ℝ) ≤ sqrt (Real.pi * LambertDigits.Correlation.Interface.lam u) * centralMass u ∧
        sqrt (Real.pi * LambertDigits.Correlation.Interface.lam u) * centralMass u ≤ 2 := by
  obtain ⟨C, hC, hlocal⟩ := skellamLocalLaw
  filter_upwards [modelMeanDeviationEventually,
    lambdaTendstoAtTop.eventually_ge_atTop (max 1 (4 * C))]
      with u hmean hlam
  have hlam1 : 1 ≤ LambertDigits.Correlation.Interface.lam u := (le_max_left _ _).trans hlam
  have hlamC : 4 * C ≤ LambertDigits.Correlation.Interface.lam u := (le_max_right _ _).trans hlam
  have hmu : 0 < modelMean u := by linarith [hmean.2.2]
  have he : |2 * sqrt (Real.pi * modelMean u) * centralMass u - 1| ≤ 1 / 2 := by
    apply ((hlocal (modelMean u) hmu).1).trans
    apply (div_le_iff₀ hmu).mpr
    linarith [hmean.2.2]
  have hmass : 0 ≤ centralMass u := (centralMassPositive u).le
  have hrootLow : sqrt (Real.pi * modelMean u) ≤ sqrt (Real.pi * LambertDigits.Correlation.Interface.lam u) :=
    sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith [hmean.1]) pi_pos.le)
  have hpi : Real.pi * LambertDigits.Correlation.Interface.lam u ≤ 2 * (Real.pi * modelMean u) := by
    have hh := mul_le_mul_of_nonneg_left hmean.2.2 pi_pos.le
    linarith
  have hrootHigh : sqrt (Real.pi * LambertDigits.Correlation.Interface.lam u) ≤ 2 * sqrt (Real.pi * modelMean u) := by
    calc
      _ ≤ sqrt (4 * (Real.pi * modelMean u)) := sqrt_le_sqrt (by nlinarith [mul_pos pi_pos hmu])
      _ = _ := by
        rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        have hfour : sqrt (4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        rw [hfour]
  obtain ⟨hl, hh⟩ := abs_le.mp he
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hrootLow hmass]
  · nlinarith [mul_le_mul_of_nonneg_right hrootHigh hmass]

/-- Paper: lem:sg-progressions (Lemma C.2), an explicit reciprocal
square-root lower bound for the actual p₀. -/
theorem centralMassLowerBound :
    ∀ᶠ u : ℝ in atTop,
      1 / (4 * sqrt (Real.pi * LambertDigits.Correlation.Interface.lam u)) ≤ centralMass u := by
  filter_upwards [centralMassScaledBounds, lambdaTendstoAtTop.eventually_gt_atTop 0]
    with u h hlam
  apply (div_le_iff₀ (by positivity : 0 < 4 * sqrt (Real.pi * LambertDigits.Correlation.Interface.lam u))).mpr
  nlinarith [h.1]

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.centralMassScaledBounds
#print axioms LambertDigits.Pairs.FixedGap.centralMassLowerBound
