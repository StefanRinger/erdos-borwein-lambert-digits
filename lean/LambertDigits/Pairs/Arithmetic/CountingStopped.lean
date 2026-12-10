import LambertDigits.Pairs.Arithmetic.CountingEntropyResponse
import LambertDigits.Probability.Subfamily
import LambertDigits.Probability.InitialSubfamily

/-! # The proved stopped-cell estimates with their unchanged constants -/
namespace LambertDigits.Pairs.Arithmetic

/-- Paper: counting:stopped-poisson, every admissible theta.
-/
alias countingStoppedEntropyTheta := LambertDigits.Probability.ReadField.thinning_theta

/-- Paper: counting:stopped-poisson, the optimized
cK+2sqrt(cAIK) cost under the original joint law.
-/
alias countingStoppedEntropy := LambertDigits.Probability.ReadField.thinning

/-- Paper: counting:stopped-poisson, the master
inequality with the random stopped set inside the expectation.
-/
alias countingStoppedMaster := LambertDigits.Probability.ReadField.stopped_cell_inequality

/-- Paper: counting:stopped-poisson, predetermined
cell subfamilies retain the original filtration and incidence bound.
-/
alias countingStoppedSubfamilyEntropy := LambertDigits.Probability.ReadField.subfamily_thinning

/-- Paper: counting:stopped-poisson, the full master
inequality on a predetermined subfamily.
-/
alias countingStoppedSubfamilyMaster := LambertDigits.Probability.ReadField.subfamily_stopped_cell_inequality

/-- Paper: counting:stopped-poisson, averaging over
an arbitrary measurable initial parameter, with one common theta.
-/
alias countingStoppedInitialEntropyTheta := LambertDigits.Probability.MeasurableReadField.thinning_mean_theta

/-- Paper: counting:stopped-poisson, the optimized
cost after initial averaging.
-/
alias countingStoppedInitialEntropy := LambertDigits.Probability.MeasurableReadField.thinning_mean

/-- Paper: counting:stopped-poisson, initial
averaging preserves the complete stopped-cell inequality.
-/
alias countingStoppedInitialMaster := LambertDigits.Probability.MeasurableReadField.proposition38_measurable

/-- Paper: counting:stopped-poisson, the measurable
initial parameter may also choose the predetermined subfamily.
-/
alias countingStoppedInitialSubfamilyMaster :=
  LambertDigits.Probability.MeasurableReadField.subfamily_stopped_cell_inequality_explicit

end LambertDigits.Pairs.Arithmetic
