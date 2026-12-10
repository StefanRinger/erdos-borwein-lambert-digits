import LambertDigits.Applications.Natural.BaileyInterval
import LambertDigits.Correlation.Natural.Laws
import LambertDigits.Certificates.E2Closure
import LambertDigits.Digits.Laws.UniformDistribution

/-! # The final ordinary Bailey--Crandall limits from the closed AS interface

The two limits are independent of numerical certificates. Failure of
ordinary equidistribution uses only the already proved coarse p₀ > 1/2;
the separate sharp enclosure is added in BaileyEndpoints.
-/

noncomputable section
open Finset Filter MeasureTheory
open LambertDigits.Digits.Laws LambertDigits.Certificates
open scoped Classical Topology

namespace LambertDigits.Applications.Natural

/-- Paper: cor:bailey-crandall (Corollary 3.18), ordinary empirical measures.
-/
theorem baileyNaturalCircleLimit (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    Tendsto (sequenceNaturalCircleEmpiricalReal baileyCrandall) atTop
      (𝓝 baileyCrandallCircleLaw) :=
  baileyNaturalCircleLimitFromHittingLaw elementaryMarkDensity_spec
    (LambertDigits.Correlation.Natural.hitting_laws_nat_from_theorem_as hAS).1

/-- Paper: cor:bailey-crandall (Corollary 3.18), ordinary interval frequency.
-/
theorem baileyNaturalIntervalLimit (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    Tendsto baileyNaturalIntervalFrequency atTop (𝓝 pZeroErdosBorwein) :=
  baileyNaturalIntervalLimitFromHittingLaw
    (LambertDigits.Correlation.Natural.hitting_laws_nat_from_theorem_as hAS).1

/-- Paper: cor:bailey-crandall (Corollary 3.18), failure of the usual ordinary
equidistribution definition on the printed half-open interval.
-/
theorem baileyNotEquidistributed (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    ¬ IsEquidistributedModOne baileyCrandall := by
  intro heq
  have hb := erdosBorwein_two_bounds
  have he := heq (2 - LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)
    (5 / 2 - LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)
    (by linarith [hb.2]) (by linarith) (by linarith [hb.1])
  have hnat := (baileyNaturalIntervalLimit hAS).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hfreq := hnat.congr (fun N => baileyNaturalIntervalFrequencyAtNat N)
  have hvalues := tendsto_nhds_unique hfreq he
  have hp := LambertDigits.Certificates.erdosBorwein_zero_probability_gt_half
  linarith

end LambertDigits.Applications.Natural

#print axioms LambertDigits.Applications.Natural.baileyNaturalCircleLimit
#print axioms LambertDigits.Applications.Natural.baileyNaturalIntervalLimit

#print axioms LambertDigits.Applications.Natural.baileyNotEquidistributed
