import LambertDigits.Applications.Natural.BaileyNaturalLimit
import LambertDigits.Certificates.BaileyCrandallInterval

/-! # The literal ordinary-prefix interval in the Bailey--Crandall corollary -/

noncomputable section
open Finset Filter MeasureTheory
open LambertDigits.Digits.Laws LambertDigits.Certificates
open scoped Classical Topology

namespace LambertDigits.Applications.Natural

/-- Paper: cor:bailey-crandall (Corollary 3.18).
The printed half-open interval, counted with the ordinary weight 1/X.
-/
def baileyNaturalIntervalFrequency (X : ℝ) : ℝ :=
  (∑ d ∈ Finset.Icc 1 ⌊X⌋₊,
    if baileyCrandall d ∈ Set.Ico
        (2 - LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)
        (5 / 2 - LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2) then (1 : ℝ) else 0) / X

/-- Paper: cor:bailey-crandall (Corollary 3.18), exact circle interpretation of
the literal interval, with both half-open endpoints preserved.
-/
theorem baileyNaturalIntervalFrequencyEqCircle (X : ℝ) :
    baileyNaturalIntervalFrequency X =
      LambertDigits.Correlation.Natural.natFrequencyReal (fun m => (baileyCrandall m : UnitAddCircle) ∈
        circleCylinder (2 - LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)
          (5 / 2 - LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)) X := by
  unfold baileyNaturalIntervalFrequency LambertDigits.Correlation.Natural.natFrequencyReal LambertDigits.Arithmetic.Model.prefixCount
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  congr 1
  apply sum_congr rfl
  intro d _
  simp only [circleCylinder, Set.mem_preimage, circleRep_coe, baileyCrandall,
    Int.fract_fract]
  split_ifs <;> simp_all

/-- Paper: cor:bailey-crandall (Corollary 3.18), the natural interval frequency
equals the same p_0 as the actual E(2) zero-digit law.
-/
theorem baileyNaturalIntervalLimitFromHittingLaw
    (hT : ∀ R : ℕ, 1 ≤ R → ∀ θ : Fin R → OddResidue R → ℝ,
      Tendsto (scaleMean (testTau R θ)) atTop
        (𝓝 (poissonTau elementaryMarkDensity R θ))) :
    Tendsto baileyNaturalIntervalFrequency atTop (𝓝 pZeroErdosBorwein) := by
  have hcircle : Tendsto (sequenceNaturalCircleEmpiricalReal baileyCrandall)
      atTop (𝓝 baileyCrandallCircleLaw) :=
    baileyNaturalCircleLimitFromHittingLaw elementaryMarkDensity_spec hT
  have h := sequenceNaturalCircleFrequencyTendsto baileyCrandall hcircle
    (measure_frontier_circleCylinder_zero (baileyCrandallCircleLaw : Measure UnitAddCircle)
      (2 - LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)
      (5 / 2 - LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))
  rw [baileyCrandallCircleLaw_half_interval_mass] at h
  exact h.congr (fun X => (baileyNaturalIntervalFrequencyEqCircle X).symm)

/-- Paper: cor:bailey-crandall (Corollary 3.18), restriction to the exact
positive-index natural counting convention of equidistribution.
-/
theorem baileyNaturalIntervalFrequencyAtNat (N : ℕ) :
    baileyNaturalIntervalFrequency (N : ℝ) =
      (((Icc 1 N).filter (fun m => Int.fract (baileyCrandall m) ∈ Set.Ico
        (2 - LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)
        (5 / 2 - LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2))).card : ℝ) / (N : ℝ) := by
  simp only [baileyNaturalIntervalFrequency, Nat.floor_natCast, Finset.card_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    baileyCrandall, Int.fract_fract]
  congr 1

end LambertDigits.Applications.Natural

#print axioms LambertDigits.Applications.Natural.baileyNaturalIntervalFrequencyEqCircle
#print axioms LambertDigits.Applications.Natural.baileyNaturalIntervalLimitFromHittingLaw
#print axioms LambertDigits.Applications.Natural.baileyNaturalIntervalFrequencyAtNat
