import LambertDigits.Applications.Natural.BaileyNaturalMeasure
import LambertDigits.Applications.Natural.BaileyFourierError

/-!
# The ordinary Bailey--Crandall limit from all-scale hitting laws

The provider is the already available marked hitting law at every real
scale. The finite-prefix Fourier error is summable before normalization.
No logarithmic averaging occurs in this module.
-/

noncomputable section
open Filter MeasureTheory
open LambertDigits.Digits.Laws LambertDigits.Certificates
open scoped Topology

namespace LambertDigits.Applications.Natural

/-- Paper: cor:bailey-crandall (Corollary 3.18).
Every integral Fourier frequency has its ordinary real-prefix limit.
-/
theorem baileyNaturalFourierLimitFromHittingLaw {π : MarkDensity}
    (hπ : marksDensities π)
    (hT : ∀ R : ℕ, 1 ≤ R → ∀ θ : Fin R → OddResidue R → ℝ,
      Tendsto (scaleMean (testTau R θ)) atTop (𝓝 (poissonTau π R θ))) (k : ℤ) :
    Tendsto (cesaroMeanReal (bcFourierPhase k)) atTop
      (𝓝 (phaseChar ((k : ℝ) * (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)) *
        fourierLimitTau π k)) := by
  have hT' : ∀ R : ℕ, 1 ≤ R → ∀ θ : Fin R → OddResidue R → ℝ,
      Tendsto (scaleMean (testTau R θ)) (atTop ⊓ 𝓟 (Set.univ : Set ℝ))
        (𝓝 (poissonTau π R θ)) := by simpa using hT
  have hscale : Tendsto (scaleMean (ebFourierPhase k)) atTop
      (𝓝 (fourierLimitTau π k)) := by
    change Tendsto (scaleMean (fun m => phaseChar
      ((k : ℝ) * ((2 : ℝ) ^ m * LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)))) atTop
        (𝓝 (fourierLimitTau π k))
    simpa only [Filter.principal_univ, inf_top_eq] using
      erdosBorwein_two_fourier_scale_limit_on hπ Set.univ hT' k
  have hprefix := LambertDigits.Resonance.Natural.cesaroMeanReal_tendsto_of_scaleMean
    (ebFourierPhase k) (fun n => by simp only [ebFourierPhase, norm_phaseChar, le_refl]) hscale
  have hbase := hprefix.const_mul
    (phaseChar ((k : ℝ) * (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)))
  have h := (baileyFourierMeanErrorTendsto k).add hbase
  simpa only [zero_add, sub_add_cancel] using h

/-- Paper: cor:bailey-crandall (Corollary 3.18).
The ordinary empirical measures converge to the full law rotated by minus E(2).
-/
theorem baileyNaturalCircleLimitFromHittingLaw {π : MarkDensity}
    (hπ : marksDensities π)
    (hT : ∀ R : ℕ, 1 ≤ R → ∀ θ : Fin R → OddResidue R → ℝ,
      Tendsto (scaleMean (testTau R θ)) atTop (𝓝 (poissonTau π R θ))) :
    Tendsto (sequenceNaturalCircleEmpiricalReal baileyCrandall) atTop
      (𝓝 (rotatedCircleLaw (-LambertDigits.Digits.Foundation.BinaryObstruction.erdosBorwein 2)
        (finiteCirclePush (tauCircleLaw π hπ)))) := by
  apply sequenceNaturalCircleEmpiricalRealTendsto
  intro k
  rw [circleFourier_rotatedCircleLaw, circleFourier_finiteCirclePush, tauCircleLaw_fourier]
  exact baileyNaturalFourierLimitFromHittingLaw hπ hT k

end LambertDigits.Applications.Natural

#print axioms LambertDigits.Applications.Natural.baileyNaturalFourierLimitFromHittingLaw
#print axioms LambertDigits.Applications.Natural.baileyNaturalCircleLimitFromHittingLaw
