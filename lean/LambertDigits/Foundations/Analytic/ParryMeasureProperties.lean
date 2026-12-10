import LambertDigits.Foundations.Analytic.ParryDensity
import LambertDigits.Pisot.Parry.ParryErgodicity

/-! restricted the corresponding statement assembly. No maximal-entropy statement or named entropy assumption is introduced.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:parrymarkov (Lemma A.13, the density formula),
the actual normalized Parry formula is an invariant ergodic probability
measure with the displayed real density. This stronger existing theory
holds for every real beta greater than one.
-/
theorem parryMeasureProperties {β : ℝ} (hβ : 1 < β) :
    IsProbabilityMeasure (LambertDigits.Pisot.Geometry.parryMeasure β) ∧
      MeasurePreserving (LambertDigits.Pisot.Geometry.betaMap β) (LambertDigits.Pisot.Geometry.parryMeasure β)
        (LambertDigits.Pisot.Geometry.parryMeasure β) ∧
      Ergodic (LambertDigits.Pisot.Geometry.betaMap β) (LambertDigits.Pisot.Geometry.parryMeasure β) ∧
      LambertDigits.Pisot.Geometry.parryMeasure β = volume.withDensity
        (fun x => ENNReal.ofReal (
          (∑' n : ℕ, if x ∈ Set.Ico (0 : ℝ) ((LambertDigits.Pisot.Geometry.betaMap β)^[n] 1)
            then (β ^ n)⁻¹ else 0) /
          (∑' n : ℕ, (β ^ n)⁻¹ * (LambertDigits.Pisot.Geometry.betaMap β)^[n] 1))) := by
  exact ⟨LambertDigits.Pisot.Geometry.parryMeasure_isProbabilityMeasure hβ,
    LambertDigits.Pisot.Parry.parryMeasure_measurePreserving hβ,
    LambertDigits.Pisot.Parry.parryMeasure_ergodic hβ, parryMeasureDensityFormula hβ⟩

end LambertDigits.Foundations.Analytic
