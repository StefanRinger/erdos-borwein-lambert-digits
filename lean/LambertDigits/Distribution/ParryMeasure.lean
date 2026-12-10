import LambertDigits.Foundations.Analytic.ParryMeasureProperties

/-! Parry-measure conclusions. No entropy conclusion is asserted here. -/

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators
namespace LambertDigits.Distribution

/-- Paper: lem:parrymarkov (Lemma A.13, the density formula). No entropy parameter is present.
-/
theorem parryMeasureProperties {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) :
    IsProbabilityMeasure (LambertDigits.Pisot.Geometry.parryMeasure β) ∧
      MeasurePreserving (LambertDigits.Pisot.Geometry.betaMap β) (LambertDigits.Pisot.Geometry.parryMeasure β)
        (LambertDigits.Pisot.Geometry.parryMeasure β) ∧
      Ergodic (LambertDigits.Pisot.Geometry.betaMap β) (LambertDigits.Pisot.Geometry.parryMeasure β) ∧
      LambertDigits.Pisot.Geometry.parryMeasure β = volume.withDensity
        (fun x => ENNReal.ofReal (
          (∑' n : ℕ, if x ∈ Set.Ico (0 : ℝ) ((LambertDigits.Pisot.Geometry.betaMap β)^[n] 1)
            then (β ^ n)⁻¹ else 0) /
          (∑' n : ℕ, (β ^ n)⁻¹ * (LambertDigits.Pisot.Geometry.betaMap β)^[n] 1))) :=
  LambertDigits.Foundations.Analytic.parryMeasureProperties hβ.1

end LambertDigits.Distribution
