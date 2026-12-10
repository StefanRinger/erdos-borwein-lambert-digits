import LambertDigits.PartialPureRawData
import LambertDigits.ResonanceVocabulary

/-! # Cumulative collision criteria

This module keeps all four pair criteria and the corresponding
natural laws, separately for the original marked data and both unmarked signs.
-/

noncomputable section
open Filter
open scoped Classical BigOperators Topology
namespace LambertDigits

/-- Packaged-data form of Corollary 3.10 (cor:res-natural-conditional). Vanishing original collision
excess gives the natural counting and reflected digit laws, and is equivalent
to the cumulative upper and classwise pair limits, with separate unmarked signs. -/
theorem collision_criteria_natural_frequencies_packaged :
    (∀ {c t : ℕ} (d : PartialPureData c t) (r : ℕ), 0 < r →
      (∀ R : ℕ, 0 < R → Tendsto (partialPaperExcess d r R) atTop (𝓝 0)) →
        partialNaturalConclusion d r) ∧
    (∀ {c t : ℕ} (d : PartialPureData c t) (r R : ℕ), 0 < r →
      (Tendsto (partialPaperExcess d r R) atTop (𝓝 0) ↔
        limsup (fun X : ℝ => ((partialCumulativePairs d r R X / X : ℝ) : EReal)) atTop ≤
          (partialTotalCollisionConstant d r R : EReal)) ∧
      ((limsup (fun X : ℝ => ((partialCumulativePairs d r R X / X : ℝ) : EReal)) atTop ≤
          (partialTotalCollisionConstant d r R : EReal)) ↔
        partialClassCumulativeLimits d r R) ∧
      (partialClassCumulativeLimits d r R ↔ partialClassDyadicLimits d r R)) ∧
    ((Tendsto omegaPlusExcess atTop (𝓝 0) ↔ omegaPlusUpperCriterion) ∧
      (omegaPlusUpperCriterion ↔
        Tendsto (fun X : ℝ => (omegaPlusPairs X : ℝ) / X) atTop (𝓝 (1 / 2))) ∧
      (Tendsto (fun X : ℝ => (omegaPlusPairs X : ℝ) / X) atTop (𝓝 (1 / 2)) ↔
        Tendsto omegaPlusCollision atTop (𝓝 (1 / 2)))) ∧
    ((Tendsto omegaMinusExcess atTop (𝓝 0) ↔ omegaMinusUpperCriterion) ∧
      (omegaMinusUpperCriterion ↔
        Tendsto (fun X : ℝ => (omegaMinusPairs X : ℝ) / X) atTop (𝓝 (1 / 2))) ∧
      (Tendsto (fun X : ℝ => (omegaMinusPairs X : ℝ) / X) atTop (𝓝 (1 / 2)) ↔
        Tendsto omegaMinusCollision atTop (𝓝 (1 / 2)))) ∧
    (omegaPlusUpperCriterion → countWordLaws omegaPlusCount) ∧
    (omegaMinusUpperCriterion → countWordLaws omegaMinusCount) := by
  exact ⟨@LambertDigits.Distribution.naturalCollisionFrequencies, @LambertDigits.Distribution.markedPairCriteria,
    LambertDigits.Distribution.omegaPlusPairCriteria, LambertDigits.Distribution.omegaMinusPairCriteria,
    LambertDigits.Distribution.omegaPlusNaturalWordsOfUpper, LambertDigits.Distribution.omegaMinusNaturalWordsOfUpper⟩

/-- Corollary 3.10 (cor:res-natural-conditional). Vanishing original collision
excess gives the natural counting and reflected digit laws, and is equivalent
to the cumulative upper and classwise pair limits, with separate unmarked signs.
The partial data are the raw assumptions of Definition and `eq:partial-data`; the constructor derives all exponential witnesses.
-/
theorem collision_criteria_natural_frequencies :
    (∀ {c t : ℕ} (d : PartialPureRawData c t) (r : ℕ), 0 < r →
      (∀ R : ℕ, 0 < R → Tendsto (partialPaperExcess d.toPartialPureData r R) atTop (𝓝 0)) →
        partialNaturalConclusion d.toPartialPureData r) ∧
    (∀ {c t : ℕ} (d : PartialPureRawData c t) (r R : ℕ), 0 < r →
      (Tendsto (partialPaperExcess d.toPartialPureData r R) atTop (𝓝 0) ↔
        limsup (fun X : ℝ => ((partialCumulativePairs d.toPartialPureData r R X / X : ℝ) : EReal)) atTop ≤
          (partialTotalCollisionConstant d.toPartialPureData r R : EReal)) ∧
      ((limsup (fun X : ℝ => ((partialCumulativePairs d.toPartialPureData r R X / X : ℝ) : EReal)) atTop ≤
          (partialTotalCollisionConstant d.toPartialPureData r R : EReal)) ↔
        partialClassCumulativeLimits d.toPartialPureData r R) ∧
      (partialClassCumulativeLimits d.toPartialPureData r R ↔ partialClassDyadicLimits d.toPartialPureData r R)) ∧
    ((Tendsto omegaPlusExcess atTop (𝓝 0) ↔ omegaPlusUpperCriterion) ∧
      (omegaPlusUpperCriterion ↔
        Tendsto (fun X : ℝ => (omegaPlusPairs X : ℝ) / X) atTop (𝓝 (1 / 2))) ∧
      (Tendsto (fun X : ℝ => (omegaPlusPairs X : ℝ) / X) atTop (𝓝 (1 / 2)) ↔
        Tendsto omegaPlusCollision atTop (𝓝 (1 / 2)))) ∧
    ((Tendsto omegaMinusExcess atTop (𝓝 0) ↔ omegaMinusUpperCriterion) ∧
      (omegaMinusUpperCriterion ↔
        Tendsto (fun X : ℝ => (omegaMinusPairs X : ℝ) / X) atTop (𝓝 (1 / 2))) ∧
      (Tendsto (fun X : ℝ => (omegaMinusPairs X : ℝ) / X) atTop (𝓝 (1 / 2)) ↔
        Tendsto omegaMinusCollision atTop (𝓝 (1 / 2)))) ∧
    (omegaPlusUpperCriterion → countWordLaws omegaPlusCount) ∧
    (omegaMinusUpperCriterion → countWordLaws omegaMinusCount) := by
  refine ⟨?_, ?_, collision_criteria_natural_frequencies_packaged.2.2⟩
  · intro c t d r hr hexcess
    exact collision_criteria_natural_frequencies_packaged.1
      d.toPartialPureData r hr hexcess
  · intro c t d r R hr
    exact collision_criteria_natural_frequencies_packaged.2.1
      d.toPartialPureData r R hr

end LambertDigits
