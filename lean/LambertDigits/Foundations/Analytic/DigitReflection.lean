import LambertDigits.Digits.Laws.NormalReflection
import LambertDigits.Foundations.Canonical.Binary.NaturalWordSequences

/-! literal signs and word cylinders. All word counts are the original
wordAt counts. Positions and nonnegative empirical weights are unchanged.
-/
noncomputable section
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal Classical
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Digits.Laws

/-- Paper: lem:res-digit-reflection (Lemma 3.5), exact finite
reflection with the same positions and the same original weights. -/
alias absoluteWeightedEmpirical := LambertDigits.Digits.Laws.weightedCircleEmpirical_abs

/-- Paper: lem:res-digit-reflection (Lemma 3.5), arbitrary scale
filters and fixed phases retain their original normalizations. -/
alias absoluteWeightedEmpiricalTendsto := LambertDigits.Digits.Laws.weightedCircleEmpirical_abs_tendsto

/-- Paper: lem:res-digit-reflection (Lemma 3.5), the weak limit
gives actual absolute-value word counts with the unchanged weights. -/
alias absoluteWeightedWordFrequency := LambertDigits.Digits.Laws.absolute_word_frequency_of_circle_limit

/-- Paper: lem:res-digit-reflection (Lemma 3.5), for a negative
number the actual limiting word is the digitwise complemented word. -/
alias negativeWeightedWordFrequency :=
  LambertDigits.Digits.Laws.negative_absolute_word_frequency_of_circle_limit

/-- Paper: lem:res-digit-reflection (Lemma 3.5), natural empirical
circle convergence also reflects without changing its 1/N weights. -/
theorem absoluteNaturalEmpiricalTendsto (B : ℕ) (α : ℝ)
    {ν : FiniteMeasure UnitAddCircle}
    (h : Tendsto (naturalCircleEmpirical B α) atTop (𝓝 ν)) :
    Tendsto (naturalCircleEmpirical B |α|) atTop (𝓝 (signedCircleLaw α ν)) :=
  weightedCircleEmpirical_abs_tendsto B α range (fun N _ => (N : ℝ≥0)⁻¹) h

/-- Paper: lem:res-digit-reflection (Lemma 3.5), the usual actual
prefix word count follows from the original natural weak limit. -/
theorem absoluteNaturalWordFrequency {B : ℕ} (hB : 0 < B) (α : ℝ)
    {ν : FiniteMeasure UnitAddCircle} [NullSingletonClass (ν : Measure UnitAddCircle)]
    (h : Tendsto (naturalCircleEmpirical B α) atTop (𝓝 ν)) (L v : ℕ) :
    Tendsto (fun N : ℕ =>
      (((range N).filter (fun m => LambertDigits.Digits.Foundation.BinaryObstruction.wordAt B L |α| m = v)).card : ℝ) / N)
      atTop (𝓝 (signedCircleLaw α ν
        (circleCylinder ((v : ℝ) / (B : ℝ) ^ L)
          (((v : ℝ) + 1) / (B : ℝ) ^ L)) : ℝ)) := by
  letI := nullSingletonClass_signedCircleLaw α ν
  exact naturalWordFrequency_tendsto_of_circle_limit hB |α|
    (absoluteNaturalEmpiricalTendsto B α h) L v

/-- Paper: lem:res-digit-reflection (Lemma 3.5), conditional
natural frequencies on every real X retain the actual q/X normalization. -/
alias absolutePhaseNaturalWordFrequency := LambertDigits.Binary.phase_word_natural_limit_of_weak

/-- Paper: lem:res-digit-reflection (Lemma 3.5), reflected cylinders
are the actual complementary base-B word cylinders. -/
alias reflectedWordCylinder := LambertDigits.Digits.Laws.reflectedCircleLaw_word

/-- Paper: lem:res-digit-reflection (Lemma 3.5), reflection
preserves atomlessness. -/
alias reflectedLawAtomless := LambertDigits.Digits.Laws.nullSingletonClass_reflected

/-- Paper: lem:res-digit-reflection (Lemma 3.5), the signed law
remains atomless for either sign of the series. -/
alias signedLawAtomless := LambertDigits.Digits.Laws.nullSingletonClass_signedCircleLaw

/-- Paper: lem:res-digit-reflection (Lemma 3.5), circle Lebesgue
measure is fixed by the actual reflection pushforward. -/
alias reflectedLebesgue := LambertDigits.Digits.Laws.reflected_circle_volume

/-- Paper: lem:res-digit-reflection (Lemma 3.5), the Fourier
coefficient of the reflected law is the coefficient at the negative index. -/
alias reflectedFourier := LambertDigits.Digits.Laws.circleFourier_reflected

/-- Paper: lem:res-digit-reflection (Lemma 3.5), the negative
Fourier index equals complex conjugation of the original coefficient. -/
alias conjugateFourier := LambertDigits.Digits.Laws.circleFourier_neg_eq_conj

/-- Paper: lem:res-digit-reflection (Lemma 3.5), both Fourier
identities in one statement for the actual reflected measure. -/
theorem reflectedFourierConjugate (ν : Measure UnitAddCircle) (h : ℤ) :
    circleFourier (ν.map Neg.neg) h = circleFourier ν (-h) ∧
    circleFourier ν (-h) = star (circleFourier ν h) :=
  ⟨circleFourier_reflected ν h, circleFourier_neg_eq_conj ν h⟩

end LambertDigits.Foundations.Analytic
