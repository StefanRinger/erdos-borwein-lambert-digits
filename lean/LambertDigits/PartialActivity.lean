import LambertDigits.PartialPureRawData
import LambertDigits.SourcePairs
import LambertDigits.CollisionCriteria
import LambertDigits.Counting

/-! # The complete partial-activity alternatives

Part (i) is retained independently of the
half-activity distance hypothesis. Part (ii) uses one constant before all data.
-/

noncomputable section
open Filter
open scoped Classical BigOperators Topology
namespace LambertDigits

/-- Packaged-data form of Theorem 3.19 (thm:res-partial). Every positive-activity pure dataset has
the local-density and conditional counting conclusions, and either activity
alternative gives absolute source-pair limits and the full natural digit laws. -/
theorem partial_activity_digit_laws_packaged :
    (∀ {c t : ℕ} (d : PartialPureData c t) (r : ℕ),
      localDensityConclusion d r) ∧
    (∀ {c t : ℕ} (d : PartialPureData c t) (r : ℕ),
      0 < r → arithmeticCountingConclusion d r) ∧
    (∀ {c t : ℕ} (d : PartialPureData c t) (r : ℕ), 0 < r →
      (∀ R : ℕ, 0 < R → Tendsto (partialPaperExcess d r R) atTop (𝓝 0)) →
        partialNaturalConclusion d r) ∧
    (∃ C_AS : ℝ, 0 < C_AS ∧ ∀ {c t : ℕ} (d : PartialPureData c t),
      admissibleActivity C_AS d → ∀ r : ℕ, 0 < r →
        (∀ R : ℕ, 0 < R → sourcePairLimits d r R) ∧
        OriginalNaturalLaws d r) := by
  refine ⟨@LambertDigits.Distribution.partialLocalDensities,
    @LambertDigits.Distribution.partialArithmeticCountingInterface,
    @LambertDigits.Distribution.partialConditionalNaturalFrequencies, ?_⟩
  obtain ⟨C_AS, hC, hsource⟩ := source_pair_limits_packaged.1
  refine ⟨C_AS, hC, ?_⟩
  intro c t d hactivity r hr
  have hpairs := fun R hR => hsource d hactivity r R hr hR
  refine ⟨hpairs, ?_⟩
  
  exact LambertDigits.Partial.originalNaturalLawsOfExcess d r hr
    (fun R hR => (hpairs R hR).2.2)

/-- Theorem 3.19 (thm:res-partial). Every positive-activity pure dataset has
the local-density and conditional counting conclusions, and either activity
alternative gives absolute source-pair limits and the full natural digit laws.
The partial data are the raw assumptions of Definition and `eq:partial-data`; the constructor derives all exponential witnesses.
-/
theorem partial_activity_digit_laws :
    (∀ {c t : ℕ} (d : PartialPureRawData c t) (r : ℕ),
      localDensityConclusion d.toPartialPureData r) ∧
    (∀ {c t : ℕ} (d : PartialPureRawData c t) (r : ℕ),
      0 < r → arithmeticCountingConclusion d.toPartialPureData r) ∧
    (∀ {c t : ℕ} (d : PartialPureRawData c t) (r : ℕ), 0 < r →
      (∀ R : ℕ, 0 < R → Tendsto (partialPaperExcess d.toPartialPureData r R) atTop (𝓝 0)) →
        partialNaturalConclusion d.toPartialPureData r) ∧
    (∃ C_AS : ℝ, 0 < C_AS ∧ ∀ {c t : ℕ} (d : PartialPureRawData c t),
      admissibleActivity C_AS d.toPartialPureData → ∀ r : ℕ, 0 < r →
        (∀ R : ℕ, 0 < R → sourcePairLimits d.toPartialPureData r R) ∧
        OriginalNaturalLaws d.toPartialPureData r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c t d r
    exact partial_activity_digit_laws_packaged.1 d.toPartialPureData r
  · intro c t d r hr
    exact partial_activity_digit_laws_packaged.2.1 d.toPartialPureData r hr
  · intro c t d r hr hexcess
    exact partial_activity_digit_laws_packaged.2.2.1
      d.toPartialPureData r hr hexcess
  · obtain ⟨C_AS, hC, hactivity⟩ := partial_activity_digit_laws_packaged.2.2.2
    refine ⟨C_AS, hC, ?_⟩
    intro c t d hadmissible r hr
    exact hactivity d.toPartialPureData hadmissible r hr

end LambertDigits
