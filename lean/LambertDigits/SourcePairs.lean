import LambertDigits.PartialPureRawData
import LambertDigits.CountingVocabulary

/-! # Original source-pair limits

This file preserves the original marks and the
absolute full dilation error, and explicitly supplies the closed AS provider.
-/

noncomputable section
open Filter
open scoped Classical BigOperators Topology
namespace LambertDigits

/-- The full arithmetic dilation mean, averaging G(D(Y)Y/d) over
D(Y)/2<d<=D(Y) with its exact cardinality denominator.
-/
abbrev fullDilationMean := @LambertDigits.Collision.dilationMean

/-- The unmarked source-pair limit, its absolute full dilation error and its
positive-excess limit, with limiting collision constant one half.
-/
def unmarkedSourcePairLimits (C E : ℝ → ℝ) : Prop :=
  Tendsto C atTop (𝓝 (1 / 2)) ∧
  Tendsto (fullDilationMean (fun u : ℝ => |C u - 1 / 2|)) atTop (𝓝 0) ∧
  Tendsto E atTop (𝓝 0)

/-- Packaged-data form of Proposition 3.4 (prop:res-collision-upper). Original marked source-pair
errors vanish through every real scale under either activity alternative,
and both separate tame additive signs have collision limit one half. -/
theorem source_pair_limits_packaged :
    (∃ C_AS : ℝ, 0 < C_AS ∧ ∀ {c t : ℕ} (d : PartialPureData c t),
      admissibleActivity C_AS d → ∀ r R : ℕ, 0 < r → 0 < R →
        sourcePairLimits d r R) ∧
    (∀ {f : ℕ → ℕ}, PrimeUnitAdditive f → isTameAdditive f →
      unmarkedSourcePairLimits (plusCollision f) (plusCollisionExcess f) ∧
      unmarkedSourcePairLimits (minusCollision f) (minusCollisionExcess f)) := by
  constructor
  · obtain ⟨C_AS, hC, hhalf⟩ := LambertDigits.Distribution.halfOriginalPaperExcess
    refine ⟨C_AS, hC, ?_⟩
    intro c t d hactivity r R hr hR
    have hex : Tendsto (partialPaperExcess d r R) atTop (𝓝 0) := by
      rcases hactivity with hnot | ⟨heq, A, hA, hDelta⟩
      · exact LambertDigits.Distribution.partialOriginalPaperExcess d hnot r hr R hR
      · exact hhalf d heq A hA hDelta r hr R hR
    exact ⟨LambertDigits.Partial.originalAbsoluteClassErrorTendsto d r R hr hex,
      LambertDigits.Partial.originalAbsoluteDilationErrorTendsto d r R hr hex, hex⟩
  · intro f hf htame
    have hplus := LambertDigits.Additive.tameCollisionTendsto LambertDigits.Distribution.theoremAS_fullyActive hf htame
    have hplusEx := LambertDigits.Additive.tameCollisionExcessTendsto
      LambertDigits.Distribution.theoremAS_fullyActive hf htame
    obtain ⟨C, hC, hbound⟩ := htame
    let d := LambertDigits.Pairs.Arithmetic.tamePureData f hf C hC hbound
    have hnot : d.factors.κ₀ ≠ (1 / 2 : ℝ) := by
      norm_num [d, LambertDigits.Pairs.Arithmetic.tamePureData, LambertDigits.Pairs.Arithmetic.tameLocalFactors]
    have hminusEx := LambertDigits.Distribution.partialOriginalPaperExcess d hnot 1 (by decide) 1 (by decide)
    have hclasses := LambertDigits.Distribution.partialOriginalClassDyadicLimits d hnot 1 1 (by decide) (by decide)
    have hunit : 1 ∈ d.unitClasses 1 1 := by
      norm_num [LambertDigits.NumberFields.Galois.PartiallyActiveData.unitClasses]
    have hminus : Tendsto (minusCollision f) atTop (𝓝 (1 / 2)) := by
      
      have hcollision : d.collision 1 1 1 = minusCollision f := by
        funext Y
        exact LambertDigits.Pairs.Arithmetic.tamePureCollision f hf C hC hbound 1 le_rfl Y
      have h := hclasses 1 hunit
      rw [hcollision] at h
      simpa [d, LambertDigits.Pairs.Arithmetic.tamePureCollisionConstant f hf C hC hbound 1 le_rfl 1]
        using h
    have hminusEx' : Tendsto (minusCollisionExcess f) atTop (𝓝 0) := by
      simpa only [d, LambertDigits.Pairs.Arithmetic.tamePureExcess f hf C hC hbound 1 le_rfl]
        using hminusEx
    have habsPlus : Tendsto (fun u : ℝ => |plusCollision f u - 1 / 2|) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero] using (hplus.sub_const (1 / 2)).abs
    have habsMinus : Tendsto (fun u : ℝ => |minusCollision f u - 1 / 2|) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero] using (hminus.sub_const (1 / 2)).abs
    exact ⟨⟨hplus, LambertDigits.Correlation.Natural.dilation_mean_tendsto_zero habsPlus, hplusEx⟩,
      ⟨hminus, LambertDigits.Correlation.Natural.dilation_mean_tendsto_zero habsMinus, hminusEx'⟩⟩

/-- Proposition 3.4 (prop:res-collision-upper). Original marked source-pair
errors vanish through every real scale under either activity alternative,
and both separate tame additive signs have collision limit one half.
The partial data are the raw assumptions of Definition and `eq:partial-data`; the constructor derives all exponential witnesses.
-/
theorem source_pair_limits :
    (∃ C_AS : ℝ, 0 < C_AS ∧ ∀ {c t : ℕ} (d : PartialPureRawData c t),
      admissibleActivity C_AS d.toPartialPureData → ∀ r R : ℕ, 0 < r → 0 < R →
        sourcePairLimits d.toPartialPureData r R) ∧
    (∀ {f : ℕ → ℕ}, PrimeUnitAdditive f → isTameAdditive f →
      unmarkedSourcePairLimits (plusCollision f) (plusCollisionExcess f) ∧
      unmarkedSourcePairLimits (minusCollision f) (minusCollisionExcess f)) := by
  obtain ⟨C_AS, hC, hsource⟩ := source_pair_limits_packaged.1
  refine ⟨⟨C_AS, hC, ?_⟩, source_pair_limits_packaged.2⟩
  intro c t d hactivity r R hr hR
  exact hsource d.toPartialPureData hactivity r R hr hR

end LambertDigits
