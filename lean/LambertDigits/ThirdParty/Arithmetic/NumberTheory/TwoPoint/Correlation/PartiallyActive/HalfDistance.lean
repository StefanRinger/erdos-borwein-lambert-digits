/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfNearDistance
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfAwayDistance
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfDensityBounds

/-! # The complete two-case half-density prime distance

The two estimates share one threshold.  The upper bound on the density is
proved from the stated Mertens hypothesis rather than assumed in the result.
All analytic prime-block inputs are provided by the existing proved blocks.
-/

noncomputable section
open Filter
open scoped Classical
namespace LambertDigits.Correlation.Construction
open LambertDigits.Correlation.Interface

/-- Paper: lem:half-distance (Lemma E.15), both displayed estimates with one threshold. -/
theorem halfPrimeDistance_of_blocks (hblocks : PrimeBlockInput)
    (κ : ℝ) (hκ : 0 < κ) : HalfPrimeDistance κ := by
  intro A hA B hB
  by_cases hκone : κ ≤ 1
  · obtain ⟨X₁, hX₁, hnear⟩ := halfNearDistance hblocks A hA
    obtain ⟨X₂, hX₂, haway⟩ := halfAwayDistance hblocks κ hκ hκone A hA B hB
    refine ⟨max X₁ X₂, hX₁.trans (le_max_left _ _), ?_⟩
    intro X hX P₀ hM g θ hg hprime
    exact ⟨hnear X ((le_max_left _ _).trans hX) P₀ g θ hg hprime,
      haway X ((le_max_right _ _).trans hX) P₀ hM g θ hg hprime⟩
  · refine ⟨Real.exp (Real.exp 1), le_rfl, ?_⟩
    intro X hX P₀ hM
    exact False.elim (hκone (mertensDensity_le_one hM))

/-- Paper: lem:half-distance (Lemma E.15), with the established prime blocks inserted. -/
theorem halfPrimeDistance (κ : ℝ) (hκ : 0 < κ) : HalfPrimeDistance κ :=
  halfPrimeDistance_of_blocks primeBlockInput κ hκ

#print axioms halfPrimeDistance_of_blocks
#print axioms halfPrimeDistance
end LambertDigits.Correlation.Construction
