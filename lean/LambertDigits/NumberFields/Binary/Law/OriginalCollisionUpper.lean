import LambertDigits.NumberFields.Binary.Law.OriginalArcPairs
import LambertDigits.NumberFields.Binary.Law.OriginalFarPairs

/-! # The original collision count as a real low-kernel upper bound

The one-sided positive-gap decomposition already suffices for the
paper's positive excess; both original heights and marks remain exact.
-/

noncomputable section
open Filter Finset LambertDigits.Collision
open scoped Classical BigOperators Topology

namespace LambertDigits.NumberFields.Binary.Law
variable {c t : ℕ} (d : LambertDigits.NumberFields.Binary.Law.PartiallyActiveData c t)

/-- the actual weighted exponent and original marks are retained.
-/
theorem originalArcFullContributionReal (r R γ : ℕ) (X u : ℝ) :
    (originalArcFullContribution d r R γ X u).re =
      (∑ b ∈ Icc 1 (H X),
        ((originalShortSources d r R γ (LambertDigits.Arithmetic.Model.sample u) b).card : ℝ)) / u := by
  rw [originalArcFullContributionEqCount]
  simp

/-- the actual weighted exponent and original marks are retained.
-/
theorem originalCollisionLeLowHighFar (r R γ : ℕ)
    {X u : ℝ} (hL : 4 ≤ L₀ X) (hu : 0 ≤ u) :
    d.collision r R γ u ≤ (originalArcLowContribution d r R γ X u).re +
      ‖originalArcHighContribution d r R γ X u‖ + originalFarMean d r X u := by
  calc
    d.collision r R γ u ≤
        (∑ b ∈ Icc 1 (H X),
          ((originalShortSources d r R γ (LambertDigits.Arithmetic.Model.sample u) b).card : ℝ)) / u +
            originalFarMean d r X u := originalCollisionShortFar d r R γ (H X) hu
    _ = (originalArcFullContribution d r R γ X u).re + originalFarMean d r X u := by
      rw [originalArcFullContributionReal]
    _ = (originalArcLowContribution d r R γ X u).re +
        (originalArcHighContribution d r R γ X u).re + originalFarMean d r X u := by
      rw [originalArcFullContributionEqLowAddHigh d r R γ hL, Complex.add_re]
    _ ≤ _ := by
      linarith [Complex.re_le_norm (originalArcHighContribution d r R γ X u)]

/-- a uniform upper bound for
literal collisions from independently controlled original low, high and far terms.
-/
theorem originalCollisionLeModelAndErrors (r R γ : ℕ)
    {X u model lowError highError farError : ℝ} (hL : 4 ≤ L₀ X) (hu : 0 ≤ u)
    (hlow : (originalArcLowContribution d r R γ X u).re ≤ model + lowError)
    (hhigh : ‖originalArcHighContribution d r R γ X u‖ ≤ highError)
    (hfar : originalFarMean d r X u ≤ farError) :
    d.collision r R γ u ≤ model + lowError + highError + farError :=
  (originalCollisionLeLowHighFar d r R γ hL hu).trans
    (add_le_add (add_le_add hlow hhigh) hfar)

end LambertDigits.NumberFields.Binary.Law
