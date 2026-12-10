import LambertDigits.Partial.OriginalArcPairs
import LambertDigits.Partial.OriginalFarPairs

/-! # The original collision count as a real low-kernel upper bound

The one-sided positive-gap decomposition already suffices for the
paper's positive excess; both original heights and marks remain exact.
-/

noncomputable section
open Filter Finset LambertDigits.Collision
open scoped Classical BigOperators Topology

namespace LambertDigits.Partial
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: eq:res-pair-fourier and eq:res-kernel (Equations;
Theorem), the real part of the full original arc integral is the
actual normalized short-source count.
-/
theorem originalArcFullContributionReal (r R γ : ℕ) (X u : ℝ) :
    (originalArcFullContribution d r R γ X u).re =
      (∑ b ∈ Icc 1 (H X),
        ((originalShortSources d r R γ (LambertDigits.Arithmetic.Model.sample u) b).card : ℝ)) / u := by
  rw [originalArcFullContributionEqCount]
  simp

/-- Paper: eq:res-pair-fourier, eq:res-high-bound and eq:res-kernel
(Equations C.7--the corresponding statement; Theorem), a pointwise upper bound for the
literal original collision, with all errors at the same real scale.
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

/-- Paper: thm:res-partial (Theorem 3.19(ii)), a uniform upper bound for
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

end LambertDigits.Partial
