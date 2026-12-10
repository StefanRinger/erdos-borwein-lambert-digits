import LambertDigits.NumberFields.Binary.Law.OriginalLowLimit
import LambertDigits.NumberFields.Binary.Law.OriginalExcessUpper

/-! # The proved original low contribution in the pair upper condition -/

noncomputable section
open Filter Finset LambertDigits.Collision
open scoped Classical Topology BigOperators

namespace LambertDigits.NumberFields.Binary.Law
variable {c t : ℕ} (d : LambertDigits.NumberFields.Binary.Law.PartiallyActiveData c t)

/-- the actual weighted exponent and original marks are retained.
-/
theorem originalArcLowRealUniform {r : ℕ} (hr : 0 < r) (R γ : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (Real.sqrt X) X,
      (originalArcLowContribution d r R γ X u).re ≤ d.collisionConstant r R γ + ε := by
  filter_upwards [originalArcLowUniform d hr R γ ε hε] with X hX
  intro u hu
  have hre := Complex.re_le_norm
    (originalArcLowContribution d r R γ X u - (d.collisionConstant r R γ : ℂ))
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  linarith [hX u hu]

/-- with the original low
and far terms proved, the actual high-arc vanishing closes the precise
paper excess. The high-arc input is explicit in this helper.
-/
theorem originalPaperExcessTendstoOfHigh {r : ℕ} (hr : 0 < r) (R : ℕ)
    (hhigh : ∀ γ ∈ d.unitClasses r R, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (Real.sqrt X) X,
        ‖originalArcHighContribution d r R γ X u‖ ≤ ε) :
    Tendsto (d.paperExcess r R) atTop (𝓝 0) := by
  apply originalPaperExcessTendstoOfLowHigh d hr R
  · intro γ _hγ ε hε
    exact originalArcLowRealUniform d hr R γ ε hε
  · exact hhigh

end LambertDigits.NumberFields.Binary.Law
