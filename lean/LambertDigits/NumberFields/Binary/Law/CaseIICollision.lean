import LambertDigits.NumberFields.Binary.Law.CaseIIArcKernels
import LambertDigits.NumberFields.Binary.Law.OriginalExcessUpper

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
theorem caseIIArcFullContributionReal (R γ : ℕ) (X u : ℝ) :
    (caseIIArcFullContribution d R γ X u).re =
      (∑ b ∈ Icc 1 (H X),
        ((originalShortSources d 1 R γ (LambertDigits.Arithmetic.Model.sample u) b).card : ℝ)) / u := by
  rw [caseIIArcFullContributionEqCount]
  simp

/-- the actual weighted exponent and original marks are retained.
-/
theorem caseIICollisionLeLowHighFar (R γ : ℕ)
    {X u : ℝ} (hL : 4 ≤ L₀ X) (hu : 0 ≤ u) :
    d.collision 1 R γ u ≤ (caseIIArcLowContribution d R γ X u).re +
      ‖caseIIArcHighContribution d R γ X u‖ + originalFarMean d 1 X u := by
  calc
    d.collision 1 R γ u ≤
        (∑ b ∈ Icc 1 (H X),
          ((originalShortSources d 1 R γ (LambertDigits.Arithmetic.Model.sample u) b).card : ℝ)) / u +
            originalFarMean d 1 X u := originalCollisionShortFar d 1 R γ (H X) hu
    _ = (caseIIArcFullContribution d R γ X u).re + originalFarMean d 1 X u := by
      rw [caseIIArcFullContributionReal]
    _ = (caseIIArcLowContribution d R γ X u).re +
        (caseIIArcHighContribution d R γ X u).re + originalFarMean d 1 X u := by
      rw [caseIIArcFullContributionEqLowAddHigh d R γ hL, Complex.add_re]
    _ ≤ _ := by
      linarith [Complex.re_le_norm (caseIIArcHighContribution d R γ X u)]

/-- a uniform upper bound for
literal collisions from independently controlled original low, high and far terms.
-/
theorem caseIICollisionLeModelAndErrors (R γ : ℕ)
    {X u model lowError highError farError : ℝ} (hL : 4 ≤ L₀ X) (hu : 0 ≤ u)
    (hlow : (caseIIArcLowContribution d R γ X u).re ≤ model + lowError)
    (hhigh : ‖caseIIArcHighContribution d R γ X u‖ ≤ highError)
    (hfar : originalFarMean d 1 X u ≤ farError) :
    d.collision 1 R γ u ≤ model + lowError + highError + farError :=
  (caseIICollisionLeLowHighFar d R γ hL hu).trans
    (add_le_add (add_le_add hlow hhigh) hfar)

/-- the actual weighted exponent and original marks are retained.
-/
theorem caseIICollisionUpperOfLowHigh (R γ : ℕ)
    (hlow : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      ∀ u ∈ Set.Icc (Real.sqrt X) X,
        (caseIIArcLowContribution d R γ X u).re ≤ d.collisionConstant 1 R γ + ε)
    (hhigh : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      ∀ u ∈ Set.Icc (Real.sqrt X) X,
        ‖caseIIArcHighContribution d R γ X u‖ ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ u : ℝ in atTop,
      d.collision 1 R γ u ≤ d.collisionConstant 1 R γ + ε := by
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  filter_upwards [hlow (ε / 3) hε3, hhigh (ε / 3) hε3,
    originalFarMeanUniform d (by decide : 0 < 1) (ε / 3) hε3, eventually_ge_atTop (1 : ℝ),
    L₀_tendsto.eventually_ge_atTop 4] with u hlo hhi hfar hu hL
  have hu0 : 0 ≤ u := by linarith
  have huinner : u ∈ Set.Icc (Real.sqrt u) u :=
    ⟨(Real.sqrt_le_iff).mpr ⟨hu0, by nlinarith⟩, le_rfl⟩
  have hbound := caseIICollisionLeModelAndErrors d R γ hL hu0
    (hlo u huinner) (hhi u huinner) (hfar u huinner)
  linarith

/-- separate genuine
original low and high estimates imply the exact original paper excess.
No proxy class, rounded scale or assumed collision bound enters.
-/
theorem caseIIPaperExcessTendstoOfLowHigh (R : ℕ)
    (hlow : ∀ γ ∈ d.unitClasses 1 R, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (Real.sqrt X) X,
        (caseIIArcLowContribution d R γ X u).re ≤ d.collisionConstant 1 R γ + ε)
    (hhigh : ∀ γ ∈ d.unitClasses 1 R, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (Real.sqrt X) X,
        ‖caseIIArcHighContribution d R γ X u‖ ≤ ε) :
    Tendsto (d.paperExcess 1 R) atTop (𝓝 0) := by
  apply originalPaperExcessTendstoOfClassUpper d 1 R
  intro γ hγ
  exact caseIICollisionUpperOfLowHigh d R γ (hlow γ hγ) (hhigh γ hγ)

#print axioms caseIIPaperExcessTendstoOfLowHigh
end LambertDigits.NumberFields.Binary.Law
