import LambertDigits.NumberFields.Binary.Law.CaseIIArcKernels
import LambertDigits.NumberFields.Binary.Law.Doubled.OriginalLowLimit

/-! # The proved unsigned low arc in binary Case II

At phase period one, the full doubled-width low theorem is literally the
unsigned term of the exact two-arc decomposition.
-/
noncomputable section
open Filter Finset LambertDigits.Collision
open scoped Classical Topology BigOperators
namespace LambertDigits.NumberFields.Binary.Law
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem caseIIUnsignedLow_eq_doubled (ht : t = 1) (R γ : ℕ) (X u : ℝ) :
    caseIIUnsignedLowContribution d R γ X u =
      Doubled.originalArcLowContribution d 1 R γ X u := by
  cases ht
  simp only [caseIIUnsignedLowContribution, Doubled.originalArcLowContribution,
    LambertDigits.Additive.arcResidueKernel, Nat.cast_one, one_dvd, ite_true, div_one,
    Doubled.doubleWidth]

/-- Case II: the unsigned original low arc has
the exact original collision constant, uniformly on the actual source interval.
-/
theorem caseIIUnsignedLowUniform (ht : t = 1) (R γ : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (Real.sqrt X) X,
      ‖caseIIUnsignedLowContribution d R γ X u -
        (d.collisionConstant 1 R γ : ℂ)‖ ≤ ε := by
  simpa only [caseIIUnsignedLow_eq_doubled d ht] using
    Doubled.originalArcLowUniform d (by decide : 0 < 1) R γ ε hε

#print axioms caseIIUnsignedLowUniform
end LambertDigits.NumberFields.Binary.Law
