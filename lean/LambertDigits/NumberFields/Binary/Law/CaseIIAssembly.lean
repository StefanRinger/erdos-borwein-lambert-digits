import LambertDigits.NumberFields.Binary.Law.CaseIIUnsignedLow
import LambertDigits.NumberFields.Binary.Law.CaseIICollision
import LambertDigits.NumberFields.Binary.Law.CaseIIFieldHigh

/-! # Binary Case II after the actual signed low estimate

The unsigned low, high, and far contributions are proved here. The
remaining signed-low input is the literal original finite marked sum.
-/
noncomputable section
open Filter Finset LambertDigits.Collision
open scoped Classical Topology BigOperators NumberField
namespace LambertDigits.NumberFields.Binary.Law
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- The proved unsigned low term and the exact two-arc identity reduce
the original pair excess to the signed low and high bounds. -/
theorem caseIIPaperExcessTendstoOfSignedHigh (ht : t = 1) (R : ℕ)
    (hsigned : ∀ γ ∈ d.unitClasses 1 R, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (Real.sqrt X) X,
        ‖caseIISignedLowContribution d R γ X u‖ ≤ ε)
    (hhigh : ∀ γ ∈ d.unitClasses 1 R, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (Real.sqrt X) X,
        ‖caseIIArcHighContribution d R γ X u‖ ≤ ε) :
    Tendsto (d.paperExcess 1 R) atTop (𝓝 0) := by
  apply caseIIPaperExcessTendstoOfLowHigh d R
  · intro γ hγ ε hε
    filter_upwards [caseIIUnsignedLowUniform d ht R γ (ε / 2) (by linarith),
      hsigned γ hγ (ε / 2) (by linarith), L₀_tendsto.eventually_gt_atTop 0]
      with X hu hs hL
    intro u hsource
    have hre := Complex.re_le_norm
      (caseIIUnsignedLowContribution d R γ X u - (d.collisionConstant 1 R γ : ℂ))
    have hsign := Complex.re_le_norm (caseIISignedLowContribution d R γ X u)
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    rw [caseIIArcLowContribution_eq_unsigned_add_signed d R γ hL, Complex.add_re]
    linarith [hu u hsource, hs u hsource]
  · exact hhigh

end LambertDigits.NumberFields.Binary.Law
namespace LambertDigits.NumberFields.Binary
variable (K : Type*) [Field K] [NumberField K]

/-- The complete actual field pair-excess conclusion in Case II,
with only its literal signed low estimate exposed as an input. -/
theorem field_caseII_paperExcess_of_signed (h : HasBinaryValues K)
    (hdegree : 2 ≤ Module.finrank ℚ K) (hcase : (fieldBinaryAction K h).CaseII)
    (R : ℕ)
    (hsigned : ∀ γ ∈ (fieldData K h).unitClasses 1 R, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (Real.sqrt X) X,
        ‖Law.caseIISignedLowContribution (fieldData K h) R γ X u‖ ≤ ε) :
    Tendsto ((fieldData K h).paperExcess 1 R) atTop (𝓝 0) := by
  apply Law.caseIIPaperExcessTendstoOfSignedHigh (fieldData K h)
    ((fieldBinaryAction K h).caseII_gcd_one hcase) R hsigned
  intro γ hγ ε hε
  have hclass := mem_filter.mp hγ
  filter_upwards [field_caseII_high K h hdegree hcase ε hε] with X hX
  intro u hu
  exact hX R γ (mem_range.mp hclass.1) hclass.2 u hu.1 hu.2

#print axioms Law.caseIIPaperExcessTendstoOfSignedHigh
#print axioms field_caseII_paperExcess_of_signed
end LambertDigits.NumberFields.Binary
