import LambertDigits.Foundations.Analytic.RealActiveTargetAtoms
import LambertDigits.Foundations.Analytic.RealConditionalTargetAtoms
import LambertDigits.Foundations.Analytic.RealBaseConditionalTargetAtoms

namespace LambertDigits.Distribution
noncomputable section
open Filter LambertDigits.Foundations.Analytic LambertDigits.Normality.Divergence LambertDigits.Resonance.Geometry.Converse
open scoped Topology

/-- Paper: X:atom. Closed separated-target companion
to `LambertDigits.Distribution.realWordAtoms`; arbitrary original outer-count target families
are retained where stated, and the final two heads admit every real target base
B>1. The source Y is real throughout.
-/
theorem realSeparatedTargetAtoms {a B : ℕ} (data : MStarDataDiv a) (hB : 2 ≤ B)
    {κ c₀ : ℝ} (hk : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |logRatio a B - (p : ℝ) / q|)
    {Cpad : ℝ} (hCpad : 0 ≤ Cpad) :
    ∃ C : ℝ, 0 < C ∧ ∀ CT gap : ℝ, 0 ≤ CT → 0 < gap →
      ∀ᶠ Y : ℝ in atTop, RealActiveTargetAtomsAt data hB κ Cpad CT gap C Y := by
  exact LambertDigits.Foundations.Analytic.realActiveTargetAtoms data hB hk hc₀ htype hCpad

/-- Paper: X:atom. Closed separated-target companion
to `LambertDigits.Distribution.realWordAtoms`; arbitrary original outer-count target families
are retained where stated, and the final two heads admit every real target base
B>1. The source Y is real throughout.
-/
theorem realOuterTargetAtoms {a B : ℕ} (data : MStarDataDiv a) (hB : 2 ≤ B)
    {κ c₀ : ℝ} (hk : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |logRatio a B - (p : ℝ) / q|)
    {Cpad : ℝ} (hCpad : 0 ≤ Cpad) :
    ∃ C : ℝ, 0 < C ∧ ∀ CT gap : ℝ, 0 ≤ CT → 0 < gap →
      ∀ᶠ Y : ℝ in atTop, RealActiveOuterTargetAtomsAt data hB κ Cpad CT gap C Y := by
  exact LambertDigits.Foundations.Analytic.realActiveOuterTargetAtoms data hB hk hc₀ htype hCpad

/-- Paper: X:atom. Closed separated-target companion
to `LambertDigits.Distribution.realWordAtoms`; arbitrary original outer-count target families
are retained where stated, and the final two heads admit every real target base
B>1. The source Y is real throughout.
-/
theorem realConditionalTargetAtoms {a B : ℕ} (data : MStarDataDiv a) (hB : 2 ≤ B)
    {κ c₀ : ℝ} (hk : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |logRatio a B - (p : ℝ) / q|)
    {Cpad : ℝ} (hCpad : 0 ≤ Cpad) :
    ∃ C : ℝ, 0 < C ∧ ∀ CT gap : ℝ, 0 ≤ CT → 0 < gap →
      ∀ᶠ Y : ℝ in atTop, RealActiveOuterTargetConditionalAtomsAt data hB κ Cpad CT gap C Y := by
  exact LambertDigits.Foundations.Analytic.realActiveOuterTargetConditionalAtoms data hB hk hc₀ htype hCpad

/-- Paper: X:atom. Closed separated-target companion
to `LambertDigits.Distribution.realWordAtoms`; arbitrary original outer-count target families
are retained where stated, and the final two heads admit every real target base
B>1. The source Y is real throughout.
-/
theorem realBaseOuterTargetAtoms {a : ℕ} {B : ℝ} (data : MStarDataDiv a) (hB : 1 < B)
    {κ c₀ : ℝ} (hk : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |realTargetLogRatio a B - (p : ℝ) / q|)
    {Cpad : ℝ} (hCpad : 0 ≤ Cpad) :
    ∃ C : ℝ, 0 < C ∧ ∀ CT gap : ℝ, 0 ≤ CT → 0 < gap →
      ∀ᶠ Y : ℝ in atTop, RealBaseActiveOuterTargetAtomsAt data hB κ Cpad CT gap C Y := by
  exact LambertDigits.Foundations.Analytic.realBaseActiveOuterTargetAtoms data hB hk hc₀ htype hCpad

/-- Paper: X:atom. Closed separated-target companion
to `LambertDigits.Distribution.realWordAtoms`; arbitrary original outer-count target families
are retained where stated, and the final two heads admit every real target base
B>1. The source Y is real throughout.
-/
theorem realBaseConditionalTargetAtoms {a : ℕ} {B : ℝ} (data : MStarDataDiv a) (hB : 1 < B)
    {κ c₀ : ℝ} (hk : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |realTargetLogRatio a B - (p : ℝ) / q|)
    {Cpad : ℝ} (hCpad : 0 ≤ Cpad) :
    ∃ C : ℝ, 0 < C ∧ ∀ CT gap : ℝ, 0 ≤ CT → 0 < gap →
      ∀ᶠ Y : ℝ in atTop, RealBaseActiveOuterTargetConditionalAtomsAt data hB κ Cpad CT gap C Y := by
  exact LambertDigits.Foundations.Analytic.realBaseActiveOuterTargetConditionalAtoms data hB hk hc₀ htype hCpad

#print axioms realSeparatedTargetAtoms

#print axioms realOuterTargetAtoms

#print axioms realConditionalTargetAtoms

#print axioms realBaseOuterTargetAtoms

#print axioms realBaseConditionalTargetAtoms

end
end LambertDigits.Distribution
