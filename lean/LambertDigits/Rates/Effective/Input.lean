import LambertDigits.Resonance.Natural.BakerFiniteType
import LambertDigits.Normality.Divergence.Class

/-! # Explicit input constants for the integer rate

`thm:rate` and `X:type`. The original coefficient datum already exposes
all local growth constants. The finite-type constants are supplied as
fields, rather than selected inside any numerical definition.
-/

noncomputable section
open Real LambertDigits.Resonance.Geometry.Converse LambertDigits.Normality.Divergence

namespace LambertDigits.Rates.Effective

/-- The two displayed constants in `X:type`, for the actual
logarithmic ratio of the two integer bases.
-/
structure FiniteTypeConstants (a B : ℕ) where
  kappa : ℝ
  c0 : ℝ
  two_le_kappa : 2 ≤ kappa
  c0_pos : 0 < c0
  lower_bound : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
    c0 * (q : ℝ)^(-kappa) ≤ |logRatio a B - (p : ℝ)/q|

/-- A rate input with the original local factors and explicitly supplied
finite-type constants. No coefficient or growth field is changed. -/
structure CoefficientData (a B : ℕ) where
  coefficients : MStarDataDiv a
  finiteType : FiniteTypeConstants a B

/-- `thm:rate`: every original coefficient datum at independent bases
admits the explicit-input format with exactly the same coefficients.
This is an existence adapter; numerical definitions never select it.
-/
theorem coefficientData_exists {a B : ℕ} (d : MStarDataDiv a) (hB : 2 ≤ B)
    (hind : MultiplicativelyIndependent a B) :
    ∃ e : CoefficientData a B, e.coefficients = d := by
  obtain ⟨κ, c0, hκ, hc0, htype⟩ :=
    LambertDigits.Resonance.Natural.finiteType_of_independent d.two_le_a hB hind
  exact ⟨⟨d, ⟨κ, c0, hκ, hc0, htype⟩⟩, rfl⟩

end LambertDigits.Rates.Effective
