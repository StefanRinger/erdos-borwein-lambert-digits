import LambertDigits.Foundations.Analytic.RealActiveWordAtoms

/-! Real-Y conditional word atoms on the exact shared height protocol.
The arbitrary separated-target extension of the corresponding statement is explicitly not claimed.
-/
namespace LambertDigits.Distribution
noncomputable section
open Filter Real LambertDigits.Normality.Divergence LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology

/-- Paper: X:atom, the complete real WORD-fiber scope,
with the same actual Ecap records and P_d as the real coverage argument.
Source declaration: LambertDigits.Foundations.Analytic.realActiveWordAtoms.
-/
theorem realWordAtoms {a B : ℕ} (data : MStarDataDiv a) (hB : 2 ≤ B)
    {κ c₀ : ℝ} (hk : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |logRatio a B - (p : ℝ) / q|)
    {Cpad : ℝ} (hCpad : 0 ≤ Cpad) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      LambertDigits.Foundations.Analytic.RealActiveWordAtomsAt data hB κ Cpad C Y :=
  LambertDigits.Foundations.Analytic.realActiveWordAtoms data hB hk hc₀ htype hCpad

end
end LambertDigits.Distribution
