import LambertDigits.Foundations.Analytic.RealCoverageRates
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RoughnessCRT

/-! Exact real active-parameter identities and the discharged the corresponding statement numerical limit.
-/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.Geometry.Converse LambertDigits.Normality.Divergence
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic.RealCoverage

/-- Paper: lem:coverage (Lemma F.18), exact logarithmic active scale on real Y.
-/
theorem activeLogScaleEq {a : ℕ} (d : MStarDataDiv a) (Y : ℝ) :
    logScale d.activeScale Y = d.activeNu Y := (d.activeNu_eq Y).symm

/-- Paper: lem:coverage (Lemma F.18), exact active dilation on real Y.
-/
theorem activeDilationEq {a : ℕ} (d : MStarDataDiv a) (Y : ℝ) :
    dilation d.activeScale Y = d.activeDilation Y := by
  rw [d.activeDilation_eq, d.activeNu_eq]
  rfl

/-- Paper: lem:coverage (Lemma F.18), exact rounded active word length on real Y.
-/
theorem activeWordLengthEq {a : ℕ} (d : MStarDataDiv a) (Y : ℝ) :
    wordLength d.activeScale Y = d.activeWordLength Y := rfl

/-- Paper: lem:coverage (Lemma F.18), the actual Euler product equals the true roughness density.
-/
theorem activeRoughnessEq {a : ℕ} (d : MStarDataDiv a) (Y : ℝ) :
    roughness d.activeScale Y = roughDensity (d.activeDilation Y) := by
  rw [roughDensity_eq, roughness, activeDilationEq]

/-- Paper: lem:coverage (Lemma F.18), actual active mean bounds discharge the real scalar input.
-/
theorem activeMeanBounds {a : ℕ} (d : MStarDataDiv a) :
    ∀ᶠ Y : ℝ in atTop,
      d.activeScale Y / 2 ≤ d.activeWindowMass Y ∧
      d.activeWindowMass Y ≤ 2 * d.activeScale Y := by
  filter_upwards [d.eventually_activeWindowMass_bounds] with Y hY
  refine ⟨hY.1, hY.2.trans ?_⟩
  have hp := (d.activeScale_pos Y).le
  linarith

/-- Paper: lem:coverage (Lemma F.18), the literal active lower factor has the real-scale angle limit.
-/
theorem activeCountLowerTendsto {a : ℕ} (d : MStarDataDiv a) {κ angle C : ℝ}
    (hκ : 0 < κ) (hangle : 0 < angle) (hC : 0 ≤ C) :
    Tendsto (countLower (a : ℝ) κ d.activeScale d.activeWindowMass angle C)
      atTop (𝓝 angle) := by
  have ha : (1 : ℝ) < a := by
    exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  exact countLowerTendsto (a : ℝ) κ d.activeScale d.activeWindowMass ha hκ hangle hC
    d.activeScale_tendsto (activeMeanBounds d)

end LambertDigits.Foundations.Analytic.RealCoverage
