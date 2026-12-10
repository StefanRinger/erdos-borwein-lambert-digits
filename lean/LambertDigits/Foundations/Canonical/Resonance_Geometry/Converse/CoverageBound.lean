import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.CoverageRates
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.Model

/-! The final positive-part limit, applied only after the same actual
mean score has been bounded below by the literal coverage rate. -/

noncomputable section
open Filter LambertDigits.Resonance.ZeroBlocks
open scoped Topology
namespace LambertDigits.Resonance.Geometry.Converse.ExponentialData

theorem charts_coverage_of_mean_score_lower {a : ℕ} {d : MStarData a}
    (C : ExponentialData d) (B : ℕ) (f : ℕ → ℝ)
    (hf : Tendsto f atTop (𝓝 1))
    (hbound : ∀ᶠ Y in atTop, f Y ≤ C.meanScore Y / C.capacity B Y) :
    C.chartsCoverage B := by
  have hupper : Tendsto (fun Y => max (0 : ℝ) (1 - f Y)) atTop (𝓝 0) := by
    simpa only [sub_self, max_self] using
      (show Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) from tendsto_const_nhds).max
        (hf.const_sub 1)
  apply squeeze_zero' (Filter.Eventually.of_forall (fun Y => le_max_left _ _))
    (hbound.mono (fun Y hY => max_le_max_left 0 (by linarith :
      1 - C.meanScore Y / C.capacity B Y ≤ 1 - f Y))) hupper

#print axioms charts_coverage_of_mean_score_lower
end LambertDigits.Resonance.Geometry.Converse.ExponentialData
