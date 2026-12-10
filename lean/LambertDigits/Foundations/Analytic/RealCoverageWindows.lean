import LambertDigits.Foundations.Analytic.RealCoverageRoughness

/-! Uniform literal integer-window and reserve conditions over real scales. -/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic.RealCoverage

/-- Paper: lem:coverage (Lemma F.18), the true window length is uniformly comparable with H/angle.
-/
theorem cellWindowLengthBoundsEventually (scale mean : ℝ → ℝ) {angle : ℝ}
    (hangle : 0 < angle) (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    ∀ᶠ Y : ℝ in atTop, ∀ b c : ℤ,
      (cellHeight mean Y : ℝ) / (2 * angle) ≤
          (cellWindowLength angle (mean Y) b (cellHeight mean Y) c : ℝ) ∧
        (cellWindowLength angle (mean Y) b (cellHeight mean Y) c : ℝ) ≤
          2 * (cellHeight mean Y : ℝ) / angle := by
  filter_upwards [(cellHeightCastTendsto scale mean hscale hmean).eventually_ge_atTop (2 * angle)]
    with Y hH
  intro b c
  have h := cellWindowLength_bounds hangle (mean Y) b (cellHeight mean Y) c
  have htwo : (2 : ℝ) ≤ (cellHeight mean Y : ℝ) / angle :=
    (le_div_iff₀ hangle).mpr (by linarith)
  have he : (cellHeight mean Y : ℝ) / (2 * angle) =
      ((cellHeight mean Y : ℝ) / angle) / 2 := by ring
  constructor
  · rw [he]
    linarith [h.1]
  · have he' : 2 * (cellHeight mean Y : ℝ) / angle =
        2 * ((cellHeight mean Y : ℝ) / angle) := by ring
    rw [he']
    linarith [h.2]

/-- Paper: lem:coverage (Lemma F.18), every true window eventually exceeds a fixed size.
-/
theorem cellWindowLengthLargeEventually (scale mean : ℝ → ℝ) {angle : ℝ}
    (hangle : 0 < angle) (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y)
    (T : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ b c : ℤ,
      T ≤ cellWindowLength angle (mean Y) b (cellHeight mean Y) c := by
  filter_upwards [(cellHeightCastTendsto scale mean hscale hmean).eventually_ge_atTop
    (angle * ((T : ℝ) + 2))] with Y hY
  intro b c
  have hh := (cellWindowLength_bounds hangle (mean Y) b (cellHeight mean Y) c).1
  have hdiv : (T : ℝ) + 2 ≤ (cellHeight mean Y : ℝ) / angle :=
    (le_div_iff₀ hangle).mpr (by nlinarith)
  exact_mod_cast (show (T : ℝ) ≤ cellWindowLength angle (mean Y) b (cellHeight mean Y) c by linarith)

/-- Paper: lem:coverage (Lemma F.18), the literal reserve satisfies every actual window's mean condition.
-/
theorem cellReserveConditionsEventually (scale mean : ℝ → ℝ) {angle : ℝ}
    (hangle : 0 < angle) (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    ∀ᶠ Y : ℝ in atTop, ∀ b c : ℤ,
      0 < cellWindowLength angle (mean Y) b (cellHeight mean Y) c ∧
      0 < reserveThreshold scale mean angle Y ∧
      4 * reserveThreshold scale mean angle Y ≤
        (((cellWindowLength angle (mean Y) b (cellHeight mean Y) c : ℝ) *
          roughness scale Y) / 2) * centralPoissonConstant := by
  filter_upwards [cellWindowLengthBoundsEventually scale mean hangle hscale hmean,
    cellWindowLengthLargeEventually scale mean hangle hscale hmean 1,
    (cellHeightTendsto scale mean hscale hmean).eventually_gt_atTop 0] with Y hK hKpos hH
  intro b c
  refine ⟨by have := hKpos b c; omega, reserveThresholdPos scale mean hangle hH, ?_⟩
  apply reserveThreshold_mean_bound hangle (roughnessPos scale Y).le
    (Nat.cast_nonneg _) (hK b c).1
  exact le_of_eq (by ring)

end LambertDigits.Foundations.Analytic.RealCoverage
