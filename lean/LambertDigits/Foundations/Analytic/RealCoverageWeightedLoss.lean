import LambertDigits.Foundations.Analytic.RealCoverageMembershipScale
import LambertDigits.Foundations.Analytic.RealCoverageStep

/-! Weighted membership error at the literal real scale. The proof uses
only the true Euler product and the proven logarithmic bound for k+L0. -/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic.RealCoverage
set_option backward.isDefEq.respectTransparency false

/-- Paper: lem:coverage (Lemma F.18), a literal membership-loss asymptotic.
-/
theorem memberOutBoundRoughnessStepTendstoZero (a κ : ℝ) (scale mean : ℝ → ℝ)
    (ha : 1 < a) (hκ : 0 < κ) (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y)
    {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun Y => memberOutBound scale C Y * roughness scale Y * (blockStep a κ scale mean Y : ℝ))
      atTop (𝓝 0) := by
  let A := 1 / (2 * κ * Real.log a) + 2
  have hloga := Real.log_pos ha
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hfirst : Tendsto (fun Y => (2 * A) * (logScale scale Y / dilation scale Y)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one, mul_zero] using (logScaleRpowDivDilationTendstoZero scale hscale 1).const_mul (2 * A)
  have hsecond : Tendsto (fun Y => (22 * A) * logScale scale Y ^ (-3 / 10 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def, neg_div] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 10)).comp (logScaleTendsto scale hscale)).const_mul (22 * A)
  have hu : Tendsto (fun Y => (2 * A) * (logScale scale Y / dilation scale Y) + (22 * A) * logScale scale Y ^ (-3 / 10 : ℝ))
      atTop (𝓝 0) := by simpa only [add_zero] using hfirst.add hsecond
  apply squeeze_zero' (g := fun Y => (2 * A) * (logScale scale Y / dilation scale Y) + (22 * A) * logScale scale Y ^ (-3 / 10 : ℝ))
  · filter_upwards [memberOutBoundNonnegEventually scale hscale hC] with Y hY
    exact mul_nonneg (mul_nonneg hY (roughnessPos scale Y).le) (Nat.cast_nonneg _)
  · filter_upwards [variancePartLeEventually scale hscale C, roughnessBoundsEventually scale hscale,
      blockStepLeConstLogScaleEventually a κ scale mean ha hκ hscale hmean, (logScaleTendsto scale hscale).eventually_gt_atTop 0]
      with Y hv hr hs hnu
    have hfst := mul_le_mul
      (mul_le_mul_of_nonneg_left (roughnessLeOne scale Y) (by positivity : 0 ≤ 2 / (dilation scale Y : ℝ)))
      hs (Nat.cast_nonneg _) (by positivity : 0 ≤ (2 / (dilation scale Y : ℝ)) * 1)
    have hsnd := mul_le_mul (mul_le_mul hv hr.2 (roughnessPos scale Y).le
      (by positivity : 0 ≤ 11 * logScale scale Y ^ (-4 / 5 : ℝ))) hs (Nat.cast_nonneg _)
      (by positivity : 0 ≤ (11 * logScale scale Y ^ (-4 / 5 : ℝ)) * (2 / Real.sqrt (logScale scale Y)))
    have he : logScale scale Y ^ (-4 / 5 : ℝ) / Real.sqrt (logScale scale Y) * logScale scale Y = logScale scale Y ^ (-3 / 10 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc
        _ = logScale scale Y ^ ((-4 / 5 : ℝ) - 1 / 2) * logScale scale Y ^ (1 : ℝ) := by
          rw [Real.rpow_sub hnu, Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hnu]; norm_num
    have hfst' : (2 / (dilation scale Y : ℝ)) * roughness scale Y * (blockStep a κ scale mean Y : ℝ) ≤
        (2 * A) * (logScale scale Y / dilation scale Y) := by
      calc
        _ ≤ ((2 / (dilation scale Y : ℝ)) * 1) * (A * logScale scale Y) := hfst
        _ = _ := by ring
    have hsnd' : ((10 * logScale scale Y + C) / (tolerance scale Y : ℝ)^2) * roughness scale Y * (blockStep a κ scale mean Y : ℝ) ≤
        (22 * A) * logScale scale Y ^ (-3 / 10 : ℝ) := by
      apply hsnd.trans_eq
      change (11 * logScale scale Y ^ (-4 / 5 : ℝ)) * (2 / Real.sqrt (logScale scale Y)) * (A * logScale scale Y) = _
      calc
        _ = (22 * A) * (logScale scale Y ^ (-4 / 5 : ℝ) / Real.sqrt (logScale scale Y) * logScale scale Y) := by ring
        _ = _ := by rw [he]
    unfold memberOutBound
    nlinarith [hfst', hsnd']
  · exact hu

end LambertDigits.Foundations.Analytic.RealCoverage
