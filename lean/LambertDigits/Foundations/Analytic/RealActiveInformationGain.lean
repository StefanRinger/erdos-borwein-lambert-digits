import LambertDigits.Foundations.Analytic.RealInformationGain
import LambertDigits.Foundations.Analytic.RealActiveCoverageParameters

/-! The real the corresponding statement information rate with every scalar input discharged
by the actual active data. No natural replacement of Y or of the source.
-/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.Geometry.Converse LambertDigits.Normality.Divergence
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic.RealCoverage

/-- Paper: X:gain, the actual logarithmic atom cost diverges.
-/
theorem logInvRealAtomThetaTendsto (scale mean : ℝ → ℝ)
    {κ C : ℝ} (hκ : 0 < κ) (hC : 0 < C) (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    Tendsto (fun Y => Real.log (1 / realAtomTheta scale mean κ C Y)) atTop atTop := by
  have hs : 0 < 1 / (2 * κ) := by positivity
  have hratio := (logInvRealAtomThetaDivLogCellHeightTendsto scale mean κ hC hscale hmean).eventually
    (le_mem_nhds (show (1 / (2 * κ)) / 2 < 1 / (2 * κ) by linarith))
  have hlow : ∀ᶠ Y : ℝ in atTop,
      ((1 / (2 * κ)) / 2) * logCellHeight mean Y ≤
        Real.log (1 / realAtomTheta scale mean κ C Y) := by
    filter_upwards [hratio, (logCellHeightTendsto scale mean hscale hmean).eventually_gt_atTop 0]
      with Y hr hh
    exact (le_div_iff₀ hh).mp hr
  exact tendsto_atTop_mono' atTop hlow
    ((logCellHeightTendsto scale mean hscale hmean).const_mul_atTop (half_pos hs))

/-- Paper: X:gain, the literal atom factor tends to zero on all real scales.
-/
theorem realAtomThetaTendstoZero (scale mean : ℝ → ℝ)
    {κ C : ℝ} (hκ : 0 < κ) (hC : 0 < C) (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    Tendsto (realAtomTheta scale mean κ C) atTop (𝓝 0) := by
  apply (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (logInvRealAtomThetaTendsto scale mean hκ hC hscale hmean)).congr'
  filter_upwards [(cellHeightTendsto scale mean hscale hmean).eventually_gt_atTop 0]
    with Y hH
  simp only [Function.comp_apply, one_div, Real.log_inv, neg_neg,
    Real.exp_log (realAtomThetaPos scale mean κ hC hH)]

/-- Paper: X:gain, the actual atom factor is eventually between zero and one.
-/
theorem realAtomThetaBetweenZeroOneEventually (scale mean : ℝ → ℝ)
    {κ C : ℝ} (hκ : 0 < κ) (hC : 0 < C) (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    ∀ᶠ Y : ℝ in atTop, 0 < realAtomTheta scale mean κ C Y ∧
      realAtomTheta scale mean κ C Y < 1 := by
  filter_upwards [(realAtomThetaTendstoZero scale mean hκ hC hscale hmean).eventually_lt_const
      (by norm_num : (0 : ℝ) < 1),
    (cellHeightTendsto scale mean hscale hmean).eventually_gt_atTop 0] with Y ht hH
  exact ⟨realAtomThetaPos scale mean κ hC hH, ht⟩

/-- Paper: X:gain, the generic real factor is exactly the active density factor.
-/
theorem realActiveAtomThetaEq {a : ℕ} (d : MStarDataDiv a) (κ C Y : ℝ) :
    realAtomTheta d.activeScale d.activeWindowMass κ C Y =
      C * cellWidth κ (poissonCellHeight (d.activeWindowMass Y)) /
        roughDensity (d.activeDilation Y) := by
  rw [realAtomTheta, activeRoughnessEq]
  rfl

/-- Paper: X:gain, the true active block step has the original ceiling formula.
-/
theorem realActiveBlockStepEq {a : ℕ} (d : MStarDataDiv a) (κ Y : ℝ) :
    blockStep (a : ℝ) κ d.activeScale d.activeWindowMass Y =
      atomGap (a : ℝ) κ (poissonCellHeight (d.activeWindowMass Y))
        ⌈d.activeNu Y ^ (9 / 10 : ℝ)⌉₊ + ⌈d.activeNu Y ^ (9 / 10 : ℝ)⌉₊ := by
  simp only [blockStep, tolerance, activeLogScaleEq, cellHeight]

/-- Paper: X:gain, the actual active logarithmic gain at every real scale.
-/
theorem realActiveInformationGain {a : ℕ} (d : MStarDataDiv a)
    {κ C : ℝ} (hκ : 0 < κ) (hC : 0 < C) :
    Tendsto (fun Y : ℝ =>
      Real.log (1 / realAtomTheta d.activeScale d.activeWindowMass κ C Y) /
      ((blockStep (a : ℝ) κ d.activeScale d.activeWindowMass Y : ℝ) * Real.log a))
      atTop (𝓝 1) := by
  have ha : (1 : ℝ) < a := by
    exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  exact realInformationGainTendstoOne (a : ℝ) κ d.activeScale d.activeWindowMass
    ha hκ hC d.activeScale_tendsto (activeMeanBounds d)

/-- Paper: X:gain, the actual factor C delta/rho is eventually strictly between zero and one.
-/
theorem realActiveAtomThetaBetweenZeroOne {a : ℕ} (d : MStarDataDiv a)
    {κ C : ℝ} (hκ : 0 < κ) (hC : 0 < C) :
    ∀ᶠ Y : ℝ in atTop,
      0 < C * cellWidth κ (poissonCellHeight (d.activeWindowMass Y)) /
        roughDensity (d.activeDilation Y) ∧
      C * cellWidth κ (poissonCellHeight (d.activeWindowMass Y)) /
        roughDensity (d.activeDilation Y) < 1 := by
  simpa only [realActiveAtomThetaEq] using
    realAtomThetaBetweenZeroOneEventually d.activeScale d.activeWindowMass hκ hC
      d.activeScale_tendsto (activeMeanBounds d)

/-- Paper: X:gain, fully expanded real active statement:
the true Poisson height, true Euler density and both literal ceiling terms.
-/
theorem realActiveInformationGainLiteral {a : ℕ} (d : MStarDataDiv a)
    {κ C : ℝ} (hκ : 0 < κ) (hC : 0 < C) :
    Tendsto (fun Y : ℝ =>
      Real.log (1 / (C * cellWidth κ (poissonCellHeight (d.activeWindowMass Y)) /
        roughDensity (d.activeDilation Y))) /
      (((atomGap (a : ℝ) κ (poissonCellHeight (d.activeWindowMass Y))
        ⌈d.activeNu Y ^ (9 / 10 : ℝ)⌉₊ + ⌈d.activeNu Y ^ (9 / 10 : ℝ)⌉₊ : ℕ) : ℝ) *
          Real.log a)) atTop (𝓝 1) := by
  simpa only [realActiveAtomThetaEq, realActiveBlockStepEq] using
    realActiveInformationGain d hκ hC

end LambertDigits.Foundations.Analytic.RealCoverage
