import LambertDigits.Foundations.Analytic.RealGainFoundations

/-! The exact logarithmic gain at all real scales, including the actual
Euler product, cell-width power, and the original floor/ceiling parameters. -/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic.RealCoverage

/-- The actual atom factor C delta/rho from Equation on real Y.
-/
def realAtomTheta (scale mean : ℝ → ℝ) (κ C : ℝ) (Y : ℝ) : ℝ :=
  C * cellWidth κ (cellHeight mean Y) / roughness scale Y

def realGapArgument (a κ : ℝ) (mean : ℝ → ℝ) (Y : ℝ) : ℝ :=
  Real.log (1 / cellWidth κ (cellHeight mean Y)) / Real.log a

def realGapRoundingError (a κ : ℝ) (mean : ℝ → ℝ) (Y : ℝ) : ℝ :=
  (⌈realGapArgument a κ mean Y⌉₊ : ℝ) - realGapArgument a κ mean Y

/-- Paper: X:gain, the actual ceiling error stays between zero and one.
-/
theorem realGapRoundingErrorBoundsEventually (a κ : ℝ) (scale mean : ℝ → ℝ)
    (ha : 1 < a) (hκ : 0 < κ) (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    ∀ᶠ Y : ℝ in atTop,
      0 ≤ realGapRoundingError a κ mean Y ∧ realGapRoundingError a κ mean Y ≤ 1 := by
  filter_upwards [(cellHeightTendsto scale mean hscale hmean).eventually_ge_atTop 1]
    with Y hH
  have hlog := Real.log_pos ha
  have harg : 0 ≤ realGapArgument a κ mean Y := by
    rw [realGapArgument, gapArgumentEq a κ (by omega)]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hH)) (by positivity)
  have hceil := Nat.le_ceil (realGapArgument a κ mean Y)
  have hceil' := Nat.ceil_lt_add_one harg
  unfold realGapRoundingError
  constructor <;> linarith

/-- Paper: X:gain, the exact rounding error is negligible at log H.
-/
theorem realGapRoundingErrorDivLogCellHeightTendstoZero
    (a κ : ℝ) (scale mean : ℝ → ℝ) (ha : 1 < a) (hκ : 0 < κ)
    (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    Tendsto (fun Y => realGapRoundingError a κ mean Y / logCellHeight mean Y)
      atTop (𝓝 0) := by
  have hu : Tendsto (fun Y => 1 / logCellHeight mean Y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (logCellHeightTendsto scale mean hscale hmean)
  apply squeeze_zero'
  · filter_upwards [realGapRoundingErrorBoundsEventually a κ scale mean ha hκ hscale hmean,
      (logCellHeightTendsto scale mean hscale hmean).eventually_ge_atTop 0]
      with Y he hh
    exact div_nonneg he.1 hh
  · filter_upwards [realGapRoundingErrorBoundsEventually a κ scale mean ha hκ hscale hmean,
      (logCellHeightTendsto scale mean hscale hmean).eventually_ge_atTop 0]
      with Y he hh
    exact div_le_div_of_nonneg_right he.2 hh
  · exact hu

/-- Paper: X:gain, the exact rounded k+L0 has the prescribed logarithmic rate.
-/
theorem blockStepDivLogCellHeightTendsto (a κ : ℝ) (scale mean : ℝ → ℝ)
    (ha : 1 < a) (hκ : 0 < κ) (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    Tendsto (fun Y => (blockStep a κ scale mean Y : ℝ) / logCellHeight mean Y)
      atTop (𝓝 (1 / (2 * κ * Real.log a))) := by
  have hlog := Real.log_pos ha
  have hh := ((realGapRoundingErrorDivLogCellHeightTendstoZero
    a κ scale mean ha hκ hscale hmean).add
    ((toleranceDivLogCellHeightTendstoZero scale mean hscale hmean).const_mul 4)).add_const
      (1 / (2 * κ * Real.log a))
  simp only [mul_zero, zero_add] at hh
  apply hh.congr'
  filter_upwards [(cellHeightTendsto scale mean hscale hmean).eventually_gt_atTop 0,
    (logCellHeightTendsto scale mean hscale hmean).eventually_gt_atTop 0] with Y hH hh
  change realGapRoundingError a κ mean Y / logCellHeight mean Y +
      4 * ((tolerance scale Y : ℝ) / logCellHeight mean Y) + 1 / (2 * κ * Real.log a) =
    (blockStep a κ scale mean Y : ℝ) / logCellHeight mean Y
  simp only [blockStep, atomGap, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  change realGapRoundingError a κ mean Y / logCellHeight mean Y +
      4 * ((tolerance scale Y : ℝ) / logCellHeight mean Y) + 1 / (2 * κ * Real.log a) =
    ((⌈realGapArgument a κ mean Y⌉₊ : ℝ) + 3 * (tolerance scale Y : ℝ) +
      (tolerance scale Y : ℝ)) / logCellHeight mean Y
  unfold realGapRoundingError
  rw [realGapArgument, gapArgumentEq a κ hH]
  change _ = _
  change ((⌈Real.log (cellHeight mean Y : ℝ) / (2 * κ * Real.log a)⌉₊ : ℝ) -
      logCellHeight mean Y / (2 * κ * Real.log a)) / logCellHeight mean Y +
      4 * ((tolerance scale Y : ℝ) / logCellHeight mean Y) + 1 / (2 * κ * Real.log a) = _
  field_simp [hh.ne', hκ.ne', hlog.ne'] <;> ring

/-- Paper: X:gain, the actual atom factor is positive.
-/
theorem realAtomThetaPos (scale mean : ℝ → ℝ) (κ : ℝ) {C Y : ℝ}
    (hC : 0 < C) (hH : 0 < cellHeight mean Y) : 0 < realAtomTheta scale mean κ C Y :=
  div_pos (mul_pos hC (cellWidth_pos (κ := κ) hH)) (roughnessPos scale Y)

/-- Paper: X:gain, the literal logarithmic atom cost.
-/
theorem logInvRealAtomTheta (scale mean : ℝ → ℝ) (κ : ℝ) {C Y : ℝ}
    (hC : 0 < C) (hH : 0 < cellHeight mean Y) :
    Real.log (1 / realAtomTheta scale mean κ C Y) =
      (1 / (2 * κ)) * logCellHeight mean Y - Real.log C -
        Real.log (1 / roughness scale Y) := by
  have hδ : 0 < cellWidth κ (cellHeight mean Y) := cellWidth_pos (κ := κ) hH
  unfold realAtomTheta
  rw [one_div, Real.log_inv, Real.log_div (mul_pos hC hδ).ne' (roughnessPos scale Y).ne',
    Real.log_mul hC.ne' hδ.ne']
  unfold cellWidth logCellHeight
  rw [Real.log_rpow (Nat.cast_pos.mpr hH)]
  simp only [one_div, Real.log_inv]
  ring

/-- Paper: X:gain, the actual atom numerator has the same logarithmic rate.
-/
theorem logInvRealAtomThetaDivLogCellHeightTendsto (scale mean : ℝ → ℝ)
    (κ : ℝ) {C : ℝ} (hC : 0 < C) (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    Tendsto (fun Y => Real.log (1 / realAtomTheta scale mean κ C Y) / logCellHeight mean Y)
      atTop (𝓝 (1 / (2 * κ))) := by
  have hc : Tendsto (fun Y => Real.log C / logCellHeight mean Y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (logCellHeightTendsto scale mean hscale hmean)
  have hh : Tendsto (fun Y => (1 / (2 * κ)) - Real.log C / logCellHeight mean Y -
      Real.log (1 / roughness scale Y) / logCellHeight mean Y)
      atTop (𝓝 (1 / (2 * κ))) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hc).sub
      (logInvRoughnessDivLogCellHeightTendstoZero scale mean hscale hmean)
  apply hh.congr'
  filter_upwards [(cellHeightTendsto scale mean hscale hmean).eventually_gt_atTop 0,
    (logCellHeightTendsto scale mean hscale hmean).eventually_gt_atTop 0] with Y hH hh
  rw [logInvRealAtomTheta scale mean κ hC hH]
  field_simp [hh.ne'] <;> ring

/-- Paper: X:gain, the literal retained information per k+L0 tends to one,
with the original real scale, true Euler product and all original roundings.
-/
theorem realInformationGainTendstoOne (a κ : ℝ) (scale mean : ℝ → ℝ)
    {C : ℝ} (ha : 1 < a) (hκ : 0 < κ) (hC : 0 < C)
    (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    Tendsto (fun Y : ℝ => Real.log (1 / realAtomTheta scale mean κ C Y) /
      ((blockStep a κ scale mean Y : ℝ) * Real.log a)) atTop (𝓝 1) := by
  have hlog := Real.log_pos ha
  have hd : Tendsto (fun Y => ((blockStep a κ scale mean Y : ℝ) * Real.log a) /
      logCellHeight mean Y) atTop (𝓝 (1 / (2 * κ))) := by
    have hh := (blockStepDivLogCellHeightTendsto a κ scale mean ha hκ hscale hmean).mul_const
      (Real.log a)
    convert hh using 1
    · funext Y; ring
    · field_simp
  have hs : 1 / (2 * κ) ≠ 0 := by positivity
  have hh := (logInvRealAtomThetaDivLogCellHeightTendsto scale mean κ hC hscale hmean).div hd hs
  simp only [div_self hs] at hh
  apply hh.congr'
  filter_upwards [(logCellHeightTendsto scale mean hscale hmean).eventually_gt_atTop 0,
    blockStepPosEventually a κ scale mean hscale] with Y hH hstep
  have hstep' : (0 : ℝ) < blockStep a κ scale mean Y := Nat.cast_pos.mpr hstep
  change (Real.log (1 / realAtomTheta scale mean κ C Y) / logCellHeight mean Y) /
      (((blockStep a κ scale mean Y : ℝ) * Real.log a) / logCellHeight mean Y) =
    Real.log (1 / realAtomTheta scale mean κ C Y) / ((blockStep a κ scale mean Y : ℝ) * Real.log a)
  field_simp [hH.ne', hstep'.ne', hlog.ne']

end LambertDigits.Foundations.Analytic.RealCoverage
