import LambertDigits.Foundations.Analytic.RealCoverageRoughness
import LambertDigits.Foundations.Analytic.RealCoverageStep

/-! Logarithmic information scales on the literal real parameter.
The only free data are the real scale and the actual comparable mean. -/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic.RealCoverage

/-- The logarithm of the actual rounded Poisson cell height. -/
def logCellHeight (mean : ℝ → ℝ) (Y : ℝ) : ℝ := Real.log (cellHeight mean Y : ℝ)

/-- Paper: X:gain, the common logarithmic cell scale diverges on real Y.
-/
theorem logCellHeightTendsto (scale mean : ℝ → ℝ) (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    Tendsto (logCellHeight mean) atTop atTop :=
  Real.tendsto_log_atTop.comp (cellHeightCastTendsto scale mean hscale hmean)

/-- Paper: X:gain, the exact floor preserves a fixed fraction of nu.
-/
theorem logCellHeightLowerEventually (scale mean : ℝ → ℝ)
    (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    ∀ᶠ Y : ℝ in atTop, logScale scale Y / 4 ≤ logCellHeight mean Y := by
  filter_upwards [scaleLeEightCellHeightSquareEventually scale mean hscale hmean,
    hscale.eventually_gt_atTop 0,
    (cellHeightTendsto scale mean hscale hmean).eventually_gt_atTop 0,
    (logScaleTendsto scale hscale).eventually_ge_atTop (2 * Real.log (8 : ℝ))]
    with Y hs hs0 hH hnu
  have hH0 : (0 : ℝ) < cellHeight mean Y := Nat.cast_pos.mpr hH
  have hlog := Real.log_le_log hs0 hs
  rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) (pow_pos hH0 2).ne',
    Real.log_pow] at hlog
  change logScale scale Y ≤ Real.log (8 : ℝ) + 2 * logCellHeight mean Y at hlog
  linarith

/-- Paper: X:gain, a nonnegative negligible logarithmic cost stays negligible at log H.
-/
theorem quotientLogCellHeightTendstoZero (scale mean f : ℝ → ℝ)
    (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y)
    (hf : ∀ᶠ Y : ℝ in atTop, 0 ≤ f Y)
    (hlim : Tendsto (fun Y => f Y / logScale scale Y) atTop (𝓝 0)) :
    Tendsto (fun Y => f Y / logCellHeight mean Y) atTop (𝓝 0) := by
  have hu : Tendsto (fun Y => 4 * (f Y / logScale scale Y)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul 4
  apply squeeze_zero' (g := fun Y => 4 * (f Y / logScale scale Y))
  · filter_upwards [hf, (logCellHeightTendsto scale mean hscale hmean).eventually_ge_atTop 0]
      with Y hfy hh
    exact div_nonneg hfy hh
  · filter_upwards [hf, logCellHeightLowerEventually scale mean hscale hmean,
      (logScaleTendsto scale hscale).eventually_gt_atTop 0] with Y hfy hh hnu
    calc
      f Y / logCellHeight mean Y ≤ f Y / (logScale scale Y / 4) :=
        div_le_div_of_nonneg_left hfy (by positivity) hh
      _ = 4 * (f Y / logScale scale Y) := by ring
  · exact hu

/-- Paper: X:gain, the literal tolerance is negligible relative to log H.
-/
theorem toleranceDivLogCellHeightTendstoZero (scale mean : ℝ → ℝ)
    (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    Tendsto (fun Y => (tolerance scale Y : ℝ) / logCellHeight mean Y) atTop (𝓝 0) :=
  quotientLogCellHeightTendstoZero scale mean _ hscale hmean
    (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    (toleranceDivLogScaleTendstoZero scale hscale)

/-- Paper: X:gain, the logarithmic Euler-product cost is nonnegative.
-/
theorem logInvRoughnessNonneg (scale : ℝ → ℝ) (Y : ℝ) :
    0 ≤ Real.log (1 / roughness scale Y) := by
  apply Real.log_nonneg
  exact (le_div_iff₀ (roughnessPos scale Y)).mpr (by simpa using roughnessLeOne scale Y)

/-- Paper: X:gain, the actual Euler product costs at most O(log nu).
-/
theorem logInvRoughnessUpperEventually (scale : ℝ → ℝ)
    (hscale : Tendsto scale atTop atTop) :
    ∀ᶠ Y : ℝ in atTop, Real.log (1 / roughness scale Y) ≤ 30 + Real.log (logScale scale Y) := by
  filter_upwards [roughnessBoundsEventually scale hscale,
    (logScaleTendsto scale hscale).eventually_ge_atTop 1] with Y hr hnu
  have hnu0 : 0 < logScale scale Y := by linarith
  have hsqrt := Real.sqrt_pos.mpr hnu0
  have hinv : 1 / roughness scale Y ≤ Real.exp 30 * Real.sqrt (logScale scale Y) := by
    have hh := one_div_le_one_div_of_le (div_pos (Real.exp_pos _) hsqrt) hr.1
    calc
      _ ≤ 1 / (Real.exp (-30) / Real.sqrt (logScale scale Y)) := hh
      _ = _ := by rw [Real.exp_neg]; field_simp
  have hlog := Real.log_le_log (one_div_pos.mpr (roughnessPos scale Y)) hinv
  rw [Real.log_mul (Real.exp_pos _).ne' hsqrt.ne', Real.log_exp] at hlog
  exact hlog.trans (by
    have hs := Real.sqrt_le_self_iff.mpr (Or.inr hnu)
    linarith [Real.log_le_log hsqrt hs])

/-- Paper: X:gain, actual Euler-product cost divided by nu vanishes.
-/
theorem logInvRoughnessDivLogScaleTendstoZero (scale : ℝ → ℝ)
    (hscale : Tendsto scale atTop atTop) :
    Tendsto (fun Y => Real.log (1 / roughness scale Y) / logScale scale Y) atTop (𝓝 0) := by
  have hc : Tendsto (fun Y => 30 / logScale scale Y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (logScaleTendsto scale hscale)
  have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (logScaleTendsto scale hscale)
  have hu : Tendsto (fun Y => (30 + Real.log (logScale scale Y)) / logScale scale Y)
      atTop (𝓝 0) := by
    simpa only [add_div, Function.comp_apply, id_eq, zero_add] using hc.add hl
  apply squeeze_zero'
  · filter_upwards [(logScaleTendsto scale hscale).eventually_ge_atTop 0] with Y hnu
    exact div_nonneg (logInvRoughnessNonneg scale Y) hnu
  · filter_upwards [logInvRoughnessUpperEventually scale hscale,
      (logScaleTendsto scale hscale).eventually_ge_atTop 0] with Y hlog hnu
    exact div_le_div_of_nonneg_right hlog hnu
  · exact hu

/-- Paper: X:gain, actual Euler-product cost divided by log H vanishes.
-/
theorem logInvRoughnessDivLogCellHeightTendstoZero (scale mean : ℝ → ℝ)
    (hscale : Tendsto scale atTop atTop)
    (hmean : ∀ᶠ Y : ℝ in atTop, scale Y / 2 ≤ mean Y ∧ mean Y ≤ 2 * scale Y) :
    Tendsto (fun Y => Real.log (1 / roughness scale Y) / logCellHeight mean Y)
      atTop (𝓝 0) :=
  quotientLogCellHeightTendstoZero scale mean _ hscale hmean
    (Eventually.of_forall (logInvRoughnessNonneg scale))
    (logInvRoughnessDivLogScaleTendstoZero scale hscale)

end LambertDigits.Foundations.Analytic.RealCoverage
