import LambertDigits.Foundations.Analytic.RealActiveReadWindow
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.AtomLimits

/-! Actual atom majorants at every real active scale. The read-length
padding constant is fixed before the real threshold. -/
noncomputable section
open Finset Filter Real LambertDigits.Resonance.Geometry.Converse LambertDigits.Normality.Divergence
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic.RealCoverage

/-- Paper: X:atom, the literal real read length is bounded by the fourth power of the actual height.
-/
theorem activeReadLengthLeCellHeightFourthEventually {a : ℕ} (d : MStarDataDiv a)
    {Cpad : ℝ} (hCpad : 0 ≤ Cpad) :
    ∀ᶠ Y : ℝ in atTop, (readLength d.activeScale Cpad Y : ℝ) ≤
      128 * (cellHeight d.activeWindowMass Y : ℝ)^4 := by
  filter_upwards [readLengthLeTwoScaleSquareEventually d.activeScale d.activeScale_tendsto hCpad,
    scaleLeEightCellHeightSquareEventually d.activeScale d.activeWindowMass
      d.activeScale_tendsto (activeMeanBounds d), d.activeScale_tendsto.eventually_ge_atTop 0]
    with Y hJ hscale hscale0
  calc
    (readLength d.activeScale Cpad Y : ℝ) ≤ 2 * d.activeScale Y^2 := by linarith
    _ ≤ 2 * (8 * (cellHeight d.activeWindowMass Y : ℝ)^2)^2 := by gcongr
    _ = _ := by ring

/-- Paper: X:atom, the original normalized atom target and reserve widths
are controlled at the actual real active scale, uniformly in the eventual atom choice.
-/
theorem activeAtomNormalizedMajorantLeEventually {a : ℕ} (d : MStarDataDiv a)
    (κ CT : ℝ) (hCT : 0 ≤ CT) {Cpad : ℝ} (hCpad : 0 ≤ Cpad) :
    ∀ᶠ Y : ℝ in atTop,
      atomNormalizedMajorant (a : ℝ) κ CT (d.activeWindowMass Y)
        (cellHeight d.activeWindowMass Y) (tolerance d.activeScale Y)
          (readLength d.activeScale Cpad Y) ≤
        4 * cellWidth κ (cellHeight d.activeWindowMass Y) *
          (a : ℝ)^(-2 * (tolerance d.activeScale Y : ℝ)) := by
  have ha : (2 : ℝ) ≤ a := by exact_mod_cast d.two_le_a
  have ha₁ : (1 : ℝ) < a := by linarith
  have hHlim := cellHeightCastTendsto d.activeScale d.activeWindowMass
    d.activeScale_tendsto (activeMeanBounds d)
  have htarget := ((polynomial_power_decay ha₁ (by norm_num : (0 : ℝ) < 1)
    (1 / (2 * κ))).comp hHlim).const_mul CT
  have hreserve := ((polynomial_power_decay ha₁ (by norm_num : (0 : ℝ) < 1 / 2)
    (4 + 1 / (2 * κ))).comp hHlim).const_mul (128 : ℝ)
  have htargetSmall : ∀ᶠ Y : ℝ in atTop,
      CT * ((cellHeight d.activeWindowMass Y : ℝ)^(1 / (2 * κ)) *
        (a : ℝ)^(-(cellHeight d.activeWindowMass Y : ℝ))) ≤ 1 := by
    simpa only [mul_zero, Function.comp_apply, one_mul, neg_one_mul] using
      htarget.eventually_le_const (by norm_num : CT * 0 < (1 : ℝ))
  have hreserveSmall : ∀ᶠ Y : ℝ in atTop,
      (128 : ℝ) * ((cellHeight d.activeWindowMass Y : ℝ)^(4 + 1 / (2 * κ)) *
        (a : ℝ)^(-(1 / 2 : ℝ) * cellHeight d.activeWindowMass Y)) ≤ 1 := by
    simpa only [mul_zero, Function.comp_apply] using
      hreserve.eventually_le_const (by norm_num : (128 : ℝ) * 0 < (1 : ℝ))
  filter_upwards [htargetSmall, hreserveSmall,
    (cellHeightTendsto d.activeScale d.activeWindowMass d.activeScale_tendsto
      (activeMeanBounds d)).eventually_ge_atTop 8,
    toleranceLeCellHeightDivEightEventually d.activeScale d.activeWindowMass
      d.activeScale_tendsto (activeMeanBounds d),
    activeReadLengthLeCellHeightFourthEventually d hCpad] with Y ht hr hH hL hJ
  let Δ := cellWidth κ (cellHeight d.activeWindowMass Y) *
    (a : ℝ)^(-2 * (tolerance d.activeScale Y : ℝ))
  have hΔ : 0 ≤ Δ := mul_nonneg (cellWidth_pos (κ := κ) (by omega)).le
    (Real.rpow_nonneg (by positivity) _)
  have hit := atom_target_majorant_le (κ := κ) ha₁ hCT (by omega) hL
    (poissonCellHeight_sq_le (d.activeWindowMass_nonneg Y))
  have hirt : atomRhoMax (a : ℝ) (tolerance d.activeScale Y) *
      ((readLength d.activeScale Cpad Y : ℝ) *
        (a : ℝ)^(-(cellHeight d.activeWindowMass Y : ℝ))) ≤ Δ := by
    apply (atom_reserve_majorant_le (κ := κ) ha₁ (by positivity) hH hL hJ).trans
    simpa only [Δ, mul_one, mul_assoc] using mul_le_mul_of_nonneg_left hr hΔ
  have hitt : CT * (a : ℝ)^(-2 * d.activeWindowMass Y) ≤ Δ := by
    apply hit.trans
    simpa only [Δ, mul_one, mul_assoc] using mul_le_mul_of_nonneg_left ht hΔ
  have hsel := literal_selected_tail_le (κ := κ) (L₀ := tolerance d.activeScale Y)
    ha (by omega : 0 < cellHeight d.activeWindowMass Y)
  unfold atomNormalizedMajorant atomTailBracket
  rw [mul_add]
  change CT * (a : ℝ)^(-2 * d.activeWindowMass Y) +
      (atomRhoMax (a : ℝ) (tolerance d.activeScale Y) * _ +
        atomRhoMax (a : ℝ) (tolerance d.activeScale Y) *
          ((readLength d.activeScale Cpad Y : ℝ) *
            (a : ℝ)^(-(cellHeight d.activeWindowMass Y : ℝ)))) ≤ _
  dsimp only [Δ] at *
  nlinarith

end LambertDigits.Foundations.Analytic.RealCoverage
