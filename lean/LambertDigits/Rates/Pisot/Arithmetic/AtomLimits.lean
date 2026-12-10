import LambertDigits.Rates.CellParameters
import LambertDigits.Rates.Pisot.Arithmetic.ScaleBounds
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.AtomLimits

/-! Only the class-dependent final bound is adapted. All generic numeric
power-decay and normalized-majorant lemmas are reused directly. -/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
open LambertDigits.Rates.Arithmetic
namespace LambertDigits.Rates.Pisot.Arithmetic
set_option backward.isDefEq.respectTransparency false

/-- The true forward read length fits the same polynomial height reserve. -/
theorem readingLength_le_cellH_pow_four_eventually {a : ℕ}
    (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (padding : ℝ) (hpadding : 0 ≤ padding) :
    ∀ᶠ Y in atTop, (multiplicativeLPrime d padding Y : ℝ) ≤
      128 * (cellH d Y : ℝ)^4 := by
  filter_upwards [eventually_readingLength_le_two_lambda_sq d padding hpadding,
    lambda_le_cellH_sq_eventually d] with Y hJ hmass
  have hmass0 := (d.activeScale_pos (Y : ℝ)).le
  calc
    (multiplicativeLPrime d padding Y : ℝ) ≤ 2 * lambda d Y^2 := by
      unfold multiplicativeLPrime
      push_cast at hJ ⊢
      nlinarith [Nat.cast_nonneg (α := ℝ) (multiplicativeH d padding Y)]
    _ ≤ 2 * (8 * (cellH d Y : ℝ)^2)^2 := by gcongr
    _ = _ := by ring

/-- Actual normalized atom target and reserve widths at the active scales. -/
theorem signed_atomNormalizedMajorant_le_eventually {a : ℕ} (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    (padding : ℝ) (hpadding : 0 ≤ padding) {bottom : ℝ} (hbottom : 0 ≤ bottom) (κ CT : ℝ) (hCT : 0 ≤ CT) :
    ∀ᶠ Y in atTop,
      atomNormalizedMajorant (a : ℝ) κ CT (mu d Y) (cellH d Y) (L0 d bottom Y) (multiplicativeLPrime d padding Y) ≤
        4 * atomDelta d κ Y * (a : ℝ) ^ (-2 * (L0 d bottom Y : ℝ)) := by
  have ha : (2 : ℝ) ≤ a := by exact_mod_cast d.two_le_a
  have ha₁ : (1 : ℝ) < a := by linarith
  have htarget := ((polynomial_power_decay ha₁ (by norm_num : (0 : ℝ) < 1)
    (1 / (2 * κ))).comp (cellH_cast_tendsto d)).const_mul CT
  have hreserve := ((polynomial_power_decay ha₁ (by norm_num : (0 : ℝ) < 1 / 2)
    (4 + 1 / (2 * κ))).comp (cellH_cast_tendsto d)).const_mul (128 : ℝ)
  have htargetSmall : ∀ᶠ Y in atTop,
      CT * ((cellH d Y : ℝ) ^ (1 / (2 * κ)) * (a : ℝ) ^ (-(cellH d Y : ℝ))) ≤ 1 := by
    simpa only [mul_zero, Function.comp_apply, one_mul, neg_one_mul] using
      htarget.eventually_le_const (by norm_num : CT * 0 < (1 : ℝ))
  have hreserveSmall : ∀ᶠ Y in atTop,
      (128 : ℝ) * ((cellH d Y : ℝ) ^ (4 + 1 / (2 * κ)) *
        (a : ℝ) ^ (-(1 / 2 : ℝ) * cellH d Y)) ≤ 1 := by
    simpa only [mul_zero, Function.comp_apply] using
      hreserve.eventually_le_const (by norm_num : (128 : ℝ) * 0 < (1 : ℝ))
  filter_upwards [htargetSmall, hreserveSmall, (cellH_tendsto d).eventually_ge_atTop 8,
    L0_le_cellH_div_eight_eventually d hbottom, readingLength_le_cellH_pow_four_eventually d padding hpadding]
    with Y ht hr hH hL hJ
  let Δ := cellWidth κ (cellH d Y) * (a : ℝ)^(-2 * (L0 d bottom Y : ℝ))
  have hΔ : 0 ≤ Δ := mul_nonneg (cellWidth_pos (κ := κ) (by omega)).le
    (Real.rpow_nonneg (by positivity) _)
  have hit := atom_target_majorant_le (κ := κ) ha₁ hCT (by omega) hL
    (poissonCellHeight_sq_le (mu_nonneg d Y))
  have hirt : atomRhoMax (a : ℝ) (L0 d bottom Y) *
      ((multiplicativeLPrime d padding Y : ℝ) * (a : ℝ) ^ (-(cellH d Y : ℝ))) ≤ Δ := by
    apply (atom_reserve_majorant_le (κ := κ) ha₁ (by positivity) hH hL hJ).trans
    simpa only [Δ, mul_one, mul_assoc] using mul_le_mul_of_nonneg_left hr hΔ
  have hitt : CT * (a : ℝ) ^ (-2 * mu d Y) ≤ Δ := by
    apply hit.trans
    simpa only [Δ, mul_one, mul_assoc] using mul_le_mul_of_nonneg_left ht hΔ
  have hsel := literal_selected_tail_le (κ := κ) (L₀ := L0 d bottom Y) ha (by omega : 0 < cellH d Y)
  unfold atomNormalizedMajorant atomTailBracket
  rw [mul_add]
  change CT * (a : ℝ) ^ (-2 * mu d Y) +
      (atomRhoMax (a : ℝ) (L0 d bottom Y) * _ +
        atomRhoMax (a : ℝ) (L0 d bottom Y) * ((multiplicativeLPrime d padding Y : ℝ) * (a : ℝ) ^ (-(cellH d Y : ℝ)))) ≤ _
  dsimp only [Δ, atomDelta] at *
  nlinarith

end LambertDigits.Rates.Pisot.Arithmetic
