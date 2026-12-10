import LambertDigits.Rates.Pisot.Arithmetic.AtomLimits
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.AtomWidth

/-! Only the class-dependent bounds are adapted; class-free target identities
and normalized estimates are imported directly from their providers. -/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
open LambertDigits.Normality.Divergence
open LambertDigits.Rates.Arithmetic
namespace LambertDigits.Rates.Pisot.Arithmetic
set_option backward.isDefEq.respectTransparency false

/-- The true local target width and strict atom gap. -/
theorem signed_normalized_width_le_cellWidth_eventually {a : ℕ} (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    (padding : ℝ) (hpadding : 0 ≤ padding) {bottom : ℝ} (hbottom : 0 < bottom) {κ CT C : ℝ} (hκ : 0 < κ) (hCT : 0 ≤ CT) (hC : 0 < C)
    :
    ∀ᶠ Y in atTop, ∀ K : ℕ, 0 < K → (K : ℝ) ≤ C * cellH d Y →
      atomNormalizedMajorant (a : ℝ) κ CT (mu d Y) (cellH d Y) (L0 d bottom Y) (multiplicativeLPrime d padding Y) ≤
        atomRhoMin (a : ℝ) (L0 d bottom Y) * Real.log a * cellWidth κ K := by
  have ha : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  have ha₀ : (0 : ℝ) < a := by linarith
  have hconst : 0 < Real.log a * C ^ (-1 / (2 * κ)) :=
    mul_pos (Real.log_pos ha) (Real.rpow_pos_of_pos hC _)
  have hsmall : ∀ᶠ Y in atTop,
      4 * (a : ℝ) ^ (-(L0 d bottom Y : ℝ)) ≤ Real.log a * C ^ (-1 / (2 * κ)) := by
    have hh := ((polynomial_power_decay ha (by norm_num : (0 : ℝ) < 1) 0).comp
      (L0_cast_tendsto d hbottom)).const_mul 4
    simpa only [Function.comp_apply, Real.rpow_zero, one_mul, neg_one_mul, mul_zero] using
      hh.eventually_le_const (by simpa only [mul_zero] using hconst)
  filter_upwards [hsmall, signed_atomNormalizedMajorant_le_eventually d padding hpadding hbottom.le κ CT hCT,
    (cellH_tendsto d).eventually_gt_atTop 0] with Y hL hwidth hH
  intro K hK hKH
  have hKwidth := cellWidth_lower_of_cell_length_le hκ hC hH hK hKH
  have hδ : 0 ≤ cellWidth κ (cellH d Y) := (cellWidth_pos hH).le
  calc
    _ ≤ 4 * cellWidth κ (cellH d Y) * (a : ℝ)^(-2 * (L0 d bottom Y : ℝ)) := hwidth
    _ = (cellWidth κ (cellH d Y) * (a : ℝ)^(-(L0 d bottom Y : ℝ))) *
        (4 * (a : ℝ)^(-(L0 d bottom Y : ℝ))) := by
      have he : (a : ℝ)^(-2 * (L0 d bottom Y : ℝ)) =
          (a : ℝ)^(-(L0 d bottom Y : ℝ)) * (a : ℝ)^(-(L0 d bottom Y : ℝ)) := by
        rw [← Real.rpow_add ha₀]
        congr 1
        ring
      rw [he]
      ring
    _ ≤ (cellWidth κ (cellH d Y) * (a : ℝ)^(-(L0 d bottom Y : ℝ))) *
        (Real.log a * C ^ (-1 / (2 * κ))) :=
      mul_le_mul_of_nonneg_left hL (mul_nonneg hδ (Real.rpow_nonneg ha₀.le _))
    _ = atomRhoMin (a : ℝ) (L0 d bottom Y) * Real.log a *
        (C ^ (-1 / (2 * κ)) * cellWidth κ (cellH d Y)) := by unfold atomRhoMin; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hKwidth
      (mul_nonneg (Real.rpow_nonneg ha₀.le _) (Real.log_pos ha).le)

end LambertDigits.Rates.Pisot.Arithmetic
