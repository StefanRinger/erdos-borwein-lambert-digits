import LambertDigits.Foundations.Analytic.RealActiveAtomLimits
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.AtomWidth

/-! Literal real active atom widths and gaps, uniformly over actual integer pivots.
The fixed padding coefficient is free; all parameters are the the corresponding statement parameters.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse LambertDigits.Normality.Divergence
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic
open RealCoverage
set_option backward.isDefEq.respectTransparency false

/-- Paper: X:atom, the true local target width and strict atom gap.
-/
theorem realActiveNormalizedWidthLeEventually {a : ℕ} (d : MStarDataDiv a)
    {κ CT C : ℝ} (hκ : 0 < κ) (hCT : 0 ≤ CT) (hC : 0 < C)
    {B : ℕ} (hB : 2 ≤ B) {Cpad : ℝ} (hCpad : 0 ≤ Cpad) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ℕ, 0 < K → (K : ℝ) ≤ C * cellHeight d.activeWindowMass Y →
      atomNormalizedMajorant (a : ℝ) κ CT (d.activeWindowMass Y) (cellHeight d.activeWindowMass Y) (tolerance d.activeScale Y) (readLength d.activeScale Cpad Y) ≤
        atomRhoMin (a : ℝ) (tolerance d.activeScale Y) * Real.log a * cellWidth κ K := by
  have ha : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  have ha₀ : (0 : ℝ) < a := by linarith
  have hconst : 0 < Real.log a * C ^ (-1 / (2 * κ)) :=
    mul_pos (Real.log_pos ha) (Real.rpow_pos_of_pos hC _)
  have hsmall : ∀ᶠ Y : ℝ in atTop,
      4 * (a : ℝ) ^ (-(tolerance d.activeScale Y : ℝ)) ≤ Real.log a * C ^ (-1 / (2 * κ)) := by
    have hh := ((polynomial_power_decay ha (by norm_num : (0 : ℝ) < 1) 0).comp
      (tendsto_natCast_atTop_atTop.comp (toleranceTendsto d.activeScale d.activeScale_tendsto))).const_mul 4
    simpa only [Function.comp_apply, Real.rpow_zero, one_mul, neg_one_mul, mul_zero] using
      hh.eventually_le_const (by simpa only [mul_zero] using hconst)
  filter_upwards [hsmall, activeAtomNormalizedMajorantLeEventually d κ CT hCT hCpad,
    (cellHeightTendsto d.activeScale d.activeWindowMass d.activeScale_tendsto (activeMeanBounds d)).eventually_gt_atTop 0] with Y hL hwidth hH
  intro K hK hKH
  have hKwidth := cellWidth_lower_of_cell_length_le hκ hC hH hK hKH
  have hδ : 0 ≤ cellWidth κ (cellHeight d.activeWindowMass Y) := (cellWidth_pos hH).le
  calc
    _ ≤ 4 * cellWidth κ (cellHeight d.activeWindowMass Y) * (a : ℝ)^(-2 * (tolerance d.activeScale Y : ℝ)) := hwidth
    _ = (cellWidth κ (cellHeight d.activeWindowMass Y) * (a : ℝ)^(-(tolerance d.activeScale Y : ℝ))) *
        (4 * (a : ℝ)^(-(tolerance d.activeScale Y : ℝ))) := by
      have he : (a : ℝ)^(-2 * (tolerance d.activeScale Y : ℝ)) =
          (a : ℝ)^(-(tolerance d.activeScale Y : ℝ)) * (a : ℝ)^(-(tolerance d.activeScale Y : ℝ)) := by
        rw [← Real.rpow_add ha₀]
        congr 1
        ring
      rw [he]
      ring
    _ ≤ (cellWidth κ (cellHeight d.activeWindowMass Y) * (a : ℝ)^(-(tolerance d.activeScale Y : ℝ))) *
        (Real.log a * C ^ (-1 / (2 * κ))) :=
      mul_le_mul_of_nonneg_left hL (mul_nonneg hδ (Real.rpow_nonneg ha₀.le _))
    _ = atomRhoMin (a : ℝ) (tolerance d.activeScale Y) * Real.log a *
        (C ^ (-1 / (2 * κ)) * cellWidth κ (cellHeight d.activeWindowMass Y)) := by unfold atomRhoMin; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hKwidth
      (mul_nonneg (Real.rpow_nonneg ha₀.le _) (Real.log_pos ha).le)

/-- Paper: X:atom, the true local target width and strict atom gap.
-/
theorem realActiveAtomWidthEventually {a : ℕ} (d : MStarDataDiv a)
    {κ CT C : ℝ} (hκ : 0 < κ) (hCT : 0 ≤ CT) (hC : 0 < C)
    {B : ℕ} (hB : 2 ≤ B) {Cpad : ℝ} (hCpad : 0 ≤ Cpad) :
    ∀ᶠ Y : ℝ in atTop, ∀ K : ℕ, 0 < K → (K : ℝ) ≤ C * cellHeight d.activeWindowMass Y →
      ∀ q : ℤ, ∀ iota : ℝ, iota ≤ CT / (B : ℝ)^(d.activeWordLength Y) →
      -logRatio a B * (d.activeWordLength Y : ℝ) + 2 * d.activeWindowMass Y ≤ (q : ℝ) →
      (iota + atomTailAt (a : ℝ) κ (cellHeight d.activeWindowMass Y) (tolerance d.activeScale Y) (readLength d.activeScale Cpad Y) q) / (a : ℝ)^q ≤
        atomRhoMin (a : ℝ) (tolerance d.activeScale Y) * Real.log a * cellWidth κ K := by
  filter_upwards [realActiveNormalizedWidthLeEventually d hκ hCT hC hB hCpad] with Y hY
  intro K hK hKH q iota hiota hq
  have hnorm := paper_normalized_target_bound d.two_le_a hB hCT (d.activeWordLength Y) q hiota hq
  exact (atom_actual_normalized_le (by exact_mod_cast (show 0 < a by have := d.two_le_a; omega))
    _ _ _ q hnorm).trans (hY K hK hKH)

/-- Paper: X:atom, the true local target width and strict atom gap.
-/
theorem realActiveAtomGapEventually {a : ℕ} (d : MStarDataDiv a)
    {κ CT gap : ℝ} (hκ : 0 < κ) (hCT : 0 ≤ CT) (hgap : 0 < gap)
    {B : ℕ} (hB : 2 ≤ B) {Cpad : ℝ} (hCpad : 0 ≤ Cpad) :
    ∀ᶠ Y : ℝ in atTop, ∀ q : ℤ, ∀ iota : ℝ, iota ≤ CT / (B : ℝ)^(d.activeWordLength Y) →
      -logRatio a B * (d.activeWordLength Y : ℝ) + 2 * d.activeWindowMass Y ≤ (q : ℝ) →
      (q : ℝ) ≤ -4 * (cellHeight d.activeWindowMass Y : ℝ) →
      atomRhoMax (a : ℝ) (tolerance d.activeScale Y) * (a : ℝ)^q +
        atomTailAt (a : ℝ) κ (cellHeight d.activeWindowMass Y) (tolerance d.activeScale Y) (readLength d.activeScale Cpad Y) q < gap - iota := by
  have ha : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by have := d.two_le_a; omega)
  have ha₀ : (0 : ℝ) < a := by linarith
  have hsmall : ∀ᶠ Y : ℝ in atTop, 5 * (a : ℝ)^(-(cellHeight d.activeWindowMass Y : ℝ)) < gap := by
    have hh := ((polynomial_power_decay ha (by norm_num : (0 : ℝ) < 1) 0).comp
      (cellHeightCastTendsto d.activeScale d.activeWindowMass d.activeScale_tendsto (activeMeanBounds d))).const_mul 5
    simpa only [Function.comp_apply, Real.rpow_zero, one_mul, neg_one_mul, mul_zero] using
      hh.eventually_lt_const (by simpa only [mul_zero] using hgap)
  filter_upwards [hsmall, activeAtomNormalizedMajorantLeEventually d κ CT hCT hCpad,
    toleranceLeCellHeightDivEightEventually d.activeScale d.activeWindowMass d.activeScale_tendsto (activeMeanBounds d), (cellHeightTendsto d.activeScale d.activeWindowMass d.activeScale_tendsto (activeMeanBounds d)).eventually_ge_atTop 8]
    with Y hsmall hwidth hL hH
  intro q iota hiota hqlo hqhi
  have hH₀ : 0 < cellHeight d.activeWindowMass Y := by omega
  have hHr : (8 : ℝ) ≤ cellHeight d.activeWindowMass Y := by exact_mod_cast hH
  have hnorm := (atom_actual_normalized_le ha₀ _ _ _ q
    (paper_normalized_target_bound d.two_le_a hB hCT (d.activeWordLength Y) q hiota hqlo)).trans hwidth
  have hδ := cellWidth_le_one_of_pos hκ (by omega : 1 ≤ cellHeight d.activeWindowMass Y)
  have hp : (a : ℝ)^(-2 * (tolerance d.activeScale Y : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ha.le (by
      have hL0 : (0 : ℝ) ≤ tolerance d.activeScale Y := by positivity
      linarith)
  have hD : cellWidth κ (cellHeight d.activeWindowMass Y) * (a : ℝ)^(-2 * (tolerance d.activeScale Y : ℝ)) ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hδ hp (Real.rpow_nonneg ha₀.le _) (by norm_num : (0 : ℝ) ≤ 1)
  have htotal : iota + atomTailAt (a : ℝ) κ (cellHeight d.activeWindowMass Y) (tolerance d.activeScale Y) (readLength d.activeScale Cpad Y) q ≤ 4 * (a : ℝ)^q := by
    apply (div_le_iff₀ (zpow_pos ha₀ q)).mp
    exact hnorm.trans (by nlinarith)
  have hqpow : (a : ℝ)^q ≤ (a : ℝ)^(-(cellHeight d.activeWindowMass Y : ℝ)) := by
    rw [← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le ha.le (by linarith)
  have hpivot : atomRhoMax (a : ℝ) (tolerance d.activeScale Y) * (a : ℝ)^q ≤
      (a : ℝ)^(-(cellHeight d.activeWindowMass Y : ℝ)) := by
    rw [atomRhoMax, ← Real.rpow_intCast, ← Real.rpow_add ha₀]
    exact Real.rpow_le_rpow_of_exponent_le ha.le (by linarith)
  nlinarith

end LambertDigits.Foundations.Analytic
