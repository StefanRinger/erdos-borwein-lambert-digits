import LambertDigits.MultiValue.Model.Exponential.AdaptiveTails
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.AtomWidth

/-! # Actual target and tail bounds for adaptive multi-value cells

the deterministic target, selected-card tail and
unopened reserve are small on the actual finite-type interval scale.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (p : WindowPivot d)

/-- the unnormalized literal tail tends to zero.
-/
theorem tailFactor_tendsto_zero (κ : ℝ) {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (p.tailFactor κ B) atTop (𝓝 0) := by
  have hselected : Tendsto (fun Y => p.selectedRatio κ Y /
      (1 - p.selectedRatio κ Y)) atTop (𝓝 0) := by
    have hh := (p.selectedRatio_tendsto_zero κ).div
      (tendsto_const_nhds.sub (p.selectedRatio_tendsto_zero κ)) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    change Tendsto (fun Y => p.selectedRatio κ Y / (1 - p.selectedRatio κ Y))
      atTop (𝓝 ((0 : ℝ) / (1 - 0))) at hh
    simpa using hh
  have hreserve : Tendsto (fun Y => (d.truncationLengthNat B Y : ℝ) *
      p.base Y ^ (-(p.cellH Y : ℝ))) atTop (𝓝 0) := by
    have hu := (p.polynomial_base_decay (by norm_num : (0 : ℝ) < 1) 4).const_mul
      (2 * (2 / p.share)^2)
    simp only [neg_one_mul, mul_zero] at hu
    apply squeeze_zero' (Eventually.of_forall (fun Y =>
      mul_nonneg (Nat.cast_nonneg _) (rpow_nonneg (p.base_pos Y).le _))) _ hu
    filter_upwards [p.truncation_le_cellH_pow_four_eventually hB] with Y hJ
    simpa only [rpow_ofNat, mul_assoc] using
      mul_le_mul_of_nonneg_right hJ (rpow_nonneg (p.base_pos Y).le (-(p.cellH Y : ℝ)))
  change Tendsto (fun Y => p.selectedRatio κ Y / (1 - p.selectedRatio κ Y) +
    (d.truncationLengthNat B Y : ℝ) * p.base Y ^ (-(p.cellH Y : ℝ))) atTop (𝓝 0)
  simpa only [add_zero] using hselected.add hreserve

/-- the actual pivot envelope has exponentially
vanishing size at the upper end of the selected-height window.
-/
theorem envelope_gap_tendsto_zero :
    Tendsto (fun Y => p.rhoMax Y * p.base Y ^ (-4 * (p.cellH Y : ℝ)))
      atTop (𝓝 0) := by
  have hu := p.polynomial_base_decay (by norm_num : (0 : ℝ) < 1) 0
  simp only [rpow_zero, one_mul, neg_one_mul] at hu
  apply squeeze_zero' (Eventually.of_forall (fun Y =>
    mul_nonneg (p.rhoMax_pos Y).le (rpow_nonneg (p.base_pos Y).le _))) _ hu
  filter_upwards [p.twice_weighted_radius_add_one_le_half_cellH_eventually] with Y hL
  unfold rhoMax
  rw [← rpow_add (p.base_pos Y)]
  apply rpow_le_rpow_of_exponent_le (p.base_one_le Y)
  have ht := (p.totalWeight_bounds Y).1
  have hrad : 0 ≤ p.totalWeight Y * (L0 d Y : ℝ) :=
    mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hH : (0 : ℝ) ≤ p.cellH Y := Nat.cast_nonneg _
  linarith

/-- the true envelope with its entire tail has
vanishing size, uniformly under adaptive choices of the pivot class.
-/
theorem full_gap_tendsto_zero (κ : ℝ) {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (fun Y => p.rhoMax Y * p.base Y ^ (-4 * (p.cellH Y : ℝ)) *
      (1 + p.tailFactor κ B Y)) atTop (𝓝 0) := by
  simpa using p.envelope_gap_tendsto_zero.mul
    (tendsto_const_nhds.add (p.tailFactor_tendsto_zero κ hB))

/-- the exact target contribution is negligible
relative to the full interval scale already at the pivot mean.
-/
theorem target_div_widthScale_tendsto_zero (κ : ℝ) {CT : ℝ} (hCT : 0 ≤ CT) :
    Tendsto (fun Y => CT * p.base Y ^ (-2 * p.mean Y) / p.widthScale κ Y)
      atTop (𝓝 0) := by
  have hu := ((polynomial_power_decay (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1) (1 / (2 * κ))).comp p.cellH_cast_tendsto).const_mul
      (CT / log 2)
  simp only [Function.comp_apply, neg_one_mul, mul_zero] at hu
  apply squeeze_zero' _ _ hu
  · filter_upwards [p.cellH_tendsto.eventually_gt_atTop 0] with Y hH
    exact div_nonneg (mul_nonneg hCT (rpow_nonneg (p.base_pos Y).le _))
      (p.widthScale_pos κ hH).le
  · filter_upwards [p.twice_weighted_radius_add_one_le_half_cellH_eventually,
      p.cellH_tendsto.eventually_ge_atTop 1] with Y hL hH
    have hH0 : 0 < p.cellH Y := by omega
    have hHr : (1 : ℝ) ≤ p.cellH Y := by exact_mod_cast hH
    have hHpos : (0 : ℝ) < p.cellH Y := by linarith
    have htwo : 0 < log (2 : ℝ) := log_pos (by norm_num)
    have ht := (p.totalWeight_bounds Y).1
    have hrad : 0 ≤ p.totalWeight Y * (L0 d Y : ℝ) :=
      mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have he : -2 * p.mean Y + p.totalWeight Y * L0 d Y ≤ -(p.cellH Y : ℝ) := by
      nlinarith [p.cellH_sq_le_mean Y]
    have hp : p.base Y ^ (-2 * p.mean Y + p.totalWeight Y * L0 d Y) ≤
        (2 : ℝ) ^ (-(p.cellH Y : ℝ)) :=
      (rpow_le_rpow_of_exponent_le (p.base_one_le Y) he).trans
        (p.base_rpow_le_two (neg_nonpos.mpr (Nat.cast_nonneg _)))
    calc
      _ = CT * ((p.cellH Y : ℝ) ^ (1 / (2 * κ)) *
          p.base Y ^ (-2 * p.mean Y + p.totalWeight Y * L0 d Y) / log (p.base Y)) := by
        rw [mul_div_assoc, p.power_div_widthScale κ _ hH0]
      _ ≤ CT * ((p.cellH Y : ℝ) ^ (1 / (2 * κ)) *
          (2 : ℝ) ^ (-(p.cellH Y : ℝ)) / log (p.base Y)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp (rpow_nonneg hHpos.le _)) (p.log_base_pos Y).le) hCT
      _ ≤ CT * ((p.cellH Y : ℝ) ^ (1 / (2 * κ)) *
          (2 : ℝ) ^ (-(p.cellH Y : ℝ)) / log 2) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) htwo (p.log_base_bounds Y).1) hCT
      _ = _ := by ring

/-- the exact target and the complete actual tail
have a vanishing normalized width ratio.
-/
theorem target_tail_div_widthScale_tendsto_zero (κ : ℝ) {CT : ℝ} (hCT : 0 ≤ CT)
    {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (fun Y => (CT * p.base Y ^ (-2 * p.mean Y) +
      p.rhoMax Y * p.tailFactor κ B Y) / p.widthScale κ Y) atTop (𝓝 0) := by
  simpa only [add_div, add_zero] using
    (p.target_div_widthScale_tendsto_zero κ hCT).add
      (p.tail_div_widthScale_tendsto_zero κ hB)

/-- one uniform eventual inequality covers every
true cell window and every complete multi-value mean above the pivot mean.
-/
theorem target_tail_le_cellWidth_eventually {κ CT CW : ℝ}
    (hκ : 0 < κ) (hCT : 0 ≤ CT) (hCW : 0 < CW) {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y in atTop, ∀ (M : ℝ) (K : ℕ), p.mean Y ≤ M → 0 < K →
      (K : ℝ) ≤ CW * p.cellH Y →
      CT * p.base Y ^ (-2 * M) + p.rhoMax Y * p.tailFactor κ B Y ≤
        p.rhoMin Y * log (p.base Y) * cellWidth κ K := by
  have hc : 0 < CW ^ (-1 / (2 * κ)) := rpow_pos_of_pos hCW _
  filter_upwards [(p.target_tail_div_widthScale_tendsto_zero κ hCT hB).eventually_le_const hc,
    p.cellH_tendsto.eventually_gt_atTop 0] with Y hsmall hH
  intro M K hM hK hKH
  have hw := (div_le_iff₀ (p.widthScale_pos κ hH)).mp hsmall
  have hcwidth := cellWidth_lower_of_cell_length_le hκ hCW hH hK hKH
  calc
    _ ≤ CT * p.base Y ^ (-2 * p.mean Y) + p.rhoMax Y * p.tailFactor κ B Y := by
      exact add_le_add (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le (p.base_one_le Y) (by linarith)) hCT) le_rfl
    _ ≤ CW ^ (-1 / (2 * κ)) * p.widthScale κ Y := hw
    _ = p.rhoMin Y * log (p.base Y) *
        (CW ^ (-1 / (2 * κ)) * cellWidth κ (p.cellH Y)) := by
      unfold widthScale atomDelta
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcwidth
      (mul_nonneg (p.rhoMin_pos Y).le (p.log_base_pos Y).le)

end LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
