import LambertDigits.MultiValue.Model.Exponential.AdaptiveTailFactors

/-! # Vanishing actual tails for every adaptive class choice

both the literal selected-card tail and the literal
reserve tail vanish after division by the true lower envelope, base
logarithm and finite-type width. All exponents and coefficients are actual.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (p : WindowPivot d)

/-- the true real gap dominates five radii.
-/
theorem five_radius_le_atomK (κ : ℝ) (Y : ℕ) :
    5 * (L0 d Y : ℝ) ≤ p.atomK κ Y := by
  have ht := (p.totalWeight_bounds Y).1
  have hc : (0 : ℝ) ≤ ⌈p.gapArgument κ Y⌉₊ := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ L0 d Y := Nat.cast_nonneg _
  unfold atomK
  nlinarith

/-- the selected-card geometric ratio vanishes.
-/
theorem selectedRatio_tendsto_zero (κ : ℝ) :
    Tendsto (p.selectedRatio κ) atTop (𝓝 0) := by
  have hu := (polynomial_power_decay (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 5) 0).comp
      (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.L0_cast_tendsto d.majorantModel)
  simp only [Function.comp_apply, rpow_zero, one_mul] at hu
  apply squeeze_zero' (Eventually.of_forall (fun Y => (p.selectedRatio_pos κ Y).le))
    (Eventually.of_forall (fun Y => ?_)) hu
  calc
    _ ≤ p.base Y ^ (-5 * (L0 d Y : ℝ)) :=
      rpow_le_rpow_of_exponent_le (p.base_one_le Y) (by linarith [p.five_radius_le_atomK κ Y])
    _ ≤ (2 : ℝ) ^ (-5 * (L0 d Y : ℝ)) := p.base_rpow_le_two (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))

/-- the geometric denominator is uniformly bounded.
-/
theorem selected_geometric_le_twice_eventually (κ : ℝ) :
    ∀ᶠ Y in atTop,
      p.selectedRatio κ Y < 1 ∧
      p.selectedRatio κ Y / (1 - p.selectedRatio κ Y) ≤ 2 * p.selectedRatio κ Y := by
  filter_upwards [(p.selectedRatio_tendsto_zero κ).eventually_le_const
    (by norm_num : (0 : ℝ) < 1 / 2)] with Y hq
  have hq0 := (p.selectedRatio_pos κ Y).le
  refine ⟨by linarith, (div_le_iff₀ (by linarith : 0 < 1 - p.selectedRatio κ Y)).mpr ?_⟩
  nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq)]

/-- the logarithmic rounding absorbs the entire
two-envelope weight correction, leaving three radii of decay.
-/
theorem rhoMax_selectedRatio_le (κ : ℝ) {Y : ℕ} (hH : 0 < p.cellH Y) :
    p.rhoMax Y * p.selectedRatio κ Y ≤
      p.atomDelta κ Y * p.rhoMin Y * p.base Y ^ (1 - 3 * (L0 d Y : ℝ)) := by
  apply (mul_le_mul_of_nonneg_left (p.selectedRatio_le_delta κ hH) (p.rhoMax_pos Y).le).trans_eq
  unfold rhoMax rhoMin
  calc
    _ = p.atomDelta κ Y *
        (p.base Y ^ (p.totalWeight Y * L0 d Y + 1) *
          p.base Y ^ (-(2 * p.totalWeight Y + 3) * L0 d Y)) := by ring
    _ = p.atomDelta κ Y *
        (p.base Y ^ (-(p.totalWeight Y * L0 d Y)) *
          p.base Y ^ (1 - 3 * (L0 d Y : ℝ))) := by
      rw [← rpow_add (p.base_pos Y), ← rpow_add (p.base_pos Y)]
      congr 2
      ring
    _ = _ := by ring

/-- the literal selected-card tail is negligible
relative to the full normalized interval scale.
-/
theorem selected_tail_div_widthScale_tendsto_zero (κ : ℝ) :
    Tendsto (fun Y => (p.rhoMax Y *
      (p.selectedRatio κ Y / (1 - p.selectedRatio κ Y))) / p.widthScale κ Y)
      atTop (𝓝 0) := by
  have hdecay := (polynomial_power_decay (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 3) 0).comp
      (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.L0_cast_tendsto d.majorantModel)
  simp only [Function.comp_apply, rpow_zero, one_mul] at hdecay
  have hu : Tendsto (fun Y => (2 * d.K / log 2) * (2 : ℝ) ^ (-3 * (L0 d Y : ℝ)))
      atTop (𝓝 0) := by simpa [Function.comp_def, L0] using hdecay.const_mul (2 * d.K / log 2)
  apply squeeze_zero' _ _ hu
  · filter_upwards [p.selected_geometric_le_twice_eventually κ,
      p.cellH_tendsto.eventually_gt_atTop 0] with Y hq hH
    exact div_nonneg (mul_nonneg (p.rhoMax_pos Y).le
      (div_nonneg (p.selectedRatio_pos κ Y).le (by linarith [hq.1])))
      (p.widthScale_pos κ hH).le
  · filter_upwards [p.selected_geometric_le_twice_eventually κ,
      p.cellH_tendsto.eventually_gt_atTop 0] with Y hq hH
    have hδ : 0 < p.atomDelta κ Y := cellWidth_pos hH
    have hw := p.widthScale_pos κ hH
    have htwo : 0 < log (2 : ℝ) := log_pos (by norm_num)
    have hK : 0 ≤ d.K := by linarith [d.two_le_K]
    have hpower : p.base Y ^ (1 - 3 * (L0 d Y : ℝ)) ≤
        d.K * (2 : ℝ) ^ (-3 * (L0 d Y : ℝ)) := by
      rw [sub_eq_add_neg, rpow_add (p.base_pos Y), rpow_one]
      exact mul_le_mul (p.base_le_K Y)
        (by simpa only [neg_mul] using p.base_rpow_le_two (show -3 * (L0 d Y : ℝ) ≤ 0 from
          mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _)))
        (rpow_nonneg (p.base_pos Y).le _)
        (by linarith [d.two_le_K])
    calc
      _ ≤ (2 * (p.rhoMax Y * p.selectedRatio κ Y)) / p.widthScale κ Y := by
        apply div_le_div_of_nonneg_right _ hw.le
        nlinarith [mul_le_mul_of_nonneg_left hq.2 (p.rhoMax_pos Y).le]
      _ ≤ (2 * (p.atomDelta κ Y * p.rhoMin Y *
          p.base Y ^ (1 - 3 * (L0 d Y : ℝ)))) / p.widthScale κ Y :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (p.rhoMax_selectedRatio_le κ hH) (by norm_num)) hw.le
      _ = 2 * p.base Y ^ (1 - 3 * (L0 d Y : ℝ)) / log (p.base Y) := by
        unfold widthScale
        field_simp [(p.rhoMin_pos Y).ne', hδ.ne']
        <;> ring
      _ ≤ (2 * d.K * (2 : ℝ) ^ (-3 * (L0 d Y : ℝ))) / log (p.base Y) :=
        div_le_div_of_nonneg_right (by nlinarith [hpower]) (p.log_base_pos Y).le
      _ ≤ (2 * d.K * (2 : ℝ) ^ (-3 * (L0 d Y : ℝ))) / log 2 :=
        div_le_div_of_nonneg_left (by positivity) htwo (p.log_base_bounds Y).1
      _ = _ := by ring

/-- the literal unopened-reserve tail is negligible
after the same full interval normalization.
-/
theorem reserve_tail_div_widthScale_tendsto_zero (κ : ℝ) {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (fun Y => (p.rhoMax Y * ((d.truncationLengthNat B Y : ℝ) *
      p.base Y ^ (-(p.cellH Y : ℝ)))) / p.widthScale κ Y) atTop (𝓝 0) := by
  let CJ : ℝ := 2 * (2 / p.share)^2
  have hCJ : 0 ≤ CJ := by dsimp [CJ]; positivity
  have hu := ((polynomial_power_decay (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (4 + 1 / (2 * κ))).comp
      p.cellH_cast_tendsto).const_mul (CJ / log 2)
  simp only [mul_zero, Function.comp_apply] at hu
  apply squeeze_zero' _ _ hu
  · filter_upwards [p.cellH_tendsto.eventually_gt_atTop 0] with Y hH
    exact div_nonneg (mul_nonneg (p.rhoMax_pos Y).le
      (mul_nonneg (Nat.cast_nonneg _) (rpow_nonneg (p.base_pos Y).le _)))
      (p.widthScale_pos κ hH).le
  · filter_upwards [p.twice_weighted_radius_add_one_le_half_cellH_eventually,
      p.truncation_le_cellH_pow_four_eventually hB,
      p.cellH_tendsto.eventually_gt_atTop 0] with Y hL hJ hH
    have hHr : (0 : ℝ) < p.cellH Y := Nat.cast_pos.mpr hH
    have hbase := p.base_pos Y
    have htwo : 0 < log (2 : ℝ) := log_pos (by norm_num)
    have hp : p.base Y ^ (2 * p.totalWeight Y * L0 d Y + 1 - p.cellH Y) ≤
        (2 : ℝ) ^ (-(1 / 2 : ℝ) * p.cellH Y) := by
      calc
        _ ≤ p.base Y ^ (-(1 / 2 : ℝ) * p.cellH Y) :=
          rpow_le_rpow_of_exponent_le (p.base_one_le Y) (by linarith)
        _ ≤ _ := p.base_rpow_le_two
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
    have hb : (p.cellH Y : ℝ) ^ (1 / (2 * κ)) *
        p.base Y ^ (2 * p.totalWeight Y * L0 d Y + 1 - p.cellH Y) / log (p.base Y) ≤
        (p.cellH Y : ℝ) ^ (1 / (2 * κ)) *
          (2 : ℝ) ^ (-(1 / 2 : ℝ) * p.cellH Y) / log 2 := by
      apply (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp (rpow_nonneg hHr.le _)) (p.log_base_pos Y).le).trans
      exact div_le_div_of_nonneg_left (by positivity) htwo (p.log_base_bounds Y).1
    calc
      _ = (d.truncationLengthNat B Y : ℝ) *
          ((p.cellH Y : ℝ) ^ (1 / (2 * κ)) *
            p.base Y ^ (2 * p.totalWeight Y * L0 d Y + 1 - p.cellH Y) / log (p.base Y)) := by
        rw [show (2 * p.totalWeight Y * L0 d Y + 1 - p.cellH Y) =
          2 * p.totalWeight Y * L0 d Y + 1 + -(p.cellH Y : ℝ) by ring,
          ← p.rhoMax_power_div_widthScale κ _ hH]
        ring
      _ ≤ (CJ * (p.cellH Y : ℝ)^4) *
          ((p.cellH Y : ℝ) ^ (1 / (2 * κ)) *
            (2 : ℝ) ^ (-(1 / 2 : ℝ) * p.cellH Y) / log 2) :=
        mul_le_mul hJ hb
          (div_nonneg (mul_nonneg (rpow_nonneg hHr.le _) (rpow_nonneg hbase.le _))
            (p.log_base_pos Y).le)
          (mul_nonneg hCJ (pow_nonneg hHr.le _))
      _ = _ := by
        rw [rpow_add hHr, rpow_ofNat]
        ring

/-- the exact total tail has vanishing width ratio.
-/
theorem tail_div_widthScale_tendsto_zero (κ : ℝ) {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (fun Y => p.rhoMax Y * p.tailFactor κ B Y / p.widthScale κ Y)
      atTop (𝓝 0) := by
  have hh := (p.selected_tail_div_widthScale_tendsto_zero κ).add
    (p.reserve_tail_div_widthScale_tendsto_zero κ hB)
  simpa only [tailFactor, mul_add, add_div, add_zero] using hh

end LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
