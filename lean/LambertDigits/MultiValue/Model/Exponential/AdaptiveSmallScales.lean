import LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters

/-! # Small-scale comparisons for the actual adaptive pivot

The estimates use the
same chosen class and the same literal total-mass parameters throughout.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
namespace LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (p : WindowPivot d)

/-- the true tolerance is negligible relative to H.
-/
theorem L0_div_cellH_tendsto_zero :
    Tendsto (fun Y => (L0 d Y : ℝ) / p.cellH Y) atTop (𝓝 0) := by
  have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp p.cellH_cast_tendsto
  have hm := p.L0_div_logCellH_tendsto_zero.mul hl
  simp only [zero_mul] at hm
  apply hm.congr'
  filter_upwards [p.logCellH_tendsto.eventually_gt_atTop 0] with Y hY
  change ((L0 d Y : ℝ) / p.logCellH Y) *
    (p.logCellH Y / (p.cellH Y : ℝ)) = (L0 d Y : ℝ) / p.cellH Y
  field_simp [hY.ne']

/-- the tolerance lies in one eighth of each cell.
-/
theorem L0_le_cellH_div_eight_eventually :
    ∀ᶠ Y : ℕ in atTop, (L0 d Y : ℝ) ≤ (p.cellH Y : ℝ) / 8 := by
  filter_upwards [p.L0_div_cellH_tendsto_zero.eventually_le_const
    (by norm_num : (0 : ℝ) < 1 / 8), p.cellH_tendsto.eventually_gt_atTop 0]
    with Y hL hH
  have hHr : (0 : ℝ) < p.cellH Y := Nat.cast_pos.mpr hH
  have hh := (div_le_iff₀ hHr).mp hL
  linarith

/-- every central factorial stays above half the mean.
-/
theorem typical_bulk_eventually :
    ∀ᶠ Y : ℕ in atTop,
      ((L0 d Y : ℝ) + 4) * p.cellH Y ≤ p.mean Y / 2 := by
  have hi : Tendsto (fun Y => (4 : ℝ) / p.cellH Y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop p.cellH_cast_tendsto
  have hl : Tendsto (fun Y => ((L0 d Y : ℝ) + 4) / p.cellH Y) atTop (𝓝 0) := by
    simpa only [add_div, add_zero] using p.L0_div_cellH_tendsto_zero.add hi
  filter_upwards [hl.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    p.cellH_tendsto.eventually_gt_atTop 0] with Y hL hH
  have hHr : (0 : ℝ) < p.cellH Y := Nat.cast_pos.mpr hH
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hHr).mp hL) hHr.le
  have hm := p.cellH_sq_le_mean Y
  nlinarith

/-- the truncation is bounded by a fixed multiple
of H to the fourth power, with the positive mass share retained.
-/
theorem truncation_le_cellH_pow_four_eventually {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y : ℕ in atTop,
      (d.truncationLengthNat B Y : ℝ) ≤
        (2 * (2 / p.share) ^ 2) * (p.cellH Y : ℝ) ^ 4 := by
  filter_upwards [d.majorantModel.eventually_truncationLengthNat_sq_bound hB,
    p.lambda_le_cellH_sq_eventually] with Y hJ hH
  have hLam : 0 ≤ lambda d Y := (by
    have := d.activeMass_ge_two (Y : ℝ)
    change 0 ≤ d.activeMass (Y : ℝ)
    linarith)
  have hJs : (d.truncationLengthNat B Y : ℝ) ≤ 2 * lambda d Y ^ 2 := by
    change (d.truncationLengthNat B Y : ℝ) + 1 ≤ 2 * lambda d Y ^ 2 at hJ
    linarith
  calc
    _ ≤ 2 * lambda d Y ^ 2 := hJs
    _ ≤ 2 * ((2 / p.share) * (p.cellH Y : ℝ) ^ 2) ^ 2 := by gcongr
    _ = _ := by ring

/-- the finite nonpivot correction alphabet has
negligible logarithmic cost, even before multiplication by rank minus one.
-/
theorem log_correction_width_div_logCellH_tendsto_zero :
    Tendsto (fun Y => log (2 * (L0 d Y : ℝ) + 1) / p.logCellH Y) atTop (𝓝 0) := by
  have hi : Tendsto (fun Y => (1 : ℝ) / p.logCellH Y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop p.logCellH_tendsto
  have hu : Tendsto (fun Y => (2 * (L0 d Y : ℝ) + 1) / p.logCellH Y) atTop (𝓝 0) := by
    simpa only [add_div, mul_div_assoc, mul_zero, zero_add] using
      (p.L0_div_logCellH_tendsto_zero.const_mul 2).add hi
  apply squeeze_zero' _ _ hu
  · filter_upwards [p.logCellH_tendsto.eventually_ge_atTop 0] with Y hH
    exact div_nonneg (log_nonneg (by have := Nat.cast_nonneg (L0 d Y) (α := ℝ); linarith)) hH
  · filter_upwards [p.logCellH_tendsto.eventually_ge_atTop 0] with Y hH
    exact div_le_div_of_nonneg_right
      ((log_le_sub_one_of_pos (by positivity : 0 < 2 * (L0 d Y : ℝ) + 1)).trans
        (by linarith)) hH

/-- the actual expected reserve size diverges.
-/
theorem varrho_mul_cellH_tendsto :
    Tendsto (fun Y => varrho d Y * (p.cellH Y : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' atTop _
    (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.varrho_mul_L0_tendsto d.majorantModel)
  filter_upwards [p.L0_le_cellH_div_eight_eventually] with Y hY
  apply mul_le_mul_of_nonneg_left _
    (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.varrho_pos d.majorantModel Y).le
  have hH : (0 : ℝ) ≤ p.cellH Y := Nat.cast_nonneg _
  linarith

theorem inverse_reserve_scale_tendsto_zero :
    Tendsto (fun Y => 1 / (varrho d Y * (p.cellH Y : ℝ))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop p.varrho_mul_cellH_tendsto

end LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
