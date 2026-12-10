import LambertDigits.MultiValue.Model.Exponential.AdaptiveGain

/-! # The real block step is logarithmic and small relative to its cell -/

noncomputable section
open Finset Filter Real
open scoped Classical Topology
namespace LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (p : WindowPivot d)

/-- one fixed upper constant for the true real gap.
-/
def stepConstant (κ : ℝ) : ℝ := (1 / (2 * κ) + 1) / log 2

theorem stepConstant_pos {κ : ℝ} (hκ : 0 < κ) : 0 < stepConstant κ := by
  have h2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  unfold stepConstant
  positivity

theorem blockStep_le_logCellH_eventually {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ Y in atTop, p.blockStep κ Y ≤ stepConstant κ * p.logCellH Y := by
  filter_upwards [(p.blockStep_log_base_div_logCellH_tendsto hκ).eventually_le_const
    (by linarith : 1 / (2 * κ) < 1 / (2 * κ) + 1),
    p.logCellH_tendsto.eventually_gt_atTop 0] with Y hs hH
  have hh := (div_le_iff₀ hH).mp hs
  have hbase := mul_le_mul_of_nonneg_left (p.log_base_bounds Y).1
    (p.blockStep_nonneg κ Y)
  have h := (le_div_iff₀ (log_pos (by norm_num) : 0 < log (2 : ℝ))).mpr
    (hbase.trans hh)
  convert h using 1 <;> unfold stepConstant <;> ring

theorem blockStep_le_nu_eventually {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ Y in atTop, 0 ≤ p.blockStep κ Y ∧
      p.blockStep κ Y ≤ stepConstant κ * nu d Y := by
  filter_upwards [p.blockStep_le_logCellH_eventually hκ,
    p.logCellH_upper_eventually, p.logCellH_tendsto.eventually_ge_atTop 0]
    with Y hs hu hH
  refine ⟨p.blockStep_nonneg κ Y, hs.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (by linarith) (stepConstant_pos hκ).le

theorem blockStep_div_cellH_tendsto_zero {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun Y => p.blockStep κ Y / p.cellH Y) atTop (𝓝 0) := by
  have hu : Tendsto (fun Y => stepConstant κ * (p.logCellH Y / p.cellH Y))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def, id_eq, logCellH] using
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        p.cellH_cast_tendsto).const_mul (stepConstant κ)
  apply squeeze_zero' (Eventually.of_forall (fun Y =>
    div_nonneg (p.blockStep_nonneg κ Y) (Nat.cast_nonneg _))) _ hu
  filter_upwards [p.blockStep_le_logCellH_eventually hκ] with Y hs
  simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hs
    (Nat.cast_nonneg (p.cellH Y) : (0 : ℝ) ≤ p.cellH Y)

end LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters.WindowPivot
