import LambertDigits.Normality.Divergence.Exponential.ActiveParameters

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks
open LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
namespace LambertDigits.Normality.Divergence.Exponential.ActiveParameters
variable {a : ℕ}

/-- Paper: X:atom, the literal tolerance diverges.
-/
theorem L0_tendsto (d : MStarDataDiv a) : Tendsto (L0 d) atTop atTop :=
  tendsto_nat_ceil_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp (nu_tendsto d))

/-- Paper: X:atom, the real tolerance diverges.
-/
theorem L0_cast_tendsto (d : MStarDataDiv a) :
    Tendsto (fun Y => (L0 d Y : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (L0_tendsto d)

/-- Paper: X:atom, the actual Poisson cell height diverges.
-/
theorem cellH_tendsto (d : MStarDataDiv a) : Tendsto (cellH d) atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp (mu_tendsto d))

/-- Paper: X:atom, the real actual cell height diverges.
-/
theorem cellH_cast_tendsto (d : MStarDataDiv a) :
    Tendsto (fun Y => (cellH d Y : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (cellH_tendsto d)

/-- Paper: X:atom, the actual small interval width tends to zero.
-/
theorem atomDelta_tendsto_zero (d : MStarDataDiv a) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (atomDelta d κ) atTop (𝓝 0) := by
  change Tendsto (fun Y => (cellH d Y : ℝ) ^ (-1 / (2 * κ))) atTop (𝓝 0)
  simpa only [Function.comp_def, neg_div] using
    (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / (2 * κ))).comp
      (cellH_cast_tendsto d)

/-- Paper: X:atom, logarithmic tolerance is negligible on the active square-root scale.
-/
theorem L0_div_sqrt_lambda_tendsto_zero (d : MStarDataDiv a) :
    Tendsto (fun Y => (L0 d Y : ℝ) / Real.sqrt (lambda d Y)) atTop (𝓝 0) := by
  have hbase := (isLittleO_log_rpow_rpow_atTop (9 / 10 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp (lambda_tendsto d)
  have hone : Tendsto (fun Y => 1 / (lambda d Y ^ (1 / 2 : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp (lambda_tendsto d))
  have hupper : Tendsto (fun Y => (nu d Y ^ (9 / 10 : ℝ) + 1) /
      (lambda d Y ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa only [add_div, nu, Function.comp_apply, zero_add] using hbase.add hone
  simp_rw [Real.sqrt_eq_rpow]
  apply squeeze_zero'
  · filter_upwards [(lambda_tendsto d).eventually_ge_atTop 0] with Y hlam
    exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hlam _)
  · filter_upwards [(nu_tendsto d).eventually_ge_atTop 0,
      (lambda_tendsto d).eventually_gt_atTop 0] with Y hnu hlam
    exact div_le_div_of_nonneg_right
      (Nat.ceil_lt_add_one (Real.rpow_nonneg hnu (9 / 10 : ℝ))).le
      (Real.rpow_nonneg hlam.le _)
  · exact hupper

/-- Paper: X:atom, the exact rounded cell height controls its actual mean.
-/
theorem mu_le_four_cellH_sq_eventually (d : MStarDataDiv a) :
    ∀ᶠ Y in atTop, mu d Y ≤ 4 * (cellH d Y : ℝ) ^ 2 := by
  filter_upwards [(cellH_tendsto d).eventually_ge_atTop 1] with Y hH
  have hHr : (1 : ℝ) ≤ cellH d Y := by exact_mod_cast hH
  have hfloor := Nat.lt_floor_add_one (Real.sqrt (mu d Y))
  change Real.sqrt (mu d Y) < (cellH d Y : ℝ) + 1 at hfloor
  have hsqrt := Real.sq_sqrt (mu_nonneg d Y)
  have hsqrt0 := Real.sqrt_nonneg (mu d Y)
  nlinarith [sq_nonneg ((cellH d Y : ℝ) - 1)]

/-- Paper: X:atom, actual active mass is controlled by the cell height with an absolute constant.
-/
theorem lambda_le_cellH_sq_eventually (d : MStarDataDiv a) :
    ∀ᶠ Y in atTop, lambda d Y ≤ 8 * (cellH d Y : ℝ) ^ 2 := by
  filter_upwards [mu_bounds_eventually d, mu_le_four_cellH_sq_eventually d] with Y hm hH
  nlinarith [hm.1]

/-- Paper: X:atom, the true tolerance fits inside each actual cell.
-/
theorem L0_le_cellH_div_eight_eventually (d : MStarDataDiv a) :
    ∀ᶠ Y in atTop, (L0 d Y : ℝ) ≤ (cellH d Y : ℝ) / 8 := by
  have hsmall := (L0_div_sqrt_lambda_tendsto_zero d).eventually_le_const
    (by norm_num : (0 : ℝ) < 1 / 32)
  filter_upwards [hsmall, lambda_le_cellH_sq_eventually d,
    (lambda_tendsto d).eventually_gt_atTop 0] with Y hL hH hlam
  have hsqrtScale : 0 < Real.sqrt (lambda d Y) := Real.sqrt_pos.2 hlam
  have hL' := (div_le_iff₀ hsqrtScale).mp hL
  have hhigh : Real.sqrt (lambda d Y) ≤ 4 * (cellH d Y : ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by nlinarith [sq_nonneg (cellH d Y : ℝ)]⟩
  nlinarith

/-- Paper: X:atom, the actual truncation is bounded by the fourth power of the actual cell height.
-/
theorem J_le_cellH_pow_four_eventually (d : MStarDataDiv a)
    {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y in atTop, (J d B Y : ℝ) ≤ 128 * (cellH d Y : ℝ) ^ 4 := by
  filter_upwards [J_add_one_le_two_lambda_sq_eventually d hB,
    lambda_le_cellH_sq_eventually d,
    (lambda_tendsto d).eventually_ge_atTop 0] with Y hJ hlam hl0
  calc
    (J d B Y : ℝ) ≤ 2 * lambda d Y ^ 2 := by linarith
    _ ≤ 2 * (8 * (cellH d Y : ℝ)^2)^2 := by gcongr
    _ = _ := by ring

end LambertDigits.Normality.Divergence.Exponential.ActiveParameters
