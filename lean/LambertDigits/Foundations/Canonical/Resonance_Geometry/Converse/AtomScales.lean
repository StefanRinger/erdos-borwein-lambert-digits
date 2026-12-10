import LambertDigits.Resonance.Geometry.Converse.AtomConstants
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.PrimeWindowScales

/-! Literal L0, H, delta and k of the paper, at the actual active Poisson mean. -/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks
open scoped Topology Classical

namespace LambertDigits.Resonance.Geometry.Converse.ExponentialParameters

set_option backward.isDefEq.respectTransparency false

def L0 (Y : ℕ) : ℕ := ⌈nu Y ^ (9 / 10 : ℝ)⌉₊
def cellH {a : ℕ} (d : MStarData a) (Y : ℕ) : ℕ := poissonCellHeight (mu d Y)
def atomDelta {a : ℕ} (d : MStarData a) (κ : ℝ) (Y : ℕ) : ℝ := cellWidth κ (cellH d Y)
def atomK {a : ℕ} (d : MStarData a) (κ : ℝ) (Y : ℕ) : ℕ :=
  atomGap (a : ℝ) κ (cellH d Y) (L0 Y)

theorem L0_tendsto : Tendsto L0 atTop atTop :=
  tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp nu_tendsto)

theorem L0_cast_tendsto : Tendsto (fun Y => (L0 Y : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp L0_tendsto

theorem cellH_tendsto {a : ℕ} (d : MStarData a) : Tendsto (cellH d) atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp (mu_tendsto d))

theorem cellH_cast_tendsto {a : ℕ} (d : MStarData a) :
    Tendsto (fun Y => (cellH d Y : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (cellH_tendsto d)

theorem atomDelta_tendsto_zero {a : ℕ} (d : MStarData a) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (atomDelta d κ) atTop (𝓝 0) := by
  change Tendsto (fun Y => (cellH d Y : ℝ) ^ (-1 / (2 * κ))) atTop (𝓝 0)
  simpa only [Function.comp_def, neg_div] using
    (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / (2 * κ))).comp
      (cellH_cast_tendsto d)

theorem L0_div_sqrt_lambda_tendsto_zero :
    Tendsto (fun Y => (L0 Y : ℝ) / Real.sqrt (lambda Y)) atTop (𝓝 0) := by
  have hbase := (isLittleO_log_rpow_rpow_atTop (9 / 10 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp lambda_tendsto
  have hone : Tendsto (fun Y => 1 / (lambda Y ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp lambda_tendsto)
  have hupper : Tendsto (fun Y => (nu Y ^ (9 / 10 : ℝ) + 1) /
      (lambda Y ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa only [add_div, nu, Function.comp_apply, zero_add] using hbase.add hone
  simp_rw [Real.sqrt_eq_rpow]
  apply squeeze_zero'
  · filter_upwards [lambda_tendsto.eventually_ge_atTop 0] with Y hlam
    exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hlam _)
  · filter_upwards [nu_tendsto.eventually_ge_atTop 0,
      lambda_tendsto.eventually_gt_atTop 0] with Y hnu hlam
    have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg hnu (9 / 10 : ℝ))
    exact div_le_div_of_nonneg_right hceil.le (Real.rpow_nonneg hlam.le _)
  · exact hupper

theorem mu_le_four_cellH_sq_eventually {a : ℕ} (d : MStarData a) :
    ∀ᶠ Y in atTop, mu d Y ≤ 4 * (cellH d Y : ℝ) ^ 2 := by
  filter_upwards [(cellH_tendsto d).eventually_ge_atTop 1] with Y hH
  have hHr : (1 : ℝ) ≤ cellH d Y := by exact_mod_cast hH
  have hfloor := Nat.lt_floor_add_one (Real.sqrt (mu d Y))
  change Real.sqrt (mu d Y) < (cellH d Y : ℝ) + 1 at hfloor
  have hsqrt := Real.sq_sqrt (mu_nonneg d Y)
  have hsqrt0 := Real.sqrt_nonneg (mu d Y)
  nlinarith [sq_nonneg ((cellH d Y : ℝ) - 1)]

theorem L0_le_cellH_div_eight_eventually {a : ℕ} (d : MStarData a) :
    ∀ᶠ Y in atTop, (L0 Y : ℝ) ≤ (cellH d Y : ℝ) / 8 := by
  have hc : 0 < Real.sqrt (d.κ₀ / 2) := Real.sqrt_pos.2 (half_pos d.κ₀_pos)
  have hsmall := L0_div_sqrt_lambda_tendsto_zero.eventually_le_const
    (show (0 : ℝ) < Real.sqrt (d.κ₀ / 2) / 16 by positivity)
  filter_upwards [hsmall, mu_bounds_eventually d, mu_le_four_cellH_sq_eventually d,
    lambda_tendsto.eventually_gt_atTop 0] with Y hL hmu hH hlam
  have hsqrtScale : 0 < Real.sqrt (lambda Y) := Real.sqrt_pos.2 hlam
  have hL' := (div_le_iff₀ hsqrtScale).mp hL
  have hlow : Real.sqrt (d.κ₀ / 2) * Real.sqrt (lambda Y) ≤ Real.sqrt (mu d Y) := by
    rw [← Real.sqrt_mul (half_pos d.κ₀_pos).le]
    apply Real.sqrt_le_sqrt
    nlinarith [hmu.1]
  have hhigh : Real.sqrt (mu d Y) ≤ 2 * (cellH d Y : ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by nlinarith [hH]⟩
  nlinarith

theorem lambda_le_cellH_sq_eventually {a : ℕ} (d : MStarData a) :
    ∀ᶠ Y in atTop, lambda Y ≤ (8 / d.κ₀) * (cellH d Y : ℝ)^2 := by
  filter_upwards [mu_bounds_eventually d, mu_le_four_cellH_sq_eventually d] with Y hm hH
  calc
    lambda Y ≤ 8 * (cellH d Y : ℝ)^2 / d.κ₀ :=
      (le_div_iff₀ d.κ₀_pos).mpr (by nlinarith [hm.1])
    _ = _ := by ring

theorem J_le_cellH_pow_four_eventually {a : ℕ} (d : MStarData a)
    {eta : ℝ} {B : ℕ} (heta : 0 < eta) (hB : 2 ≤ B) :
    ∀ᶠ Y in atTop, (J eta B Y : ℝ) ≤ (128 / d.κ₀^2) * (cellH d Y : ℝ)^4 := by
  filter_upwards [J_add_one_le_two_lambda_sq_eventually heta hB,
    lambda_le_cellH_sq_eventually d, lambda_tendsto.eventually_ge_atTop 0] with Y hJ hlam hl0
  calc
    (J eta B Y : ℝ) ≤ 2 * lambda Y ^ 2 := by linarith
    _ ≤ 2 * ((8 / d.κ₀) * (cellH d Y : ℝ)^2)^2 := by gcongr
    _ = _ := by ring

#print axioms L0_div_sqrt_lambda_tendsto_zero
#print axioms L0_le_cellH_div_eight_eventually
#print axioms J_le_cellH_pow_four_eventually

end LambertDigits.Resonance.Geometry.Converse.ExponentialParameters
