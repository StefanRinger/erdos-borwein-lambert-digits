import LambertDigits.Rates.ArithmeticWindow
import LambertDigits.Rates.ArithmeticVarianceCenter
import LambertDigits.Normality.Divergence.Exponential.GainFoundations
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ReserveParameter

/-!
# Actual optimized cell and atom parameters

The fixed positive multiplier `K` controls the enlarged bottom band.
It is a numerical parameter, not a probabilistic or arithmetic input.
-/

noncomputable section
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry.Converse
open scoped Topology Classical

namespace LambertDigits.Rates.Arithmetic

variable {a : ℕ}

def cellH (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℕ) : ℕ := poissonCellHeight (mu d Y)
def atomDelta (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (κ : ℝ) (Y : ℕ) : ℝ :=
  cellWidth κ (cellH d Y)
def atomK (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (K κ : ℝ) (Y : ℕ) : ℕ :=
  atomGap (a : ℝ) κ (cellH d Y) (L0 d K Y)
def varrho (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℕ) : ℝ :=
  ∏ p ∈ (D d Y).primesLE, (1 - (p : ℝ)⁻¹)
def logCellH (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (Y : ℕ) : ℝ := log (cellH d Y : ℝ)
def blockStep (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (K κ : ℝ) (Y : ℕ) : ℕ :=
  atomK d K κ Y + L0 d K Y
def atomTheta (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (κ C : ℝ) (Y : ℕ) : ℝ :=
  C * atomDelta d κ Y / varrho d Y
def reserveThreshold (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (angle : ℝ) (Y : ℕ) : ℝ :=
  paperReserveConstant angle * varrho d Y * (cellH d Y : ℝ)

theorem L0_base_div_nu (d : LambertDigits.Normality.Divergence.MStarDataDiv a) (K : ℝ) (Y : ℕ) :
    (K * (nu d Y) ^ dilationExponent * log (nu d Y)) / nu d Y =
      K * budgetWeight (nu d Y) := by
  have hn := activeNu_pos d (Y : ℝ)
  have he : (nu d Y) ^ dilationExponent / nu d Y = (nu d Y) ^ (-budgetExponent) := by
    rw [show -budgetExponent = dilationExponent - 1 by rw [budgetExponent_eq_one_sub]; ring]
    rw [rpow_sub hn, rpow_one]
  unfold budgetWeight
  calc
    _ = K * ((nu d Y) ^ dilationExponent / nu d Y) * log (nu d Y) := by ring
    _ = _ := by rw [he]; ring

theorem L0_tendsto (d : LambertDigits.Normality.Divergence.MStarDataDiv a) {K : ℝ} (hK : 0 < K) :
    Tendsto (L0 d K) atTop atTop := by
  apply tendsto_nat_ceil_atTop.comp
  have hbase := ((tendsto_rpow_atTop dilationExponent_pos).comp (nu_tendsto d)).const_mul_atTop hK
  apply tendsto_atTop_mono' atTop _ hbase
  filter_upwards [(Real.tendsto_log_atTop.comp (nu_tendsto d)).eventually_ge_atTop 1]
    with Y hlog
  have hp : 0 ≤ K * (nu d Y) ^ dilationExponent :=
    mul_nonneg hK.le (rpow_nonneg (activeNu_pos d (Y : ℝ)).le _)
  simpa only [Function.comp_apply, mul_one, nu, activeNu] using
    mul_le_mul_of_nonneg_left hlog hp

theorem L0_cast_tendsto (d : LambertDigits.Normality.Divergence.MStarDataDiv a) {K : ℝ} (hK : 0 < K) :
    Tendsto (fun Y => (L0 d K Y : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (L0_tendsto d hK)

theorem L0_div_nu_tendsto_zero (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (fun Y => (L0 d K Y : ℝ) / nu d Y) atTop (𝓝 0) := by
  have hb := (budgetWeight_tendsto_zero.comp (nu_tendsto d)).const_mul K
  have hi : Tendsto (fun Y => 1 / nu d Y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (nu_tendsto d)
  have hu : Tendsto (fun Y => K * budgetWeight (nu d Y) + 1 / nu d Y) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, zero_add] using hb.add hi
  apply squeeze_zero' (g := fun Y : ℕ => K * budgetWeight (nu d Y) + 1 / nu d Y) ?_ ?_ hu
  · exact Eventually.of_forall (fun Y : ℕ =>
      div_nonneg (Nat.cast_nonneg (L0 d K Y)) (activeNu_pos d (Y : ℝ)).le)
  · filter_upwards [(nu_tendsto d).eventually_ge_atTop 1] with Y hν
    have hn := activeNu_pos d (Y : ℝ)
    have hb0 : 0 ≤ K * (nu d Y) ^ dilationExponent * log (nu d Y) :=
      mul_nonneg (mul_nonneg hK (rpow_nonneg hn.le _)) (log_nonneg hν)
    have hc : (L0 d K Y : ℝ) ≤ K * (nu d Y) ^ dilationExponent * log (nu d Y) + 1 :=
      (Nat.ceil_lt_add_one hb0).le
    calc
      _ ≤ (K * (nu d Y) ^ dilationExponent * log (nu d Y) + 1) / nu d Y :=
        div_le_div_of_nonneg_right hc hn.le
      _ = _ := by rw [add_div, L0_base_div_nu]

theorem cellH_tendsto (d : LambertDigits.Normality.Divergence.MStarDataDiv a) : Tendsto (cellH d) atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp (mu_tendsto d))

theorem cellH_cast_tendsto (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    Tendsto (fun Y => (cellH d Y : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (cellH_tendsto d)

theorem atomDelta_tendsto_zero (d : LambertDigits.Normality.Divergence.MStarDataDiv a) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (atomDelta d κ) atTop (𝓝 0) := by
  change Tendsto (fun Y => (cellH d Y : ℝ) ^ (-1 / (2 * κ))) atTop (𝓝 0)
  simpa only [Function.comp_def, neg_div] using
    (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / (2 * κ))).comp
      (cellH_cast_tendsto d)

theorem L0_div_sqrt_lambda_tendsto_zero (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (fun Y => (L0 d K Y : ℝ) / sqrt (lambda d Y)) atTop (𝓝 0) := by
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
    (lambda_tendsto d)
  have h := (L0_div_nu_tendsto_zero d hK).mul hlog
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [] with Y
  change (L0 d K Y : ℝ) / nu d Y *
    (log (lambda d Y) / (lambda d Y) ^ (1 / 2 : ℝ)) = _
  rw [← sqrt_eq_rpow]
  change (L0 d K Y : ℝ) / nu d Y * (nu d Y / sqrt (lambda d Y)) = _
  field_simp [(activeNu_pos d (Y : ℝ)).ne']

theorem mu_le_four_cellH_sq_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y in atTop, mu d Y ≤ 4 * (cellH d Y : ℝ) ^ 2 := by
  filter_upwards [(cellH_tendsto d).eventually_ge_atTop 1] with Y hH
  have hHr : (1 : ℝ) ≤ cellH d Y := by exact_mod_cast hH
  have hfloor := Nat.lt_floor_add_one (sqrt (mu d Y))
  change sqrt (mu d Y) < (cellH d Y : ℝ) + 1 at hfloor
  have hsqrt := sq_sqrt (mu_nonneg d Y)
  have hsqrt0 := sqrt_nonneg (mu d Y)
  nlinarith [sq_nonneg ((cellH d Y : ℝ) - 1)]

theorem lambda_le_cellH_sq_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y in atTop, lambda d Y ≤ 8 * (cellH d Y : ℝ) ^ 2 := by
  filter_upwards [mu_bounds_eventually d, mu_le_four_cellH_sq_eventually d] with Y hm hH
  nlinarith [hm.1]

theorem L0_le_cellH_div_eight_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ Y in atTop, (L0 d K Y : ℝ) ≤ (cellH d Y : ℝ) / 8 := by
  filter_upwards [(L0_div_sqrt_lambda_tendsto_zero d hK).eventually_le_const
      (by norm_num : (0 : ℝ) < 1 / 32), lambda_le_cellH_sq_eventually d]
    with Y hL hH
  have hs := sqrt_pos.2 (d.activeScale_pos (Y : ℝ))
  have hL' := (div_le_iff₀ hs).mp hL
  have hhigh : sqrt (lambda d Y) ≤ 4 * (cellH d Y : ℝ) := by
    apply sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [sq_nonneg (cellH d Y : ℝ)]⟩
  nlinarith

theorem J_le_cellH_pow_four_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a)
    {B : ℕ} (hB : 2 ≤ B) :
    ∀ᶠ Y in atTop, (J d B Y : ℝ) ≤ 128 * (cellH d Y : ℝ) ^ 4 := by
  filter_upwards [d.eventually_truncationLengthNat_sq_bound hB,
    lambda_le_cellH_sq_eventually d] with Y hJ hmass
  have hmass0 := (d.activeScale_pos (Y : ℝ)).le
  calc
    (J d B Y : ℝ) ≤ 2 * lambda d Y ^ 2 := by linarith
    _ ≤ 2 * (8 * (cellH d Y : ℝ)^2)^2 := by gcongr
    _ = _ := by ring

theorem logCellH_tendsto (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    Tendsto (logCellH d) atTop atTop := Real.tendsto_log_atTop.comp (cellH_cast_tendsto d)

theorem logCellH_lower_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y in atTop, nu d Y / 4 ≤ logCellH d Y := by
  filter_upwards [lambda_le_cellH_sq_eventually d, (cellH_tendsto d).eventually_gt_atTop 0,
    (nu_tendsto d).eventually_ge_atTop (2 * log (8 : ℝ))] with Y hmass hH hν
  have hh : (0 : ℝ) < cellH d Y := Nat.cast_pos.mpr hH
  have hl := log_le_log (d.activeScale_pos (Y : ℝ)) hmass
  rw [log_mul (by norm_num : (8 : ℝ) ≠ 0) (pow_pos hh 2).ne', log_pow] at hl
  change nu d Y ≤ log (8 : ℝ) + 2 * logCellH d Y at hl
  linarith

theorem logCellH_upper_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y in atTop, logCellH d Y ≤ nu d Y := by
  filter_upwards [mu_bounds_eventually d, (cellH_tendsto d).eventually_gt_atTop 0]
    with Y hmu hH
  have hh : (0 : ℝ) < cellH d Y := Nat.cast_pos.mpr hH
  have hbound : (cellH d Y : ℝ)^2 ≤ lambda d Y :=
    (poissonCellHeight_sq_le (mu_nonneg d Y)).trans hmu.2
  have hl := log_le_log (pow_pos hh 2) hbound
  rw [log_pow] at hl
  change 2 * logCellH d Y ≤ nu d Y at hl
  have hn := activeNu_pos d (Y : ℝ)
  linarith

theorem vbar_lt_mu_eventually (d : LambertDigits.Normality.Divergence.MStarDataDiv a) :
    ∀ᶠ Y in atTop, (vbar d Y : ℝ) < mu d Y := by
  have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (lambda_tendsto d)
  filter_upwards [vbar_le_six_nu_eventually d, mu_bounds_eventually d,
    hl.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 12)] with Y hv hmu hlog
  have h := (div_lt_iff₀ (d.activeScale_pos (Y : ℝ))).mp hlog
  change nu d Y < 1 / 12 * lambda d Y at h
  linarith [hmu.1]

end LambertDigits.Rates.Arithmetic
