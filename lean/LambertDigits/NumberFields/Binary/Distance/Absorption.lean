import LambertDigits.NumberFields.Binary.Distance.WindowEstimates
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Absorbing the fixed complex block errors

Both sides of the norm lower bound
are nonnegative before squaring. Constants are kept explicit.
-/
noncomputable section
open Filter
open scoped Topology
namespace LambertDigits.NumberFields.Binary.Distance

/-- The actual weighted Cauchy estimate yields the stated distance
constant after the bounded twist error is absorbed. -/
theorem block_distance_absorption {c δ L M D C N : ℝ}
    (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hL : 0 < L) (hD : 0 ≤ D)
    (hC : 0 ≤ C) (hN : 0 ≤ N)
    (hmass : M ≤ 2 * L) (hphase : c * δ * L / 2 ≤ N)
    (htwist : C ≤ c * δ * L / 4)
    (hgeometry : N ^ 2 ≤ 4 * M * D + 2 * C ^ 2) :
    (c ^ 2 / 64) * δ ^ 2 * L ≤ D := by
  have hv : 0 ≤ c * δ * L := mul_nonneg (mul_nonneg hc hδ) hL.le
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ c * δ * L / 2) hphase 2
  have ht := pow_le_pow_left₀ hC htwist 2
  have hm := mul_le_mul_of_nonneg_right hmass hD
  have hnum : (c * δ * L) ^ 2 ≤ 64 * L * D := by nlinarith
  have hscaled : ((c ^ 2 / 64) * δ ^ 2 * L) * L ≤ D * L := by nlinarith
  exact (mul_le_mul_iff_left₀ hL).mp (by simpa only [mul_comm] using hscaled)

/-- A uniform complex approximation preserves a positive phase lower bound. -/
theorem norm_lower_of_error {z P : ℂ} {c δ L E : ℝ}
    (hL : 0 ≤ L) (hphase : c * δ ≤ ‖P‖)
    (herror : ‖z - (L : ℂ) * P‖ ≤ E)
    (hE : E ≤ c * δ * L / 2) : c * δ * L / 2 ≤ ‖z‖ := by
  have hrev : ‖(L : ℂ) * P‖ ≤ ‖z‖ + ‖z - (L : ℂ) * P‖ := by
    have h := norm_add_le z (((L : ℂ) * P) - z)
    rw [add_sub_cancel, norm_sub_rev] at h
    exact h
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL] at hrev
  have hm := mul_le_mul_of_nonneg_left hphase hL
  nlinarith

/-- A fixed positive multiple of `lambda^(3/4)` tends to infinity;
this is the actual quantity which absorbs every O(1) block error. -/
theorem quarter_gap_times_lambda_tendsto :
    Tendsto (fun X : ℝ => LambertDigits.Collision.lambda X ^ (-1 / 4 : ℝ) * LambertDigits.Collision.lambda X)
      atTop atTop := by
  have hl : Tendsto LambertDigits.Collision.lambda atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp hl
  apply h.congr'
  filter_upwards [hl.eventually_gt_atTop 0] with X hX
  change LambertDigits.Collision.lambda X ^ (3 / 4 : ℝ) = _
  calc
    _ = LambertDigits.Collision.lambda X ^ ((-1 / 4 : ℝ) + 1) := by norm_num
    _ = _ := by rw [Real.rpow_add hX, Real.rpow_one]

/-- Every fixed complex approximation and twist error is uniformly
absorbed on a block whose logarithmic length is at least `lambda/4`. -/
theorem eventually_quarter_gap_absorbs (c E C : ℝ) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, ∀ L : ℝ, LambertDigits.Collision.lambda X / 4 ≤ L →
      E ≤ c * LambertDigits.Collision.lambda X ^ (-1 / 4 : ℝ) * L / 2 ∧
      C ≤ c * LambertDigits.Collision.lambda X ^ (-1 / 4 : ℝ) * L / 4 := by
  have hscale : Tendsto (fun X : ℝ =>
      (c / 16) * (LambertDigits.Collision.lambda X ^ (-1 / 4 : ℝ) * LambertDigits.Collision.lambda X))
      atTop atTop := quarter_gap_times_lambda_tendsto.const_mul_atTop (by positivity)
  filter_upwards [hscale.eventually_ge_atTop (max E C),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (0 : ℝ)]
    with X hscale hl L hL
  change 0 ≤ LambertDigits.Collision.lambda X at hl
  have hd : 0 ≤ LambertDigits.Collision.lambda X ^ (-1 / 4 : ℝ) := Real.rpow_nonneg hl _
  have he : E ≤ c / 16 * (LambertDigits.Collision.lambda X ^ (-1 / 4 : ℝ) * LambertDigits.Collision.lambda X) :=
    (le_max_left _ _).trans hscale
  have hC : C ≤ c / 16 * (LambertDigits.Collision.lambda X ^ (-1 / 4 : ℝ) * LambertDigits.Collision.lambda X) :=
    (le_max_right _ _).trans hscale
  have hm := mul_le_mul_of_nonneg_left hL (mul_nonneg hc.le hd)
  constructor <;> nlinarith [mul_nonneg (mul_nonneg hc.le hd) hl]

end LambertDigits.NumberFields.Binary.Distance
