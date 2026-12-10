import LambertDigits.NumberFields.Binary.Distance.Absorption
import LambertDigits.PrimeInputs.PrimeSmallHeight
import LambertDigits.Correlation.Logarithmic.PrimeDistanceHalf

/-! # The three literal prime-window scales

all thresholds are chosen before the frequency,
character, modulus and height. The small window loses only log lambda.
-/
noncomputable section
open Filter
open scoped Topology
namespace LambertDigits.NumberFields.Binary.Distance

/-- Exact logarithmic length of the long block. -/
theorem long_log_length {X : ℝ} (hX : 1 < X) :
    Real.log (Real.log X) - Real.log (Real.log (LambertDigits.PrimeInputs.blockLowerBound X)) =
      LambertDigits.Collision.lambda X / 4 := by
  rw [LambertDigits.PrimeInputs.blockLowerBound, LambertDigits.PrimeInputs.log_log_exp_log_rpow hX]
  unfold LambertDigits.Collision.lambda
  ring

/-- Exact logarithmic length of the medium principal block. -/
theorem medium_log_length {X : ℝ} (hX : 1 < X) :
    Real.log (Real.log (X ^ (2 : ℕ))) -
      Real.log (Real.log (LambertDigits.PrimeInputs.meanLowerBound X)) =
        LambertDigits.Collision.lambda X / 2 + Real.log 2 := by
  rw [LambertDigits.PrimeInputs.meanLowerBound, LambertDigits.PrimeInputs.log_log_exp_log_rpow hX, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.log_pos hX).ne']
  unfold LambertDigits.Collision.lambda
  ring

/-- Exact logarithmic length of the small principal block. -/
theorem small_log_length {X : ℝ} (hX : 1 < X) (hl : 0 < LambertDigits.Collision.lambda X) :
    Real.log (Real.log (LambertDigits.PrimeInputs.smallUpperBound X)) -
      Real.log (Real.log (LambertDigits.PrimeInputs.modulusBound X)) =
        LambertDigits.Collision.lambda X / 4 - Real.log (LambertDigits.Collision.lambda X) -
          Real.log (1 / 125 : ℝ) := by
  rw [LambertDigits.PrimeInputs.smallUpperBound, LambertDigits.PrimeInputs.log_log_exp_log_rpow hX,
    LambertDigits.PrimeInputs.modulusBound, Real.log_rpow (Real.log_pos hX)]
  change (1 / 4 : ℝ) * LambertDigits.Collision.lambda X -
      Real.log ((1 / 125 : ℝ) * LambertDigits.Collision.lambda X) = _
  rw [Real.log_mul (by norm_num : (1 / 125 : ℝ) ≠ 0) hl.ne']
  ring

/-- The relative loss of the small block is only logarithmic. -/
theorem eventually_small_log_length_lower :
    ∀ᶠ X : ℝ in atTop, LambertDigits.Collision.lambda X / 8 ≤
      Real.log (Real.log (LambertDigits.PrimeInputs.smallUpperBound X)) -
        Real.log (Real.log (LambertDigits.PrimeInputs.modulusBound X)) := by
  have hratio : Tendsto (fun X : ℝ =>
      Real.log (LambertDigits.Collision.lambda X) / LambertDigits.Collision.lambda X) atTop (𝓝 0) := by
    simpa only [LambertDigits.Arithmetic.Model.PaperParameter.nu, LambertDigits.Arithmetic.Model.PaperParameter.lambda,
      LambertDigits.Collision.lambda] using LambertDigits.Arithmetic.Model.PaperParameter.nu_div_lambda_tendsto
  filter_upwards [LambertDigits.PrimeInputs.lambda_tendsto.eventually_gt_atTop 0,
    hratio.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
    eventually_gt_atTop (1 : ℝ)] with X hl hr hX
  rw [small_log_length hX hl]
  have hlog : Real.log (1 / 125 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
  have hh := (div_le_iff₀ hl).mp hr
  linarith

/-- The existing arbitrary-prefactor perturbation lemma gives any
positive coefficient required by the finite phase-loss bound. -/
theorem eventually_small_phase_error_scaled (c : ℝ) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, (Real.log X) ^ (-1 / 4 : ℝ) ≤
      c * (LambertDigits.Collision.lambda X ^ (-1 / 4 : ℝ)) ^ (2 : ℕ) / 8 := by
  have hρ : 0 < Real.sqrt (c / 32) := Real.sqrt_pos.2 (by positivity)
  have h := LambertDigits.Correlation.Logarithmic.eventually_small_phase_error_factor hρ
  filter_upwards [h] with X hX
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ c / 32)] at hX
  convert hX using 1 <;> ring

/-- The quartic reciprocal gap is eventually in the unit interval. -/
theorem eventually_quarter_gap_le_one :
    ∀ᶠ X : ℝ in atTop, 0 ≤ LambertDigits.Collision.lambda X ^ (-1 / 4 : ℝ) ∧
      LambertDigits.Collision.lambda X ^ (-1 / 4 : ℝ) ≤ 1 := by
  filter_upwards [LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop 1] with X hX
  exact ⟨Real.rpow_nonneg (zero_le_one.trans hX) _,
    Real.rpow_le_one_of_one_le_of_nonpos hX (by norm_num)⟩

end LambertDigits.NumberFields.Binary.Distance
