import LambertDigits.Foundations.Canonical.PrimeInputs.LargeHeightRates
import LambertDigits.Primes.ShortSums.Parameter

/-!
# A narrower contour width independent of Khale's constants

The choice 17/24 lies strictly between 2/3 and 3/4. The rates here are
unconditional real statements; they assert no zero-freeness.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Primes.ShortSums

theorem width_pos {X : ℝ} (hX : 1 < X) : 0 < width X := by
  have hL := Real.log_pos hX
  unfold width
  positivity

theorem width_le_half {X : ℝ} (hL : 1 ≤ Real.log X) : width X ≤ 1 / 2 := by
  have hp := Real.rpow_le_one_of_one_le_of_nonpos hL
    (show -(17 / 24 : ℝ) ≤ 0 by norm_num)
  unfold width
  linarith

theorem inv_width_le {X : ℝ} (hL : 1 ≤ Real.log X) :
    1 / width X ≤ 1000 * Real.log X := by
  have hL0 : 0 < Real.log X := lt_of_lt_of_le zero_lt_one hL
  have hp : (Real.log X) ^ (17 / 24 : ℝ) ≤ Real.log X :=
    Real.rpow_le_self_of_one_le hL (by norm_num)
  have heq : 1 / width X = 1000 * (Real.log X) ^ (17 / 24 : ℝ) := by
    rw [width, Real.rpow_neg hL0.le]
    simp [one_div, mul_inv_rev, mul_comm]
  rw [heq]
  linarith

/-- The damping exponent is exactly a positive power of log X. -/
theorem left_damping_eq {X : ℝ} (hX : 1 < X) :
    (width X / 8) * Real.log (LambertDigits.PrimeInputs.blockLowerBound X) =
      (1 / 8000 : ℝ) * (Real.log X) ^ (1 / 24 : ℝ) := by
  have hL := Real.log_pos hX
  rw [width, LambertDigits.PrimeInputs.blockLowerBound, Real.log_exp]
  calc
    _ = (1 / 8000 : ℝ) *
        ((Real.log X) ^ (-(17 / 24 : ℝ)) * (Real.log X) ^ (3 / 4 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hL]; norm_num

theorem left_rate_tendsto_zero (r C : ℝ) :
    Tendsto (fun X : ℝ => C * (Real.log X) ^ r *
      Real.exp (-(width X / 8) * Real.log (LambertDigits.PrimeInputs.blockLowerBound X)))
      atTop (𝓝 0) := by
  have hlim := (LambertDigits.PrimeInputs.log_rpow_mul_exp_neg_rpow_tendsto
    r (1 / 8000) (1 / 24) (by norm_num) (by norm_num)).const_mul C
  apply (show Tendsto (fun X : ℝ => C * ((Real.log X) ^ r *
    Real.exp (-(1 / 8000 : ℝ) * (Real.log X) ^ (1 / 24 : ℝ))))
    atTop (𝓝 0) by simpa using hlim).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  have hd := left_damping_eq hX
  have he : -(width X / 8) * Real.log (LambertDigits.PrimeInputs.blockLowerBound X) =
      -(1 / 8000 : ℝ) * (Real.log X) ^ (1 / 24 : ℝ) := by linarith
  rw [he, mul_assoc]

/-- Every fixed positive VK constant is absorbed by the exponent
loss. This theorem is purely a comparison of real widths. -/
theorem eventually_width_le_korobov (c : ℝ) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, width X ≤ c / LambertDigits.PrimeInputs.korobovFactor X := by
  have hrate : Tendsto (fun X : ℝ =>
      (1 / 1000 : ℝ) * (Real.log X) ^ (-(1 / 48 : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 48 by norm_num)).comp
        Real.tendsto_log_atTop).const_mul (1 / 1000 : ℝ)
  filter_upwards [eventually_gt_atTop (1 : ℝ), LambertDigits.PrimeInputs.lambda_tendsto.eventually_gt_atTop 0,
    LambertDigits.PrimeInputs.eventually_lambda_le_log_rpow (show (0 : ℝ) < 1 / 16 by norm_num),
    hrate.eventually_lt_const hc] with X hX hl hsmall hrateX
  have hL := Real.log_pos hX
  have hk : 0 < LambertDigits.PrimeInputs.korobovFactor X := by
    unfold LambertDigits.PrimeInputs.korobovFactor
    positivity
  have hroot : (LambertDigits.Collision.lambda X) ^ (1 / 3 : ℝ) ≤
      (Real.log X) ^ (1 / 48 : ℝ) := by
    calc
      _ ≤ ((Real.log X) ^ (1 / 16 : ℝ)) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow hl.le hsmall (by norm_num)
      _ = _ := by rw [← Real.rpow_mul hL.le]; norm_num
  apply (le_div_iff₀ hk).mpr
  calc
    width X * LambertDigits.PrimeInputs.korobovFactor X = (1 / 1000 : ℝ) *
        (Real.log X) ^ (-(1 / 24 : ℝ)) * (LambertDigits.Collision.lambda X) ^ (1 / 3 : ℝ) := by
      unfold width LambertDigits.PrimeInputs.korobovFactor
      rw [← mul_assoc, mul_assoc (1 / 1000 : ℝ), ← Real.rpow_add hL]
      norm_num
    _ ≤ (1 / 1000 : ℝ) * (Real.log X) ^ (-(1 / 24 : ℝ)) *
        (Real.log X) ^ (1 / 48 : ℝ) := by gcongr
    _ = (1 / 1000 : ℝ) * (Real.log X) ^ (-(1 / 48 : ℝ)) := by
      rw [mul_assoc, ← Real.rpow_add hL]
      norm_num
    _ ≤ c := hrateX.le

#print axioms width_pos
#print axioms left_damping_eq
#print axioms left_rate_tendsto_zero
#print axioms eventually_width_le_korobov

end LambertDigits.Primes.ShortSums
