import LambertDigits.Foundations.Canonical.PrimeInputs.LargeHeightRectangle
import LambertDigits.PrimeInputs.PrimeMertens
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Real decay rates for the large-height contour

All thresholds are absolute thresholds for the outer parameter X.
The statements contain no new number-theoretic assumption.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.PrimeInputs

/-- Common initial threshold for the quantitative zero-free contour. -/
theorem eventually_large_height_basis :
    ∀ᶠ X : ℝ in atTop, 10 ≤ X ∧ 2 ≤ LambertDigits.Collision.lambda X ∧
      (3 : ℝ) ≤ modulusBound X ∧ 1 ≤ Real.log X := by
  filter_upwards [eventually_ge_atTop (10 : ℝ), lambda_tendsto.eventually_ge_atTop 2,
    modulus_bound_tendsto.eventually_ge_atTop 3,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hX hl hQ hL
  exact ⟨hX, hl, hQ, hL⟩

/-- The inverse zero-free radius grows at most linearly in log X. -/
theorem inv_large_height_width_le {X : ℝ} (hX : 1 < X)
    (hl : 0 < LambertDigits.Collision.lambda X) :
    1 / largeHeightWidth X ≤ 1000 * Real.log X := by
  have hL : 0 < Real.log X := Real.log_pos hX
  have hlL : LambertDigits.Collision.lambda X ≤ Real.log X := Real.log_le_self hL.le
  have hpow := Real.rpow_le_rpow hl.le hlL (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hfactor : korobovFactor X ≤ Real.log X := by
    calc
      _ ≤ (Real.log X) ^ (2 / 3 : ℝ) * (Real.log X) ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hL.le _)
      _ = _ := by rw [← Real.rpow_add hL]; norm_num
  simp only [largeHeightWidth, one_div, inv_inv]
  exact mul_le_mul_of_nonneg_left hfactor (by norm_num)

/-- λ is eventually below any fixed positive power of log X. -/
theorem eventually_lambda_le_log_rpow {r : ℝ} (hr : 0 < r) :
    ∀ᶠ X : ℝ in atTop, LambertDigits.Collision.lambda X ≤ (Real.log X) ^ r := by
  have hsmall := (isLittleO_log_rpow_atTop hr).bound zero_lt_one
  filter_upwards [Real.tendsto_log_atTop.eventually hsmall,
    lambda_tendsto.eventually_ge_atTop 0,
    Real.tendsto_log_atTop.eventually_ge_atTop 0] with X hh hl hL
  have hh' : |LambertDigits.Collision.lambda X| ≤ (Real.log X) ^ r := by
    simpa only [Real.norm_eq_abs, one_mul, LambertDigits.Collision.lambda,
      abs_of_nonneg (Real.rpow_nonneg hL r)] using hh
  exact (le_abs_self _).trans hh'

/-- Quantitative lower bound for the damping on the left contour. -/
theorem large_height_left_damping_lower {X : ℝ} (hX : 1 < X)
    (hl : 0 < LambertDigits.Collision.lambda X)
    (hsmall : LambertDigits.Collision.lambda X ≤ (Real.log X) ^ (1 / 8 : ℝ)) :
    (1 / 8000 : ℝ) * (Real.log X) ^ (1 / 24 : ℝ) ≤
      (largeHeightWidth X / 8) * Real.log (blockLowerBound X) := by
  have hL : 0 < Real.log X := Real.log_pos hX
  have hLa : (Real.log X) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
  have hla : (LambertDigits.Collision.lambda X) ^ (1 / 3 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos hl _).ne'
  have hp : (Real.log X) ^ (3 / 4 : ℝ) =
      (Real.log X) ^ (2 / 3 : ℝ) * (Real.log X) ^ (1 / 12 : ℝ) := by
    rw [← Real.rpow_add hL]
    norm_num
  have heq : (largeHeightWidth X / 8) * Real.log (blockLowerBound X) =
      (Real.log X) ^ (1 / 12 : ℝ) /
        (8000 * (LambertDigits.Collision.lambda X) ^ (1 / 3 : ℝ)) := by
    rw [largeHeightWidth, korobovFactor, blockLowerBound, Real.log_exp, hp]
    field_simp
    ring
  have hroot : (LambertDigits.Collision.lambda X) ^ (1 / 3 : ℝ) ≤
      (Real.log X) ^ (1 / 24 : ℝ) := by
    calc
      _ ≤ ((Real.log X) ^ (1 / 8 : ℝ)) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow hl.le hsmall (by norm_num)
      _ = _ := by rw [← Real.rpow_mul hL.le]; norm_num
  rw [heq]
  apply (le_div_iff₀ (by positivity : 0 < 8000 * (LambertDigits.Collision.lambda X) ^ (1 / 3 : ℝ))).mpr
  calc
    _ = (Real.log X) ^ (1 / 24 : ℝ) * (LambertDigits.Collision.lambda X) ^ (1 / 3 : ℝ) := by ring
    _ ≤ (Real.log X) ^ (1 / 24 : ℝ) * (Real.log X) ^ (1 / 24 : ℝ) :=
      mul_le_mul_of_nonneg_left hroot (Real.rpow_nonneg hL.le _)
    _ = _ := by rw [← Real.rpow_add hL]; norm_num

/-- A stretched exponential in log X absorbs every fixed power of log X. -/
theorem log_rpow_mul_exp_neg_rpow_tendsto (r c s : ℝ) (hc : 0 < c) (hs : 0 < s) :
    Tendsto (fun X : ℝ => (Real.log X) ^ r *
      Real.exp (-c * (Real.log X) ^ s)) atTop (𝓝 0) := by
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (r / s) c hc).comp
    ((tendsto_rpow_atTop hs).comp Real.tendsto_log_atTop)
  apply hlim.congr'
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 0] with X hL
  dsimp only [Function.comp_def]
  rw [← Real.rpow_mul hL]
  have he : s * (r / s) = r := by field_simp
  rw [he]

/-- The left-contour Korobov damping beats any polynomial loss in log X. -/
theorem korobovLeft_rate_tendsto_zero (r C : ℝ) :
    Tendsto (fun X : ℝ => C * (Real.log X) ^ r *
      Real.exp (-(largeHeightWidth X / 8) * Real.log (blockLowerBound X)))
      atTop (𝓝 0) := by
  have hlim := log_rpow_mul_exp_neg_rpow_tendsto r (1 / 8000) (1 / 24)
    (by norm_num) (by norm_num)
  have hbase : Tendsto (fun X : ℝ => (Real.log X) ^ r *
      Real.exp (-(largeHeightWidth X / 8) * Real.log (blockLowerBound X)))
      atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
      exact mul_nonneg (Real.rpow_nonneg (Real.log_pos hX).le _) (Real.exp_pos _).le
    · filter_upwards [eventually_gt_atTop (1 : ℝ), lambda_tendsto.eventually_gt_atTop 0,
        eventually_lambda_le_log_rpow (by norm_num : (0 : ℝ) < 1 / 8)] with X hX hl hsmall
      have hbound := large_height_left_damping_lower hX hl hsmall
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Real.log_pos hX).le _)
      apply Real.exp_le_exp.mpr
      linarith
  simpa only [mul_zero, mul_assoc] using hbase.const_mul C

/-- Pure exponential decay after λ=log log X. -/
theorem exp_neg_mul_lambda_tendsto_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun X : ℝ => Real.exp (-c * LambertDigits.Collision.lambda X)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.rpow_zero, one_mul] using
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c hc).comp lambda_tendsto

/-- Rate of the two original-line tails at height T=4λ. -/
theorem mellinTail_rate_tendsto_zero (C : ℝ) :
    Tendsto (fun X : ℝ => C * (1 + Real.log X) *
      Real.exp (-4 * LambertDigits.Collision.lambda X)) atTop (𝓝 0) := by
  have hlim := (exp_neg_mul_lambda_tendsto_zero (c := 4) (by norm_num)).add
    (exp_neg_mul_lambda_tendsto_zero (c := 3) (by norm_num))
  have hbase : Tendsto (fun X : ℝ => (1 + Real.log X) *
      Real.exp (-4 * LambertDigits.Collision.lambda X)) atTop (𝓝 0) := by
    apply (show Tendsto (fun X : ℝ => Real.exp (-4 * LambertDigits.Collision.lambda X) +
      Real.exp (-3 * LambertDigits.Collision.lambda X)) atTop (𝓝 0) by simpa using hlim).congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    have hL : Real.log X = Real.exp (LambertDigits.Collision.lambda X) :=
      (Real.exp_log (Real.log_pos hX)).symm
    rw [add_mul, one_mul, hL, ← Real.exp_add]
    congr 1
    congr 1
    ring
  simpa only [mul_zero, mul_assoc] using hbase.const_mul C

theorem eventually_mellinTail_rate_le_one (C : ℝ) :
    ∀ᶠ X : ℝ in atTop, C * (1 + Real.log X) *
      Real.exp (-4 * LambertDigits.Collision.lambda X) ≤ 1 :=
  ((mellinTail_rate_tendsto_zero C).eventually_lt_const zero_lt_one).mono fun _ h => h.le

/-- Horizontal contours: the Gamma exponential beats the log X factor
and the fixed quadratic height loss. -/
theorem horizontal_rate_tendsto_zero (C : ℝ) :
    Tendsto (fun X : ℝ => C * Real.log X * (1 + 4 * LambertDigits.Collision.lambda X) ^ (2 : ℕ) *
      Real.exp (-2 * Real.pi * LambertDigits.Collision.lambda X)) atTop (𝓝 0) := by
  have hc : 0 < 2 * Real.pi - 1 := by linarith [Real.pi_gt_three]
  have hlim : Tendsto (fun X : ℝ => 25 * ((LambertDigits.Collision.lambda X) ^ (2 : ℕ) *
      Real.exp (-(2 * Real.pi - 1) * LambertDigits.Collision.lambda X))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_ofNat, mul_zero] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (2 * Real.pi - 1) hc).comp
        lambda_tendsto).const_mul 25
  have hbase : Tendsto (fun X : ℝ => Real.log X *
      (1 + 4 * LambertDigits.Collision.lambda X) ^ (2 : ℕ) *
      Real.exp (-2 * Real.pi * LambertDigits.Collision.lambda X)) atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
      have hlog := (Real.log_pos hX).le
      positivity
    · filter_upwards [eventually_gt_atTop (1 : ℝ), lambda_tendsto.eventually_ge_atTop 1]
        with X hX hl
      have hL : Real.log X = Real.exp (LambertDigits.Collision.lambda X) :=
        (Real.exp_log (Real.log_pos hX)).symm
      have hp : (1 + 4 * LambertDigits.Collision.lambda X) ^ (2 : ℕ) ≤
          25 * (LambertDigits.Collision.lambda X) ^ (2 : ℕ) := by nlinarith
      have hexp : Real.exp (LambertDigits.Collision.lambda X) *
          Real.exp (-2 * Real.pi * LambertDigits.Collision.lambda X) =
          Real.exp (-(2 * Real.pi - 1) * LambertDigits.Collision.lambda X) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hL]
      calc
        _ = (1 + 4 * LambertDigits.Collision.lambda X) ^ (2 : ℕ) *
            (Real.exp (LambertDigits.Collision.lambda X) *
              Real.exp (-2 * Real.pi * LambertDigits.Collision.lambda X)) := by ring
        _ ≤ (25 * (LambertDigits.Collision.lambda X) ^ (2 : ℕ)) *
            Real.exp (-(2 * Real.pi - 1) * LambertDigits.Collision.lambda X) := by
          rw [hexp]
          exact mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
        _ = _ := by ring
  simpa only [mul_zero, mul_assoc] using hbase.const_mul C

#print axioms inv_large_height_width_le
#print axioms korobovLeft_rate_tendsto_zero
#print axioms mellinTail_rate_tendsto_zero
#print axioms horizontal_rate_tendsto_zero

end LambertDigits.PrimeInputs
