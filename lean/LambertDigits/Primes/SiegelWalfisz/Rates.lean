import LambertDigits.Primes.SiegelWalfisz.Foundations
import LambertDigits.PrimeInputs.PrimeMertens
import LambertDigits.PrimeInputs.MeanParameter

/-! No number-theoretic assumption occurs in these statements.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Primes.SiegelWalfisz

def smallRate (C X : ℝ) : ℝ :=
  C * (LambertDigits.PrimeInputs.modulusBound X * (10 * LambertDigits.Collision.lambda X + 2)) ^ (7 : ℕ) /
    Real.log (LambertDigits.PrimeInputs.blockLowerBound X)

def meanRate (C X : ℝ) : ℝ :=
  C * (10 * LambertDigits.Collision.lambda X + 2) ^ (5 : ℕ) /
    Real.log (LambertDigits.PrimeInputs.meanLowerBound X)

/-- Every fixed natural power of λ is absorbed by exp(-cλ). -/
theorem poly_exp_lambda_tendsto_zero (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun X : ℝ => (10 * LambertDigits.Collision.lambda X + 2) ^ n *
      Real.exp (-c * LambertDigits.Collision.lambda X)) atTop (𝓝 0) := by
  have hbase : Tendsto (fun X : ℝ => LambertDigits.Collision.lambda X ^ n *
      Real.exp (-c * LambertDigits.Collision.lambda X)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) c hc).comp
        LambertDigits.PrimeInputs.lambda_tendsto
  have hmajor : Tendsto (fun X : ℝ => (12 : ℝ) ^ n *
      (LambertDigits.Collision.lambda X ^ n * Real.exp (-c * LambertDigits.Collision.lambda X)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hbase.const_mul ((12 : ℝ) ^ n)
  apply squeeze_zero' ?_ ?_ hmajor
  · filter_upwards [LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop 1] with X hX
    positivity
  · filter_upwards [LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop 1] with X hX
    have hpoly : (10 * LambertDigits.Collision.lambda X + 2) ^ n ≤
        (12 * LambertDigits.Collision.lambda X) ^ n :=
      pow_le_pow_left₀ (by linarith) (by linarith) n
    calc
      _ ≤ (12 * LambertDigits.Collision.lambda X) ^ n *
          Real.exp (-c * LambertDigits.Collision.lambda X) :=
        mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ = _ := by rw [mul_pow]; ring

/-- The exact exponent difference is 347/500, not merely a positive margin. -/
theorem small_rate_eq {X : ℝ} (hX : 1 < X) (C : ℝ) :
    smallRate C X = C * (10 * LambertDigits.Collision.lambda X + 2) ^ (7 : ℕ) *
      Real.exp (-(347 / 500 : ℝ) * LambertDigits.Collision.lambda X) := by
  have hratio :
      Real.exp ((1 / 125 : ℝ) * LambertDigits.Collision.lambda X) ^ (7 : ℕ) /
        Real.exp ((3 / 4 : ℝ) * LambertDigits.Collision.lambda X) =
      Real.exp (-(347 / 500 : ℝ) * LambertDigits.Collision.lambda X) := by
    rw [← Real.exp_nat_mul, ← Real.exp_sub]
    congr 1
    ring
  unfold smallRate LambertDigits.PrimeInputs.modulusBound LambertDigits.PrimeInputs.blockLowerBound
  rw [Real.log_exp,
    LambertDigits.PrimeInputs.log_rpow_eq_exp_lambda hX,
    LambertDigits.PrimeInputs.log_rpow_eq_exp_lambda hX]
  calc
    _ = C * (10 * LambertDigits.Collision.lambda X + 2) ^ (7 : ℕ) *
        (Real.exp ((1 / 125 : ℝ) * LambertDigits.Collision.lambda X) ^ (7 : ℕ) /
          Real.exp ((3 / 4 : ℝ) * LambertDigits.Collision.lambda X)) := by ring
    _ = _ := by rw [hratio]

theorem small_rate_tendsto_zero (C : ℝ) :
    Tendsto (smallRate C) atTop (𝓝 0) := by
  have hlim := (poly_exp_lambda_tendsto_zero 7
    (by norm_num : (0 : ℝ) < 347 / 500)).const_mul C
  have hlim' : Tendsto (fun X : ℝ => C * (10 * LambertDigits.Collision.lambda X + 2) ^ (7 : ℕ) *
      Real.exp (-(347 / 500 : ℝ) * LambertDigits.Collision.lambda X)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_assoc] using hlim
  apply hlim'.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  exact (small_rate_eq hX C).symm

theorem eventually_small_rate_le_one (C : ℝ) :
    ∀ᶠ X : ℝ in atTop, smallRate C X ≤ 1 :=
  ((small_rate_tendsto_zero C).eventually_lt_const zero_lt_one).mono fun _ h => h.le

theorem mean_rate_eq {X : ℝ} (hX : 1 < X) (C : ℝ) :
    meanRate C X = C * (10 * LambertDigits.Collision.lambda X + 2) ^ (5 : ℕ) *
      Real.exp (-(1 / 2 : ℝ) * LambertDigits.Collision.lambda X) := by
  unfold meanRate
  rw [LambertDigits.PrimeInputs.log_mean_lower_bound, LambertDigits.PrimeInputs.log_rpow_eq_exp_lambda hX,
    div_eq_mul_inv, ← Real.exp_neg]
  simp only [neg_mul]

theorem mean_rate_tendsto_zero (C : ℝ) :
    Tendsto (meanRate C) atTop (𝓝 0) := by
  have hlim := (poly_exp_lambda_tendsto_zero 5
    (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C
  have hlim' : Tendsto (fun X : ℝ => C * (10 * LambertDigits.Collision.lambda X + 2) ^ (5 : ℕ) *
      Real.exp (-(1 / 2 : ℝ) * LambertDigits.Collision.lambda X)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_assoc] using hlim
  apply hlim'.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  exact (mean_rate_eq hX C).symm

theorem eventually_mean_rate_le_one (C : ℝ) :
    ∀ᶠ X : ℝ in atTop, meanRate C X ≤ 1 :=
  ((mean_rate_tendsto_zero C).eventually_lt_const zero_lt_one).mono fun _ h => h.le

#print axioms poly_exp_lambda_tendsto_zero
#print axioms small_rate_eq
#print axioms small_rate_tendsto_zero
#print axioms eventually_small_rate_le_one
#print axioms mean_rate_eq
#print axioms mean_rate_tendsto_zero
#print axioms eventually_mean_rate_le_one

end LambertDigits.Primes.SiegelWalfisz
