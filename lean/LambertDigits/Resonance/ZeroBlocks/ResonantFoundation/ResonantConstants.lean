import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kernel-checked constants for the 512-zero EB(4) certificate

This module certifies all six fixed errors, including the overflow and core
Rankin errors, by real inequalities and exact rational arithmetic.  It does
not assume a sieve conclusion or claim the analytic theorem by itself.
-/

namespace LambertDigits.Digits.Foundation.Resonant.EB4

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem exp_one_lt_87_32 : Real.exp 1 < (87 / 32 : ℝ) := by
  linarith [Real.exp_one_lt_d9]

theorem log_two_bounds : (69 / 100 : ℝ) < Real.log 2 ∧ Real.log 2 < 7 / 10 := by
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem log_three_bounds : (1 : ℝ) < Real.log 3 ∧ Real.log 3 < 11 / 10 := by
  constructor <;> linarith [Real.log_three_gt_d9, Real.log_three_lt_d9]

theorem log_four_gt : (69 / 50 : ℝ) < Real.log 4 := by
  rw [Real.log_four_eq]
  linarith [log_two_bounds.1]

theorem log_u_upper : Real.log (1769472 : ℝ) + 1 < 31 / 2 := by
  have hu : (1769472 : ℝ) = 3 ^ 3 * 2 ^ 16 := by norm_num
  rw [hu, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  norm_num
  linarith [log_two_bounds.2, log_three_bounds.2]

theorem log_core_lower : (5 : ℝ) < Real.log 192 := by
  have hc : (192 : ℝ) = 3 * 2 ^ 6 := by norm_num
  rw [hc, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  norm_num
  linarith [log_two_bounds.1, log_three_bounds.1]

theorem exp_neg_nat_lt_two (n : ℕ) (hn : 0 < n) :
    Real.exp (-(n : ℝ)) < 1 / (2 : ℝ) ^ n := by
  have he : Real.exp (n : ℝ) = Real.exp 1 ^ n := by
    simpa only [mul_one] using Real.exp_nat_mul 1 n
  rw [Real.exp_neg, he, ← one_div]
  apply one_div_lt_one_div_of_lt (by positivity)
  exact pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (Nat.ne_of_gt hn)

noncomputable def error1 : ℝ := Real.exp (-768)
noncomputable def error2 : ℝ := (Real.exp 1 / 4) ^ 3072
noncomputable def error3 : ℝ := 1024 * Real.exp (-856320)
noncomputable def error4 : ℝ := 3 * (17 / 64 : ℝ) ^ 2048
noncomputable def error5 : ℝ :=
  ((15 / 2 : ℝ) * 524 + 18 / 4 ^ 10) *
    (Real.exp 1 * (Real.log 1769472 + 1) / 344) ^ 345
noncomputable def error6 : ℝ :=
  ((15 / 2 : ℝ) * 696 + 18 / 4 ^ 10) *
    Real.exp (-192 * (Real.log 192 - 11 / 10))

theorem error1_normalized : Real.exp 704 * error1 < (1 / 64 : ℝ) := by
  unfold error1
  rw [← Real.exp_add]
  norm_num
  have h := exp_neg_nat_lt_two 64 (by norm_num)
  norm_num at h
  linarith

theorem error2_normalized : Real.exp 704 * error2 < (1 / 64 : ℝ) := by
  have hq : Real.exp 1 / 4 = Real.exp (1 - Real.log 4) := by
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
  unfold error2
  rw [hq, ← Real.exp_nat_mul, ← Real.exp_add]
  have hb : 704 + (3072 : ℝ) * (1 - Real.log 4) < -64 := by
    linarith [log_four_gt]
  have he := Real.exp_lt_exp.mpr hb
  have ht := exp_neg_nat_lt_two 64 (by norm_num)
  norm_num at ht
  linarith

theorem error3_normalized : Real.exp 704 * error3 < (1 / 64 : ℝ) := by
  unfold error3
  have heq : Real.exp 704 * (1024 * Real.exp (-856320)) =
      1024 * Real.exp (-855616) := by
    rw [mul_left_comm, ← Real.exp_add]
    norm_num
  rw [heq]
  have hle : Real.exp (-855616 : ℝ) ≤ Real.exp (-64) :=
    Real.exp_le_exp.mpr (by norm_num)
  have ht := exp_neg_nat_lt_two 64 (by norm_num)
  norm_num at ht
  nlinarith

theorem error4_normalized : Real.exp 704 * error4 < (1 / 64 : ℝ) := by
  have hsmall : (17 / 64 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    apply (le_div_iff₀ (Real.exp_pos 1)).mpr
    have h := Real.exp_one_lt_three
    linarith
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 17 / 64) hsmall 2048
  have heq : Real.exp 704 * (3 * Real.exp (-1) ^ 2048) =
      3 * Real.exp (-1344) := by
    rw [mul_left_comm, ← Real.exp_nat_mul, ← Real.exp_add]
    norm_num
  have hmain : Real.exp 704 * error4 ≤ 3 * Real.exp (-1344) := by
    rw [← heq]
    unfold error4
    gcongr
  have hle : Real.exp (-1344 : ℝ) ≤ Real.exp (-64) :=
    Real.exp_le_exp.mpr (by norm_num)
  have ht := exp_neg_nat_lt_two 64 (by norm_num)
  norm_num at ht
  nlinarith

theorem overflow_exponent_rearrangement (x : ℝ) :
    Real.exp 704 * (Real.exp 1 * x) ^ 345 =
      Real.exp 14 * (Real.exp 1 ^ 3 * x) ^ 345 := by
  rw [mul_pow, mul_pow, ← pow_mul]
  have h1 : Real.exp 1 ^ 345 = Real.exp 345 := by
    simpa only [Nat.cast_ofNat, mul_one] using (Real.exp_nat_mul 1 345).symm
  have h2 : Real.exp 1 ^ (3 * 345) = Real.exp 1035 := by
    simpa only [Nat.cast_ofNat, mul_one] using (Real.exp_nat_mul 1 1035).symm
  rw [h1, h2, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  norm_num

theorem overflow_base_lt :
    Real.exp 1 ^ 3 * ((Real.log 1769472 + 1) / 344) < (10 / 11 : ℝ) := by
  have hlog : 0 ≤ Real.log (1769472 : ℝ) + 1 := by
    have h := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 1769472)
    linarith
  calc
    _ ≤ (87 / 32 : ℝ) ^ 3 * ((31 / 2) / 344) := by
      apply mul_le_mul
      · exact pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_lt_87_32.le 3
      · exact div_le_div_of_nonneg_right log_u_upper.le (by norm_num)
      · positivity
      · positivity
    _ < 10 / 11 := by norm_num

theorem error5_normalized : Real.exp 704 * error5 < (1 / 64 : ℝ) := by
  let A : ℝ := (Real.log 1769472 + 1) / 344
  let C : ℝ := (15 / 2 : ℝ) * 524 + 18 / 4 ^ 10
  have hA : 0 ≤ A := by
    dsimp [A]
    have h := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 1769472)
    positivity
  have hC : 0 ≤ C := by norm_num [C]
  have hCbound : C ≤ 4096 := by norm_num [C]
  have hbase : Real.exp 1 ^ 3 * A ≤ 10 / 11 := overflow_base_lt.le
  have hpow : (Real.exp 1 ^ 3 * A) ^ 345 ≤ (1 / 2 : ℝ) ^ 43 := by
    have h8 : (10 / 11 : ℝ) ^ 8 ≤ 1 / 2 := by norm_num
    have h43 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (10 / 11 : ℝ) ^ 8) h8 43
    calc
      _ ≤ (10 / 11 : ℝ) ^ 345 := pow_le_pow_left₀ (by positivity) hbase 345
      _ = ((10 / 11 : ℝ) ^ 8) ^ 43 * (10 / 11) := by
        rw [← pow_mul, ← pow_succ]
      _ ≤ (1 / 2 : ℝ) ^ 43 * 1 :=
        mul_le_mul h43 (by norm_num) (by norm_num) (by positivity)
      _ = (1 / 2 : ℝ) ^ 43 := mul_one _
  have he14 : Real.exp (14 : ℝ) ≤ (3 : ℝ) ^ 14 := by
    have he : Real.exp (14 : ℝ) = Real.exp 1 ^ 14 := by
      simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 14
    rw [he]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 14
  have heq : Real.exp 704 * error5 = C * Real.exp 14 * (Real.exp 1 ^ 3 * A) ^ 345 := by
    change Real.exp 704 * (C * (Real.exp 1 * (Real.log 1769472 + 1) / 344) ^ 345) = _
    have hr : Real.exp 1 * (Real.log 1769472 + 1) / 344 = Real.exp 1 * A := by
      dsimp [A]
      ring
    rw [hr, mul_left_comm, overflow_exponent_rearrangement]
    exact (mul_assoc _ _ _).symm
  rw [heq]
  calc
    C * Real.exp 14 * (Real.exp 1 ^ 3 * A) ^ 345 ≤
        (4096 : ℝ) * 3 ^ 14 * (1 / 2) ^ 43 := by
      apply mul_le_mul
      · exact mul_le_mul hCbound he14 (Real.exp_pos _).le (by norm_num)
      · exact hpow
      · positivity
      · positivity
    _ < 1 / 64 := by norm_num

theorem error6_normalized : Real.exp 704 * error6 < (1 / 64 : ℝ) := by
  let C : ℝ := (15 / 2 : ℝ) * 696 + 18 / 4 ^ 10
  have hC : 0 ≤ C := by norm_num [C]
  have hCbound : C ≤ 5221 := by norm_num [C]
  have heq : Real.exp 704 * error6 = C * Real.exp (704 - 192 * (Real.log 192 - 11 / 10)) := by
    change Real.exp 704 * (C * Real.exp (-192 * (Real.log 192 - 11 / 10))) = _
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  rw [heq]
  have he : Real.exp (704 - 192 * (Real.log 192 - 11 / 10)) ≤ Real.exp (-44) := by
    apply Real.exp_le_exp.mpr
    linarith [log_core_lower]
  have ht := exp_neg_nat_lt_two 44 (by norm_num)
  have hmul : C * Real.exp (704 - 192 * (Real.log 192 - 11 / 10)) ≤
      5221 * Real.exp (-44) :=
    mul_le_mul hCbound he (Real.exp_pos _).le (by norm_num)
  norm_num at ht
  nlinarith

noncomputable def errorSum : ℝ := error1 + error2 + error3 + error4 + error5 + error6

theorem errorSum_lt : errorSum < (1 / 8 : ℝ) * Real.exp (-704) := by
  have hs : Real.exp 704 * errorSum < (1 / 8 : ℝ) := by
    unfold errorSum
    nlinarith [error1_normalized, error2_normalized, error3_normalized,
      error4_normalized, error5_normalized, error6_normalized]
  have he : Real.exp 704 * Real.exp (-704) = 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos 704]

theorem retained_mass_bounds :
    (7 / 8 : ℝ) < 32593 / 32768 ∧
      (696 : ℝ) / (32593 / 32768) < 704 := by norm_num

theorem jensen_main_gt :
    (7 / 8 : ℝ) * Real.exp (-704) <
      (32593 / 32768 : ℝ) * Real.exp (-(696 / (32593 / 32768))) := by
  apply mul_lt_mul
  · exact retained_mass_bounds.1
  · exact Real.exp_le_exp.mpr (by linarith [retained_mass_bounds.2])
  · exact Real.exp_pos _
  · norm_num

theorem density_certificate :
    (3 / 4 : ℝ) * Real.exp (-704) <
      (32593 / 32768 : ℝ) * Real.exp (-(696 / (32593 / 32768))) - errorSum := by
  linarith [jensen_main_gt, errorSum_lt]

theorem normal_frequency_gap :
    (3 : ℝ) / 4 ^ 512 < (3 / 4 : ℝ) * Real.exp (-704) := by
  have hl : (704 : ℝ) < 511 * Real.log 4 := by linarith [log_four_gt]
  have he : Real.exp 704 < (4 : ℝ) ^ 511 := by
    have h := Real.exp_lt_exp.mpr hl
    rw [show (511 : ℝ) = (511 : ℕ) by norm_num, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 4)] at h
    exact h
  have hi := one_div_lt_one_div_of_lt (Real.exp_pos 704) he
  rw [Real.exp_neg, ← one_div]
  norm_num [pow_succ] at hi ⊢
  linarith

theorem eb4_512_certificate :
    (3 : ℝ) / 4 ^ 512 <
      (32593 / 32768 : ℝ) * Real.exp (-(696 / (32593 / 32768))) - errorSum :=
  normal_frequency_gap.trans density_certificate

theorem errorSum_plus_error2_lt : errorSum + error2 < (1 / 8 : ℝ) * Real.exp (-704) := by
  have hs : Real.exp 704 * (errorSum + error2) < (1 / 8 : ℝ) := by
    unfold errorSum
    nlinarith [error1_normalized, error2_normalized, error3_normalized,
      error4_normalized, error5_normalized, error6_normalized]
  have he : Real.exp 704 * Real.exp (-704) = 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos 704]

/-- This extra-error version accommodates the two-sided geometric Taylor
remainder without changing the approved paper certificate. -/
theorem eb4_512_geometric_remainder_certificate :
    (3 : ℝ) / 4 ^ 512 <
      (32593 / 32768 : ℝ) * Real.exp (-(696 / (32593 / 32768))) -
        (errorSum + error2) := by
  have hd : (3 / 4 : ℝ) * Real.exp (-704) <
      (32593 / 32768 : ℝ) * Real.exp (-(696 / (32593 / 32768))) -
        (errorSum + error2) := by linarith [jensen_main_gt, errorSum_plus_error2_lt]
  exact normal_frequency_gap.trans hd

end LambertDigits.Digits.Foundation.Resonant.EB4
