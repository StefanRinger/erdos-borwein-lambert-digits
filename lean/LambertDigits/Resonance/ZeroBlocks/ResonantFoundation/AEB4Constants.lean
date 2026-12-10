import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.AErrorLimit
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ResonantConstants

/-!
# Connecting the actual A error formula to the EB(4), L=512 certificate

The relative sieve allowance is twice the fixed fundamental-lemma error;
the extra half absorbs the vanishing Euler/normalization discrepancy.
This is a separate stronger certificate with the same fixed constants.
-/

namespace LambertDigits.Digits.Foundation.Resonant.EB4

set_option exponentiation.threshold 4096

noncomputable def relativeSieveAllowance : ℝ := 2048 * Real.exp (-857088)

theorem relativeSieveAllowance_nonneg : 0 ≤ relativeSieveAllowance := by
  unfold relativeSieveAllowance
  positivity

theorem relativeSieveAllowance_le_one : relativeSieveAllowance ≤ 1 := by
  have he : Real.exp (-857088 : ℝ) ≤ Real.exp (-64) :=
    Real.exp_le_exp.mpr (by norm_num)
  have ht := exp_neg_nat_lt_two 64 (by norm_num)
  norm_num at ht
  unfold relativeSieveAllowance
  nlinarith

theorem actual_fixed_error_le :
    aFixedError 1536 2048 relativeSieveAllowance 768 32768 ((2 : ℝ) ^ (2 * 10) / 4) ≤
      2 * error2 + 2 * error3 + error4 := by
  have ht : Real.exp 1 * (768 : ℝ) / (2 * 1536) = Real.exp 1 / 4 := by ring
  have hε : relativeSieveAllowance * Real.exp 768 = 2 * error3 := by
    unfold relativeSieveAllowance error3
    rw [mul_assoc, ← Real.exp_add]
    norm_num
    ring
  have hp : (17 / 128 : ℝ) ^ 2048 ≤ (17 / 64 : ℝ) ^ 2048 :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) 2048
  have hm : (1 + relativeSieveAllowance) * (17 / 128 : ℝ) ^ 2048 ≤ error4 := by
    unfold error4
    apply mul_le_mul
    · linarith [relativeSieveAllowance_le_one]
    · exact hp
    · positivity
    · norm_num
  unfold aFixedError
  norm_num only [Nat.cast_ofNat, Nat.reduceMul] at ht ⊢
  rw [ht, hε]
  change 2 * error2 + 2 * error3 + _ ≤ _
  linarith

theorem errorSum_plus_taylor_and_sieve_lt :
    errorSum + error2 + error3 < (1 / 8 : ℝ) * Real.exp (-704) := by
  have hs : Real.exp 704 * (errorSum + error2 + error3) < (1 / 8 : ℝ) := by
    unfold errorSum
    nlinarith [error1_normalized, error2_normalized, error3_normalized,
      error4_normalized, error5_normalized, error6_normalized]
  have he : Real.exp 704 * Real.exp (-704) = 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos 704]

theorem eb4_512_actual_error_certificate :
    (3 : ℝ) / 4 ^ 512 <
      (32593 / 32768 : ℝ) * Real.exp (-(696 / (32593 / 32768))) -
        (errorSum + error2 + error3) := by
  have hd : (3 / 4 : ℝ) * Real.exp (-704) <
      (32593 / 32768 : ℝ) * Real.exp (-(696 / (32593 / 32768))) -
        (errorSum + error2 + error3) := by
    linarith [jensen_main_gt, errorSum_plus_taylor_and_sieve_lt]
  exact normal_frequency_gap.trans hd

theorem eb4_512_raw_budget_gap :
    (3 : ℝ) / 4 ^ 512 <
      (32593 / 32768 : ℝ) * Real.exp (-(696 / (32593 / 32768))) -
        Real.exp (-768) -
        aFixedError 1536 2048 relativeSieveAllowance 768 32768 ((2 : ℝ) ^ (2 * 10) / 4) -
        error5 - error6 := by
  have hc := eb4_512_actual_error_certificate
  unfold errorSum error1 at hc
  linarith [actual_fixed_error_le]

end LambertDigits.Digits.Foundation.Resonant.EB4
