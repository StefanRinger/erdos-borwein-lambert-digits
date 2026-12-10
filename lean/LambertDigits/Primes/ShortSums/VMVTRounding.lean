import LambertDigits.Primes.ShortSums.VMVTExponents

/-! An explicit uniform budget for rounding N/p+1. -/
noncomputable section
namespace LambertDigits.Primes.ShortSums

/-- The deliberately generous threshold controls all r≤10k at once. -/
theorem vmvt_threshold_sqrt {k : ℕ} {N : ℝ} (hk : 2 ≤ k)
    (hN : (k : ℝ) ^ (16 * k) ≤ N) : 320 * (k : ℝ) ^ (2 : ℕ) ≤ Real.sqrt N := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have h24 : (k : ℝ) ^ (24 : ℕ) ≤ N :=
    (pow_le_pow_right₀ hk1 (show 24 ≤ 16 * k by omega)).trans hN
  have hsq := Real.sqrt_le_sqrt h24
  have heq : (k : ℝ) ^ (24 : ℕ) = ((k : ℝ) ^ (12 : ℕ)) ^ (2 : ℕ) := by
    rw [← pow_mul]
  rw [heq, Real.sqrt_sq (by positivity)] at hsq
  have hk10 : (1024 : ℝ) ≤ (k : ℝ) ^ (10 : ℕ) := by
    calc
      _ = (2 : ℝ) ^ (10 : ℕ) := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hkR _
  apply le_trans ?_ hsq
  calc
    320 * (k : ℝ) ^ (2 : ℕ) ≤ 1024 * (k : ℝ) ^ (2 : ℕ) := by gcongr; norm_num
    _ ≤ (k : ℝ) ^ (10 : ℕ) * (k : ℝ) ^ (2 : ℕ) := by gcongr
    _ = _ := by rw [← pow_add]

/-- Rounding factor at a prime of size at most16N^(1/k) costs at most e. -/
theorem vmvt_rounding_le_exp {k r : ℕ} {N p : ℝ}
    (hk : 2 ≤ k) (hr : 1 ≤ r) (hrhi : r ≤ 10 * k)
    (hN : (k : ℝ) ^ (16 * k) ≤ N) (hp0 : 0 ≤ p)
    (hp : p ≤ 16 * N ^ (1 / (k : ℝ))) :
    (1 + p / N) ^ vmvtExponent k r ≤ Real.exp 1 := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hN1 : 1 ≤ N := (one_le_pow₀ hk1).trans hN
  have hN0 : 0 < N := by linarith
  have hrR : (r : ℝ) ≤ 10 * (k : ℝ) := by exact_mod_cast hrhi
  have he₁ := (vmvtExponent_bounds hk hr).1
  have he₂ := (vmvtExponent_bounds hk hr).2
  have he0 : 0 ≤ vmvtExponent k r :=
    (show (0 : ℝ) ≤ (r : ℝ) * (k : ℝ) by positivity).trans he₁
  have hehi : vmvtExponent k r ≤ 20 * (k : ℝ) ^ (2 : ℕ) := by nlinarith
  have hinv : 1 / (k : ℝ) ≤ (1 / 2 : ℝ) :=
    (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
  have hproot : p ≤ 16 * Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    exact hp.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN1 hinv) (by norm_num))
  have hroot := vmvt_threshold_sqrt hk hN
  have hproduct : vmvtExponent k r * p ≤ N := by
    calc
      _ ≤ (20 * (k : ℝ) ^ (2 : ℕ)) * (16 * Real.sqrt N) :=
        mul_le_mul hehi hproot hp0 (by positivity)
      _ = (320 * (k : ℝ) ^ (2 : ℕ)) * Real.sqrt N := by ring
      _ ≤ Real.sqrt N * Real.sqrt N := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg N)
      _ = N := Real.mul_self_sqrt hN0.le
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + p / N by positivity)
  rw [Real.rpow_def_of_pos (show 0 < 1 + p / N by positivity)]
  apply Real.exp_le_exp.mpr
  have hmul := mul_le_mul_of_nonneg_right hlog he0
  have hdiv : (vmvtExponent k r * p) / N ≤ 1 :=
    (div_le_iff₀ hN0).mpr (by simpa using hproduct)
  have heq : (1 + p / N - 1) * vmvtExponent k r = (vmvtExponent k r * p) / N := by ring
  rw [heq] at hmul
  exact hmul.trans hdiv

#print axioms vmvt_threshold_sqrt
#print axioms vmvt_rounding_le_exp
end LambertDigits.Primes.ShortSums
