import LambertDigits.Primes.ShortSums.ShortSumsPowers

/-!
# Uniform degree prefactor after the double-Hölder root

An arbitrary absolute Fourier constant `C₀≥1` is retained explicitly.
The proof uses only `log x≤x` and elementary polynomial inequalities.
-/

noncomputable section

namespace LambertDigits.Primes.ShortSums

/-- The logarithm of all degree constants fits into a uniform
exponential budget. A smaller real triangular exponent is also allowed. -/
theorem short_sums_prefactor_log_bound {x A C₀ H : ℝ}
    (hx : 5 ≤ x) (hA : 0 < A) (hC : 1 ≤ C₀) (hH : H ≤ x ^ (2 : ℕ)) :
    x * Real.log (100000 * C₀ * x ^ (5 : ℕ)) + H * Real.log 16 +
      (2 * A * x ^ (3 : ℕ)) * Real.log x ≤
        (200 * x ^ (4 : ℕ)) * (A + C₀ + 100) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hC0 : 0 < C₀ := by linarith
  have hlogx := Real.log_le_self hx0.le
  have hlogC := Real.log_le_self hC0.le
  have hlog100000 := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 100000)
  have hlog16 := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 16)
  have hlogbase : Real.log (100000 * C₀ * x ^ (5 : ℕ)) ≤ 100000 + C₀ + 5 * x := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) hC0.ne', Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith
  have hfirst := mul_le_mul_of_nonneg_left hlogbase hx0.le
  have hsecond : H * Real.log 16 ≤ 16 * x ^ (2 : ℕ) := by
    calc
      _ ≤ x ^ (2 : ℕ) * Real.log 16 :=
        mul_le_mul_of_nonneg_right hH (Real.log_nonneg (by norm_num))
      _ ≤ x ^ (2 : ℕ) * 16 := mul_le_mul_of_nonneg_left hlog16 (sq_nonneg x)
      _ = _ := mul_comm _ _
  have hthird : (2 * A * x ^ (3 : ℕ)) * Real.log x ≤ 2 * A * x ^ (4 : ℕ) := by
    calc
      _ ≤ (2 * A * x ^ (3 : ℕ)) * x :=
        mul_le_mul_of_nonneg_left hlogx (by positivity)
      _ = _ := by ring
  have hx3 : (125 : ℝ) ≤ x ^ (3 : ℕ) := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) hx 3
    norm_num at h
    exact h
  have hx4 : 125 * x ≤ x ^ (4 : ℕ) := by
    have h := mul_le_mul_of_nonneg_right hx3 hx0.le
    nlinarith only [h]
  have hx14 : x ≤ x ^ (4 : ℕ) := by nlinarith [hx4]
  have hx24 : x ^ (2 : ℕ) ≤ x ^ (4 : ℕ) := pow_le_pow_right₀ hx1 (by norm_num)
  have hCx : C₀ * x ≤ C₀ * x ^ (4 : ℕ) :=
    mul_le_mul_of_nonneg_left hx14 hC0.le
  have hsum :
      x * Real.log (100000 * C₀ * x ^ (5 : ℕ)) + H * Real.log 16 +
        (2 * A * x ^ (3 : ℕ)) * Real.log x ≤
          (821 + C₀ + 2 * A) * x ^ (4 : ℕ) := by
    nlinarith only [hfirst, hsecond, hthird, hx4, hx24, hCx]
  apply hsum.trans
  have hcoef : 821 + C₀ + 2 * A ≤ 200 * (A + C₀ + 100) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ x ^ (4 : ℕ))
  nlinarith only [hmul]

/-- Uniform double-Hölder root, initially with real degree parameters. -/
theorem short_sums_prefactor_real_le {x A C₀ H : ℝ}
    (hx : 5 ≤ x) (hA : 0 < A) (hC : 1 ≤ C₀) (hH : H ≤ x ^ (2 : ℕ)) :
    ((100000 * C₀ * x ^ (5 : ℕ)) ^ x * (16 : ℝ) ^ H *
      x ^ (2 * A * x ^ (3 : ℕ))) ^ (1 / (200 * x ^ (4 : ℕ))) ≤
        Real.exp (A + C₀ + 100) := by
  have hx0 : 0 < x := by linarith
  have hC0 : 0 < C₀ := by linarith
  have hbase : 0 < (100000 * C₀ * x ^ (5 : ℕ)) ^ x * (16 : ℝ) ^ H *
      x ^ (2 * A * x ^ (3 : ℕ)) := by positivity
  apply (Real.log_le_iff_le_exp (Real.rpow_pos_of_pos hbase _)).mp
  rw [Real.log_rpow hbase]
  have hlog : Real.log ((100000 * C₀ * x ^ (5 : ℕ)) ^ x * (16 : ℝ) ^ H *
      x ^ (2 * A * x ^ (3 : ℕ))) =
        x * Real.log (100000 * C₀ * x ^ (5 : ℕ)) + H * Real.log 16 +
          (2 * A * x ^ (3 : ℕ)) * Real.log x := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (by positivity), Real.log_rpow (by norm_num), Real.log_rpow hx0]
  rw [hlog]
  have h := mul_le_mul_of_nonneg_left (short_sums_prefactor_log_bound hx hA hC hH)
    (by positivity : 0 ≤ 1 / (200 * x ^ (4 : ℕ)))
  calc
    _ ≤ (1 / (200 * x ^ (4 : ℕ))) * ((200 * x ^ (4 : ℕ)) * (A + C₀ + 100)) := h
    _ = _ := by field_simp

#print axioms short_sums_prefactor_real_le

/-- Literal prefactor with natural-number degree and triangular exponents. -/
theorem short_sums_prefactor_le {k : ℕ} {A C₀ : ℝ}
    (hk : 5 ≤ k) (hA : 0 < A) (hC : 1 ≤ C₀) :
    ((100000 * C₀ * (k : ℝ) ^ (5 : ℕ)) ^ k *
      (16 : ℝ) ^ (k * (k + 1) / 2) *
        (k : ℝ) ^ (2 * A * (k : ℝ) ^ (3 : ℕ))) ^
          (1 / (200 * (k : ℝ) ^ (4 : ℕ))) ≤ Real.exp (A + C₀ + 100) := by
  have htriNat : k * (k + 1) / 2 ≤ k ^ 2 := by
    apply Nat.div_le_of_le_mul
    nlinarith [Nat.le_mul_self k]
  have htri : ((k * (k + 1) / 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ (2 : ℕ) := by
    exact_mod_cast htriNat
  simpa only [Real.rpow_natCast] using short_sums_prefactor_real_le
    (by exact_mod_cast hk) hA hC htri

#print axioms short_sums_prefactor_le

end LambertDigits.Primes.ShortSums
