import LambertDigits.Primes.ShortSums.ShortSumsPowers

/-! # Uniform power quotients when m≥N^(2/5)/2 and N≤v≤3N -/

noncomputable section
namespace LambertDigits.Primes.ShortSums

theorem short_sums_inv_pow_le {N : ℝ} {m d : ℕ} (hN : 0 < N)
    (hm : N ^ (2 / 5 : ℝ) / 2 ≤ m) :
    1 / (m : ℝ) ^ d ≤ (2 : ℝ) ^ d * N ^ (-(2 / 5 : ℝ) * d) := by
  have hM : 0 < N ^ (2 / 5 : ℝ) / 2 := by positivity
  have hp := pow_le_pow_left₀ hM.le hm d
  calc
    _ ≤ 1 / (N ^ (2 / 5 : ℝ) / 2) ^ d :=
      one_div_le_one_div_of_le (pow_pos hM d) hp
    _ = (2 : ℝ) ^ d / (N ^ (2 / 5 : ℝ)) ^ d := by rw [div_pow, one_div_div]
    _ = (2 : ℝ) ^ d * N ^ (-(2 / 5 : ℝ) * d) := by
      rw [← Real.rpow_natCast (N ^ (2 / 5 : ℝ)) d, ← Real.rpow_mul hN.le,
        div_eq_mul_inv, ← Real.rpow_neg hN.le]
      congr 2
      ring

theorem short_sums_direct_ratio_le {N v Λ : ℝ} {d : ℕ}
    (hN : 0 < N) (hv : N ≤ v) :
    N ^ Λ / v ^ d ≤ N ^ (Λ - (d : ℝ)) := by
  have hp : N ^ d ≤ v ^ d := pow_le_pow_left₀ hN.le hv d
  calc
    _ ≤ N ^ Λ / N ^ d :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hN.le _) (pow_pos hN d) hp
    _ = _ := by rw [← Real.rpow_natCast N d, ← Real.rpow_sub hN]

theorem short_sums_quotient_identity {N Λ : ℝ} (hN : 0 < N) (d : ℕ) :
    (3 * N) ^ d * ((2 : ℝ) ^ d * N ^ (-(2 / 5 : ℝ) * d)) ^ (2 : ℕ) /
        N ^ Λ = (12 : ℝ) ^ d * N ^ ((d : ℝ) / 5 - Λ) := by
  have htwo : ((2 : ℝ) ^ d) ^ (2 : ℕ) = (4 : ℝ) ^ d := by
    rw [← pow_mul, Nat.mul_comm d 2, pow_mul]
    norm_num
  have hNtwo : (N ^ (-(2 / 5 : ℝ) * d)) ^ (2 : ℕ) =
      N ^ (-(4 / 5 : ℝ) * d) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN.le]
    congr 1
    norm_num
    ring
  rw [mul_pow, mul_pow, htwo, hNtwo]
  have halg : (3 : ℝ) ^ d * N ^ d * ((4 : ℝ) ^ d * N ^ (-(4 / 5 : ℝ) * d)) /
      N ^ Λ = ((3 : ℝ) ^ d * (4 : ℝ) ^ d) *
        ((N ^ d * N ^ (-(4 / 5 : ℝ) * d)) / N ^ Λ) := by ring
  rw [halg, ← mul_pow, ← Real.rpow_natCast N d, ← Real.rpow_add hN,
    ← Real.rpow_sub hN]
  norm_num
  congr 2
  ring

theorem short_sums_inverse_ratio_le {N v Λ : ℝ} {m d : ℕ}
    (hN : 0 < N) (hv0 : 0 ≤ v) (hv : v ≤ 3 * N)
    (hm : N ^ (2 / 5 : ℝ) / 2 ≤ m) :
    v ^ d / (((m : ℝ) ^ d) ^ (2 : ℕ) * N ^ Λ) ≤
      (12 : ℝ) ^ d * N ^ ((d : ℝ) / 5 - Λ) := by
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have hinv := short_sums_inv_pow_le hN (d := d) hm
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / (m : ℝ) ^ d) hinv 2
  have hvpow := pow_le_pow_left₀ hv0 hv d
  calc
    _ = v ^ d * (1 / (m : ℝ) ^ d) ^ (2 : ℕ) / N ^ Λ := by
      field_simp
    _ ≤ (3 * N) ^ d * ((2 : ℝ) ^ d * N ^ (-(2 / 5 : ℝ) * d)) ^ (2 : ℕ) /
        N ^ Λ := by gcongr
    _ = _ := short_sums_quotient_identity hN d

/-- At the middle degrees, the three quotients cost only an absolute
factor growing exponentially with the degree. -/
theorem short_sums_elementary_middle_le {N v Λ : ℝ} {m d : ℕ}
    (hN : 1 ≤ N) (hΛ : 1 ≤ Λ)
    (hvm : N ≤ v) (hvM : v ≤ 3 * N)
    (hm : N ^ (2 / 5 : ℝ) / 2 ≤ m) (hd : d ∈ meanDegrees Λ) :
    2 / (m : ℝ) ^ d + N ^ Λ / v ^ d +
      8 * (d : ℝ) * v ^ d / (((m : ℝ) ^ d) ^ (2 : ℕ) * N ^ Λ) ≤
        64 * (d : ℝ) * (16 : ℝ) ^ d * N ^ (-(2 / 5 : ℝ) * Λ) := by
  have hN0 : 0 < N := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hd1 : (1 : ℝ) ≤ d := by
    have hh := (mem_mean_degrees_bounds hΛ hd).1
    linarith
  have hexp := mean_degrees_exponents hΛ hd
  have hP1 := Real.rpow_le_rpow_of_exponent_le hN hexp.1
  have hP2 := Real.rpow_le_rpow_of_exponent_le hN hexp.2.1
  have hP3 := Real.rpow_le_rpow_of_exponent_le hN hexp.2.2
  have h1 := (short_sums_inv_pow_le hN0 (d := d) hm).trans
    (mul_le_mul_of_nonneg_left hP1 (by positivity))
  have h2 := (short_sums_direct_ratio_le hN0 hvm (Λ := Λ) (d := d)).trans hP2
  have h3 := (short_sums_inverse_ratio_le hN0 hv0 hvM hm (Λ := Λ) (d := d)).trans
    (mul_le_mul_of_nonneg_left hP3 (by positivity))
  have h12 : (12 : ℝ) ^ d ≤ (16 : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
  have h2pow : (2 : ℝ) ^ d ≤ (16 : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
  have h16 : 1 ≤ (16 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have hcoeff : 2 * (2 : ℝ) ^ d + 1 + 8 * (d : ℝ) * (12 : ℝ) ^ d ≤
      64 * (d : ℝ) * (16 : ℝ) ^ d := by
    have hh := mul_le_mul_of_nonneg_left h12 (show 0 ≤ 8 * (d : ℝ) by positivity)
    have hh' := mul_le_mul_of_nonneg_right hd1 (show 0 ≤ (16 : ℝ) ^ d by positivity)
    nlinarith
  have h1' := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 by norm_num)
  have h3' := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 8 * d by positivity)
  have hc := mul_le_mul_of_nonneg_right hcoeff
    (Real.rpow_nonneg hN0.le (-(2 / 5 : ℝ) * Λ))
  calc
    _ = 2 * (1 / (m : ℝ) ^ d) + N ^ Λ / v ^ d +
        8 * (d : ℝ) * (v ^ d / (((m : ℝ) ^ d) ^ (2 : ℕ) * N ^ Λ)) := by ring
    _ ≤ 2 * ((2 : ℝ) ^ d * N ^ (-(2 / 5 : ℝ) * Λ)) +
        N ^ (-(2 / 5 : ℝ) * Λ) +
        8 * (d : ℝ) * ((12 : ℝ) ^ d * N ^ (-(2 / 5 : ℝ) * Λ)) :=
      add_le_add (add_le_add h1' h2) h3'
    _ = (2 * (2 : ℝ) ^ d + 1 + 8 * (d : ℝ) * (12 : ℝ) ^ d) *
        N ^ (-(2 / 5 : ℝ) * Λ) := by ring
    _ ≤ _ := hc

#print axioms short_sums_inv_pow_le
#print axioms short_sums_inverse_ratio_le
#print axioms short_sums_elementary_middle_le

end LambertDigits.Primes.ShortSums
