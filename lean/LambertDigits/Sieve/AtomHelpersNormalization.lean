import LambertDigits.Arithmetic.Model.ModelProgressionNormalization

/-!
# Normalizing a relative sieve counting error

The denominator is the actual initial progression. The constant
progression error is absorbed into the absolute sieve error with the
printed constant 3.
-/

noncomputable section

namespace LambertDigits.Sieve

open LambertDigits.Arithmetic.Model.ModelImport

/-- The real normalization calculation for the small-atom estimate.
The two progression lengths have errors at most one; after division,
`H ≥ 6` absorbs all normalization errors. -/
theorem sieve_error_normalization (N Q d X J a V δ H : ℝ)
    (hQ : 0 < Q) (hN : 2 * Q ≤ N) (hd : 1 ≤ d)
    (hV0 : 0 ≤ V) (hV1 : V ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hH : 6 ≤ H)
    (hX : |X - N / (Q * d)| ≤ 1) (hJ : |J - N / Q| ≤ 1)
    (hSieb : |a - X * V| ≤ δ * X * V + H) :
    |a / J - V / d| ≤ δ * (V / d) + 3 * Q * H / N := by
  have hN0 : 0 < N := by linarith
  have hH0 : 0 ≤ H := by linarith
  have hA : (2 : ℝ) ≤ N / Q := (le_div_iff₀ hQ).mpr hN
  have hJlow : N / Q - 1 ≤ J := by
    have hh := (abs_le.mp hJ).1
    linarith
  have hJ0 : 0 < J := by linarith
  have hNJ : N ≤ 2 * Q * J := by
    have hJQ : N ≤ (J + 1) * Q := (div_le_iff₀ hQ).mp (by linarith)
    nlinarith
  have hnorm : |X / J - 1 / d| ≤ 4 * Q / N :=
    progression_normalization N Q d X J hQ hN hd hX hJ
  have hratio : X / J ≤ 1 / d + 4 * Q / N := by
    have hh := (abs_le.mp hnorm).2
    linarith
  have hscaled : |a / J - X / J * V| ≤ δ * (X / J) * V + H / J := by
    calc
      _ = |(a - X * V) / J| := by
        congr 1
        ring
      _ = |a - X * V| / J := by rw [abs_div, abs_of_pos hJ0]
      _ ≤ (δ * X * V + H) / J := div_le_div_of_nonneg_right hSieb hJ0.le
      _ = _ := by ring
  have hnormV : |X / J * V - V / d| ≤ (4 * Q / N) * V := by
    calc
      _ = |(X / J - 1 / d) * V| := by
        congr 1
        ring
      _ = |X / J - 1 / d| * V := by rw [abs_mul, abs_of_nonneg hV0]
      _ ≤ _ := mul_le_mul_of_nonneg_right hnorm hV0
  have hHdiv : H / J ≤ 2 * Q * H / N := by
    apply (div_le_div_iff₀ hJ0 hN0).mpr
    nlinarith [mul_le_mul_of_nonneg_right hNJ hH0]
  have hratioV : δ * (X / J) * V ≤ δ * (1 / d + 4 * Q / N) * V :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hδ0) hV0
  have hδV : (δ + 1) * V ≤ 3 / 2 := by
    have hh := mul_le_mul_of_nonneg_left hV1 (by linarith : 0 ≤ δ + 1)
    nlinarith
  have hQdiv : 0 ≤ Q / N := div_nonneg hQ.le hN0.le
  have hconst : (δ + 1) * V * (4 * Q / N) ≤ 6 * Q / N := by
    have hh := mul_le_mul_of_nonneg_right hδV (show 0 ≤ 4 * Q / N by positivity)
    exact hh.trans_eq (by ring)
  have habsorb : 6 * Q / N + 2 * Q * H / N ≤ 3 * Q * H / N := by
    have hh := mul_le_mul_of_nonneg_left hH hQdiv
    have hh' : 6 * Q / N ≤ Q * H / N := by
      calc
        _ = (Q / N) * 6 := by ring
        _ ≤ (Q / N) * H := hh
        _ = _ := by ring
    calc
      _ ≤ Q * H / N + 2 * Q * H / N := add_le_add hh' le_rfl
      _ = _ := by ring
  calc
    |a / J - V / d| ≤ |a / J - X / J * V| + |X / J * V - V / d| :=
      abs_sub_le _ _ _
    _ ≤ (δ * (X / J) * V + H / J) + (4 * Q / N) * V :=
      add_le_add hscaled hnormV
    _ ≤ (δ * (1 / d + 4 * Q / N) * V + 2 * Q * H / N) +
        (4 * Q / N) * V := add_le_add (add_le_add hratioV hHdiv) le_rfl
    _ = δ * (V / d) + ((δ + 1) * V * (4 * Q / N) + 2 * Q * H / N) := by ring
    _ ≤ δ * (V / d) + (6 * Q / N + 2 * Q * H / N) := by
      exact add_le_add le_rfl (add_le_add hconst le_rfl)
    _ ≤ _ := add_le_add le_rfl habsorb

/-- The algebraic power form of the normalized absolute error. -/
theorem sieve_error_normalization_power (N Q L : ℝ) (R : ℕ) (hN : 0 < N) :
    3 * Q * (N ^ (1 / 4 : ℝ) * L ^ (R + 1)) / N =
      3 * Q * N ^ (-3 / 4 : ℝ) * L ^ (R + 1) := by
  have hpow : N ^ (1 / 4 : ℝ) / N = N ^ (-3 / 4 : ℝ) := by
    rw [← Real.rpow_sub_one hN.ne' (1 / 4 : ℝ)]
    norm_num
  calc
    _ = 3 * Q * (N ^ (1 / 4 : ℝ) / N) * L ^ (R + 1) := by ring
    _ = _ := by rw [hpow]

/-- A fixed threshold independent of the rank absorbs all normalization
errors, including rank zero. -/
theorem sieve_error_six_le (N : ℝ) (R : ℕ) (hN : Real.exp 6 ≤ N) :
    6 ≤ N ^ (1 / 4 : ℝ) * Real.log N ^ (R + 1) := by
  have hN1 : 1 ≤ N :=
    (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 6)).trans hN
  have hlog : 6 ≤ Real.log N := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 6) hN
  have hpow : 1 ≤ N ^ (1 / 4 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hlogpow : Real.log N ≤ Real.log N ^ (R + 1) := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (by linarith : 1 ≤ Real.log N) (show 1 ≤ R + 1 by omega)
  have hh := mul_le_mul_of_nonneg_right hpow
    (pow_nonneg (show 0 ≤ Real.log N by linarith) (R + 1))
  linarith

#print axioms sieve_error_normalization
#print axioms sieve_error_normalization_power
#print axioms sieve_error_six_le

end LambertDigits.Sieve
