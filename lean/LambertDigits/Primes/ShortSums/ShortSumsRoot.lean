import LambertDigits.Primes.ShortSums.ShortSumsClosureAlgebra

/-! # The high Korobov power implies the normalized double-sum bound -/

noncomputable section

namespace LambertDigits.Primes.ShortSums

theorem short_sums_norm_of_power_bound {S N Λ A C₀ : ℝ} {m : ℕ}
    (hS : 0 ≤ S) (hN : 1 ≤ N) (hΛ : 1 ≤ Λ) (hm : 1 ≤ m)
    (hA : 0 < A) (hC : 1 ≤ C₀)
    (hpow : S ^ (200 * (shortSumsDegree Λ) ^ 4) ≤
      shortSumsPrefactorBasis (shortSumsDegree Λ) A C₀ *
        (m : ℝ) ^ (400 * (shortSumsDegree Λ) ^ 4) * N ^ (-(1 / 10 : ℝ) * Λ ^ 2)) :
    S ≤ Real.exp (A + C₀ + 100) * (m : ℝ) ^ (2 : ℕ) *
      N ^ (-1 / (3000000 * Λ ^ (2 : ℕ))) := by
  let k := shortSumsDegree Λ
  have hk5 : 5 ≤ k := (short_sums_degree_bounds hΛ).1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hN0 : 0 < N := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hB0 : 0 < shortSumsPrefactorBasis k A C₀ :=
    short_sums_prefactor_basis_pos (by omega) (by linarith)
  have hroot := Real.rpow_le_rpow (by positivity : 0 ≤ S ^ (200 * k ^ 4)) hpow
    (by positivity : 0 ≤ 1 / (200 * (k : ℝ) ^ (4 : ℕ)))
  have hleft : (S ^ (200 * k ^ 4)) ^ (1 / (200 * (k : ℝ) ^ (4 : ℕ))) = S := by
    have he : (1 / (200 * (k : ℝ) ^ (4 : ℕ))) = (((200 * k ^ 4 : ℕ) : ℝ))⁻¹ := by
      push_cast
      rw [one_div]
    rw [he]
    exact Real.pow_rpow_inv_natCast hS
      (mul_ne_zero (by norm_num) (pow_ne_zero 4 (by omega)))
  rw [hleft] at hroot
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity)] at hroot
  have hmroot : ((m : ℝ) ^ (400 * k ^ 4)) ^
      (1 / (200 * (k : ℝ) ^ (4 : ℕ))) = (m : ℝ) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
    have he : ((400 * k ^ 4 : ℕ) : ℝ) * (1 / (200 * (k : ℝ) ^ (4 : ℕ))) = 2 := by
      push_cast
      field_simp
      norm_num
    rw [he]
    norm_num
  have hNroot : (N ^ (-(1 / 10 : ℝ) * Λ ^ 2)) ^
      (1 / (200 * (k : ℝ) ^ (4 : ℕ))) =
        N ^ (-(Λ ^ 2 / (2000 * (k : ℝ) ^ (4 : ℕ)))) := by
    rw [← Real.rpow_mul hN0.le]
    congr 1
    ring
  rw [hmroot, hNroot] at hroot
  have hcoef := short_sums_prefactor_basis_root_le hk5 hA hC
  have hexp : -(Λ ^ 2 / (2000 * (k : ℝ) ^ (4 : ℕ))) ≤
      -1 / (3000000 * Λ ^ (2 : ℕ)) := by
    have hg := short_sums_root_gain hΛ
    rw [neg_div]
    linarith
  have hNgain := Real.rpow_le_rpow_of_exponent_le hN hexp
  exact hroot.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right hcoef (sq_nonneg (m : ℝ))) hNgain
      (Real.rpow_nonneg hN0.le _) (by positivity))

#print axioms short_sums_norm_of_power_bound

end LambertDigits.Primes.ShortSums
