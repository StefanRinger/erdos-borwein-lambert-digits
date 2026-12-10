import LambertDigits.Primes.ShortSums.ShortSumsParameter

/-! # Rounding, Taylor budget, and conversion to the logarithmic saving rate -/

noncomputable section
namespace LambertDigits.Primes.ShortSums

def shortSumsLength (N : ℕ) : ℕ := Nat.floor ((N : ℝ) ^ (2 / 5 : ℝ))

theorem short_sums_length_bounds {N : ℕ} (hN : 2 ≤ N) :
    1 ≤ shortSumsLength N ∧
      (N : ℝ) ^ (2 / 5 : ℝ) / 2 ≤ shortSumsLength N ∧
      (shortSumsLength N : ℝ) ≤ (N : ℝ) ^ (2 / 5 : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hM : 1 ≤ (N : ℝ) ^ (2 / 5 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  exact ⟨(Nat.one_le_floor_iff _).mpr hM, floor_ge_half hM,
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)⟩

theorem short_sums_length_sq_le {N : ℕ} (hN : 2 ≤ N) :
    (shortSumsLength N : ℝ) ^ (2 : ℕ) ≤ (N : ℝ) ^ (4 / 5 : ℝ) := by
  have hbound := (short_sums_length_bounds hN).2.2
  calc
    _ ≤ ((N : ℝ) ^ (2 / 5 : ℝ)) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hbound 2
    _ = _ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg N)]
      norm_num

theorem logarithmic_heights_ratio_ge_one {N : ℕ} {t : ℝ}
    (hN : 2 ≤ N) (ht : (N : ℝ) ≤ t) :
    1 ≤ Real.log t / Real.log (N : ℝ) := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  apply (le_div_iff₀ hlogN).mpr
  simpa only [one_mul] using Real.log_le_log (by linarith : 0 < (N : ℝ)) ht

theorem rpow_log_ratio {N t : ℝ} (hN : 1 < N) (ht : 0 < t) :
    N ^ (Real.log t / Real.log N) = t := by
  rw [Real.rpow_def_of_pos (by linarith),
    mul_div_cancel₀ _ (ne_of_gt (Real.log_pos hN)), Real.exp_log ht]

/-- The Taylor remainder of the finite shift assembly lies entirely
within the harmless boundary budget N^(4/5). -/
theorem short_sums_taylor_budget {N Λ : ℝ} {k m : ℕ}
    (hN : 1 ≤ N) (hk : 5 * Λ ≤ (k : ℝ))
    (hm : (m : ℝ) ^ (2 : ℕ) ≤ N ^ (4 / 5 : ℝ)) :
    N * N ^ Λ * ((m : ℝ) ^ (2 : ℕ) / N) ^ (k + 1) ≤ N ^ (4 / 5 : ℝ) := by
  have hN0 : 0 < N := by linarith
  have hq : (m : ℝ) ^ (2 : ℕ) / N ≤ N ^ (-(1 / 5 : ℝ)) := by
    have hh := div_le_div_of_nonneg_right hm hN0.le
    have heq : N ^ (4 / 5 : ℝ) / N = N ^ (-(1 / 5 : ℝ)) := by
      calc
        _ = N ^ (4 / 5 : ℝ) / N ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub hN0]; norm_num
    rwa [heq] at hh
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (m : ℝ) ^ (2 : ℕ) / N) hq (k + 1)
  calc
    _ ≤ N * N ^ Λ * (N ^ (-(1 / 5 : ℝ))) ^ (k + 1) := by gcongr
    _ = N ^ (1 + Λ - ((k : ℝ) + 1) / 5) := by
      rw [← Real.rpow_natCast _ (k + 1), ← Real.rpow_mul hN0.le]
      nth_rw 1 [← Real.rpow_one N]
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      push_cast
      ring
    _ ≤ N ^ (4 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)

theorem short_sums_root_gain {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    1 / (3000000 * Λ ^ (2 : ℕ)) ≤
      Λ ^ (2 : ℕ) / (2000 * (shortSumsDegree Λ : ℝ) ^ (4 : ℕ)) := by
  have hΛ0 : 0 < Λ := by linarith
  have hk5 := (short_sums_degree_bounds hΛ).1
  have hk0 : (0 : ℝ) < shortSumsDegree Λ := by exact_mod_cast (show 0 < shortSumsDegree Λ by omega)
  have hkhi := (short_sums_degree_bounds hΛ).2.2
  have hfour : (shortSumsDegree Λ : ℝ) ^ (4 : ℕ) ≤ (6 * Λ) ^ (4 : ℕ) :=
    pow_le_pow_left₀ hk0.le hkhi 4
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [sq_nonneg (Λ ^ (2 : ℕ))]

theorem short_sums_boundary_exponent {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    (4 / 5 : ℝ) ≤ 1 - 1 / (3000000 * Λ ^ (2 : ℕ)) := by
  have hΛ0 : 0 < Λ := by linarith
  have hsq : 1 ≤ Λ ^ (2 : ℕ) := one_le_pow₀ hΛ
  have hdiv : 1 / (3000000 * Λ ^ (2 : ℕ)) ≤ (1 / 5 : ℝ) := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    nlinarith
  linarith

/-- Exact conversion of the N-power into the contract with log³N/log²t. -/
theorem short_sums_rate_identity {N t D : ℝ} (hN : 1 < N) (ht : 1 < t) (hD : 0 < D) :
    N ^ (1 - 1 / (D * (Real.log t / Real.log N) ^ (2 : ℕ))) =
      N * Real.exp (-(1 / D) * Real.log N ^ (3 : ℕ) / Real.log t ^ (2 : ℕ)) := by
  have hN0 : 0 < N := by linarith
  have hn : Real.log N ≠ 0 := ne_of_gt (Real.log_pos hN)
  have htlog : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht)
  rw [Real.rpow_def_of_pos hN0]
  have heq : Real.log N * (1 - 1 / (D * (Real.log t / Real.log N) ^ (2 : ℕ))) =
      Real.log N + (-(1 / D) * Real.log N ^ (3 : ℕ) / Real.log t ^ (2 : ℕ)) := by
    field_simp
    <;> ring
  rw [heq, Real.exp_add, Real.exp_log hN0]

#print axioms short_sums_length_bounds
#print axioms short_sums_taylor_budget
#print axioms short_sums_root_gain
#print axioms short_sums_rate_identity

end LambertDigits.Primes.ShortSums
