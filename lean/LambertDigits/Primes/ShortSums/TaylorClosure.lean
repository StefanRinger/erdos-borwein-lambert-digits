import LambertDigits.Primes.ShortSums.TaylorNormalization
import LambertDigits.Primes.ShortSums.ShortSumsPowers

/-! # From normalized Taylor double sums to the unchanged sum contract -/

noncomputable section
open Complex Finset
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

theorem logarithmic_sums_of_normalized_taylor_double_sums
    (hD : normalizedTaylorDoubleSums) : logarithmicSums := by
  obtain ⟨C, hC, hD⟩ := hD
  refine ⟨1 / 3000000, C + 3, by norm_num, by linarith, ?_⟩
  intro N R hN hNR hR u t hu hu₁ ht
  let τ : ℝ := |t|
  let Λ : ℝ := Real.log τ / Real.log (N : ℝ)
  let k : ℕ := Nat.ceil (5 * Λ)
  let m : ℕ := shortSumsLength N
  let g : ℝ := 1 / (3000000 * Λ ^ (2 : ℕ))
  let T : ℝ := C * (m : ℝ) ^ (2 : ℕ) * (N : ℝ) ^ (-g)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNP : (0 : ℝ) < N := by linarith
  have hτ : 1 < τ := hN1.trans_le ht
  have hΛ : 1 ≤ Λ := logarithmic_heights_ratio_ge_one hN ht
  have hk : 5 * Λ ≤ (k : ℝ) := Nat.le_ceil _
  have hm : 1 ≤ m := (short_sums_length_bounds hN).1
  have hmP : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hm₂ := short_sums_length_sq_le hN
  have hT₀ : 0 ≤ T := by dsimp [T]; positivity
  have hbil (v : ℝ) (hv : (N : ℝ) ≤ v) (hv₁ : v ≤ 2 * (N : ℝ) + 1) :
      ‖bilinearTaylorSum k τ v m‖ ≤ T := by
    rw [bilinear_taylor_sum_eq_korobov]
    change ‖korobovDoubleSum k m (fun j =>
      -τ * (-1 : ℝ) ^ j.val / ((j.val + 1 : ℕ) : ℝ) /
        v ^ (j.val + 1) / (2 * Real.pi))‖ ≤ T
    have h := hD N hN τ ht v hv (by linarith)
    simpa only [T, g, m, shortSumsLength, k, Λ, neg_div] using h
  have hsum := logarithmic_sum_of_bilinear_bound
    (show 1 ≤ N by omega) hNR hR hm k τ hu hu₁ hT₀ hbil
  rw [abs_of_pos (by linarith : 0 < τ)] at hsum
  have hTaylor : (N : ℝ) * τ * ((m : ℝ) ^ (2 : ℕ) / (N : ℝ)) ^ (k + 1) ≤
      (N : ℝ) ^ (4 / 5 : ℝ) := by
    have h := short_sums_taylor_budget hN1.le hk hm₂
    have heq : (N : ℝ) ^ Λ = τ := rpow_log_ratio hN1 (by linarith)
    rwa [heq] at h
  have hpow : (N : ℝ) * (N : ℝ) ^ (-g) = (N : ℝ) ^ (1 - g) := by
    calc
      _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-g) := by rw [Real.rpow_one]
      _ = (N : ℝ) ^ (1 + -g) := (Real.rpow_add hNP _ _).symm
      _ = (N : ℝ) ^ (1 - g) := by rw [sub_eq_add_neg]
  have hmain : (N : ℝ) * T / (m : ℝ) ^ (2 : ℕ) = C * (N : ℝ) ^ (1 - g) := by
    dsimp [T]
    calc
      _ = C * ((N : ℝ) * (N : ℝ) ^ (-g)) := by field_simp
      _ = _ := by rw [hpow]
  rw [hmain] at hsum
  have hrand : (N : ℝ) ^ (4 / 5 : ℝ) ≤ (N : ℝ) ^ (1 - g) :=
    Real.rpow_le_rpow_of_exponent_le hN1.le (short_sums_boundary_exponent hΛ)
  have hfinal : ‖∑ n ∈ Finset.Ioc N R, logPhase u τ n‖ ≤
      (C + 3) * (N : ℝ) ^ (1 - g) := by
    change (m : ℝ) ^ (2 : ℕ) ≤ (N : ℝ) ^ (4 / 5 : ℝ) at hm₂
    nlinarith
  change ‖∑ n ∈ Finset.Ioc N R, logPhase u t n‖ ≤ _
  rw [norm_sum_logPhase_abs]
  calc
    ‖∑ n ∈ Finset.Ioc N R, logPhase u |t| n‖
      ≤ (C + 3) * (N : ℝ) ^ (1 - g) := hfinal
    _ = (C + 3) * (N : ℝ) * Real.exp
        (-(1 / 3000000) * Real.log (N : ℝ) ^ (3 : ℕ) / Real.log |t| ^ (2 : ℕ)) := by
      rw [show (N : ℝ) ^ (1 - g) = (N : ℝ) * Real.exp
        (-(1 / 3000000) * Real.log (N : ℝ) ^ (3 : ℕ) / Real.log |t| ^ (2 : ℕ)) from
          short_sums_rate_identity hN1 hτ (by norm_num : (0 : ℝ) < 3000000)]
      ring

#print axioms logarithmic_sums_of_normalized_taylor_double_sums

end LambertDigits.Primes.ShortSums
