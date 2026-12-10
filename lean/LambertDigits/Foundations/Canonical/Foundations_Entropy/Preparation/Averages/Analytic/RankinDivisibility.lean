import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.ProgressionCounts
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.Variance

/-! # A summable majorant for progression divisibility probabilities

For integers of size at most `H`, the unrestricted CRT error `1/J` is bounded
by `(H/d)^σ/J` whenever divisibility by `d` can occur. This elementary observation
replaces the Euler product in Part 2 of Proposition: one may take `σ = 3/4`
and sum the second moment of the higher prime-power tails directly.
-/

open Finset Real

namespace LambertDigits.Averages

/-- A uniform Rankin-type probability bound for every modulus coprime to the
progression slope, including moduli beyond the sample values.
-/
theorem intervalSample_mean_dvd_le_rpow (a b : ℤ) (hab : a < b) (L d : ℕ) (s : ℤ)
    (hd : 0 < d) (hcop : Nat.Coprime L d) {H σ : ℝ}
    (hH : 1 ≤ H) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hn : ∀ k ∈ Ico a b, (L : ℤ) * k + s ≠ 0)
    (hsize : ∀ k ∈ Ico a b, (((L : ℤ) * k + s).natAbs : ℝ) ≤ H) :
    (intervalSample a b hab).mean
        (fun k => if (d : ℤ) ∣ (L : ℤ) * k + s then 1 else 0) ≤
      (1 + H ^ σ / ((b : ℝ) - a)) * (d : ℝ) ^ (-σ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hJ : (0 : ℝ) < (b : ℝ) - a := by exact_mod_cast sub_pos.mpr hab
  by_cases hdH : (d : ℝ) ≤ H
  · have hmean := (abs_le.mp (intervalSample_mean_dvd a b hab L d s hd hcop)).2
    have hmain : (1 : ℝ) / d ≤ (d : ℝ) ^ (-σ) := by
      simpa only [rpow_neg_one, one_div] using
        rpow_le_rpow_of_exponent_le hd1 (by linarith : (-1 : ℝ) ≤ -σ)
    have hscale : 1 ≤ H ^ σ * (d : ℝ) ^ (-σ) := by
      rw [rpow_neg hd0.le, ← div_eq_mul_inv, le_div_iff₀ (rpow_pos_of_pos hd0 σ), one_mul]
      exact rpow_le_rpow hd0.le hdH hσ0
    have herr : 1 / ((b : ℝ) - a) ≤
        H ^ σ / ((b : ℝ) - a) * (d : ℝ) ^ (-σ) := by
      have h := mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ 1 / ((b : ℝ) - a))
      simpa only [div_eq_mul_inv, one_mul, mul_one, mul_assoc, mul_left_comm, mul_comm] using h
    nlinarith
  · have hzero : (intervalSample a b hab).mean
        (fun k => if (d : ℤ) ∣ (L : ℤ) * k + s then 1 else 0) = 0 := by
      have heq := (intervalSample a b hab).mean_congr (Y := fun _ => (0 : ℝ))
        (fun k hk => show (if (d : ℤ) ∣ (L : ℤ) * k + s then (1 : ℝ) else 0) = 0 from by
          have hndvd : ¬ (d : ℤ) ∣ (L : ℤ) * k + s := by
            intro h
            have hle : d ≤ ((L : ℤ) * k + s).natAbs :=
              Nat.le_of_dvd (Int.natAbs_pos.mpr (hn k hk)) (Int.natCast_dvd.mp h)
            exact hdH ((by exact_mod_cast hle : (d : ℝ) ≤
              (((L : ℤ) * k + s).natAbs : ℝ)).trans (hsize k hk))
          simp only [if_neg hndvd])
      simpa only [Sample.mean_const] using heq
    rw [hzero]
    positivity

end LambertDigits.Averages
