import LambertDigits.Primes.Shifted.MertensBounds
import LambertDigits.Primes.Shifted.TruncatedEuler
import LambertDigits.Primes.Shifted.UpperOmegaMean
import LambertDigits.Rates.UpperRankinProduct

/-! # Uniform logarithmic moments for small prime factors

`lem:ew`: both ranges of the Rankin parameter retain the exponent
`z - 1` for the genuinely truncated prime-factor count.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace LambertDigits.Primes.Shifted

/-- `lem:ew`: the lower truncated moment, uniformly for `2 ≤ T ≤ X`.
-/
theorem exists_lower_truncated_log_moment {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ T X : ℕ, 2 ≤ T → T ≤ X →
      (∑ n ∈ Icc 1 X, truncatedOmegaWeight z T n) ≤
        C * (X : ℝ) * (Real.log (T : ℝ)) ^ (z - 1) := by
  obtain ⟨C, hC, hPi⟩ := exists_primeEulerProduct_log_bound
  let B : ℝ := Real.log 4 + (Real.exp 1)⁻¹
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B * C, mul_pos hB hC, ?_⟩
  intro T X hT hTX
  have hX : 2 ≤ X := hT.trans hTX
  have hlT : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hT))
  have hlX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hX))
  have hG : LambertDigits.Rates.rankinEulerProduct z T ≤ (Real.log (T : ℝ)) ^ (z - 1) :=
    (LambertDigits.Rates.rankinEulerProduct_le_mertens_rpow hz0 hz1 T).trans
      (Real.rpow_le_rpow_of_nonpos hlT (log_le_primeEulerProduct (by omega)) (by linarith))
  calc
    (∑ n ∈ Icc 1 X, truncatedOmegaWeight z T n) ≤
        B * X / Real.log X * (LambertDigits.Rates.primeEulerProduct X * LambertDigits.Rates.rankinEulerProduct z T) :=
      truncatedOmegaWeight_lower_mean hz0 hz1 hTX hX
    _ ≤ B * X / Real.log X * ((C * Real.log X) * (Real.log T) ^ (z - 1)) := by
      apply mul_le_mul_of_nonneg_left
      · exact mul_le_mul (hPi X hX) hG (LambertDigits.Rates.rankinEulerProduct_pos (by linarith) T).le
          (mul_nonneg hC.le hlX.le)
      · positivity
    _ = _ := by field_simp

/-- `lem:ew`: the upper truncated moment, uniformly in the prefix length.
-/
theorem exists_upper_truncated_log_moment {z : ℝ} (hz1 : 1 ≤ z) (hzU : z ≤ 5 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ T X : ℕ, 2 ≤ T →
      (∑ n ∈ Icc 1 X, truncatedOmegaWeight z T n) ≤
        C * (X : ℝ) * (Real.log (T : ℝ)) ^ (z - 1) := by
  obtain ⟨C, hC, hPi⟩ := exists_primeEulerProduct_log_bound
  let B : ℝ := (177 / 100 : ℝ) * (2 : ℝ) ^ (1 - z) / (2 - z)
  have hB : 0 < B := by
    have hden : 0 < 2 - z := by linarith
    dsimp [B]
    positivity
  refine ⟨B * C ^ (z - 1), mul_pos hB (Real.rpow_pos_of_pos hC _), ?_⟩
  intro T X hT
  have hlT : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hT))
  have hpow := Real.rpow_le_rpow (LambertDigits.Rates.primeEulerProduct_pos T).le (hPi T hT)
    (show 0 ≤ z - 1 by linarith)
  rw [Real.mul_rpow hC.le hlT.le] at hpow
  have hG := (LambertDigits.Rates.rankinEulerProduct_upper_bound hT (by linarith : 0 ≤ z)
    (by linarith : z ≤ 29 / 20)).trans (mul_le_mul_of_nonneg_left hpow hB.le)
  calc
    (∑ n ∈ Icc 1 X, truncatedOmegaWeight z T n) ≤
        (X : ℝ) * LambertDigits.Rates.rankinEulerProduct z T :=
      truncatedOmegaWeight_upper_mean hz1 (by linarith) T X
    _ ≤ (X : ℝ) * (B * (C ^ (z - 1) * (Real.log (T : ℝ)) ^ (z - 1))) :=
      mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg X)
    _ = _ := by ring

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.exists_lower_truncated_log_moment
#print axioms LambertDigits.Primes.Shifted.exists_upper_truncated_log_moment
