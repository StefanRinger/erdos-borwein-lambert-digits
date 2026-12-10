import LambertDigits.Primes.Shifted.OmegaLogMoments
import LambertDigits.Primes.Shifted.RateFunction
import LambertDigits.Rates.RankinDensity

/-! # Genuine finite-prefix Rankin deviations

These are the two counting inputs for `lem:ew`; no distributional
limit is substituted for a uniform prefix estimate.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace LambertDigits.Primes.Shifted

/-- The lower truncated prime-factor event in a positive prefix. -/
def lowerOmegaCount (T X : ℕ) (k : ℝ) : ℕ :=
  ((Icc 1 X).filter (fun n => (smallOmega T n : ℝ) ≤ k)).card

/-- The upper truncated prime-factor event in a positive prefix. -/
def upperOmegaCount (T X : ℕ) (k : ℝ) : ℕ :=
  ((Icc 1 X).filter (fun n => k ≤ (smallOmega T n : ℝ))).card

theorem lowerOmegaCount_rankin {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (T X : ℕ) (k : ℝ) :
    (lowerOmegaCount T X k : ℝ) ≤
      Real.exp (-k * Real.log z) * ∑ n ∈ Icc 1 X, truncatedOmegaWeight z T n := by
  have hid : (lowerOmegaCount T X k : ℝ) =
      ∑ n ∈ Icc 1 X, if (smallOmega T n : ℝ) ≤ k then (1 : ℝ) else 0 := by
    simp [lowerOmegaCount]
  rw [hid, mul_sum]
  apply sum_le_sum
  intro n hn
  split_ifs with h
  · exact LambertDigits.Rates.lower_rankin_ge_one hz0 hz1 h
  · positivity [truncatedOmegaWeight_nonneg hz0.le T n]

theorem upperOmegaCount_rankin {z : ℝ} (hz : 1 < z) (T X : ℕ) (k : ℝ) :
    (upperOmegaCount T X k : ℝ) ≤
      Real.exp (-k * Real.log z) * ∑ n ∈ Icc 1 X, truncatedOmegaWeight z T n := by
  have hid : (upperOmegaCount T X k : ℝ) =
      ∑ n ∈ Icc 1 X, if k ≤ (smallOmega T n : ℝ) then (1 : ℝ) else 0 := by
    simp [upperOmegaCount]
  rw [hid, mul_sum]
  apply sum_le_sum
  intro n hn
  split_ifs with h
  · exact LambertDigits.Rates.upper_rankin_ge_one hz h
  · exact mul_nonneg (Real.exp_pos _).le (truncatedOmegaWeight_nonneg (by linarith) T n)

theorem rankin_log_decay {z t : ℝ} (ht : 1 < t) :
    Real.exp (-(z * Real.log (Real.log t)) * Real.log z) *
      (Real.log t) ^ (z - 1) = (Real.log t) ^ (-omegaRate z) := by
  rw [Real.rpow_def_of_pos (Real.log_pos ht),
    Real.rpow_def_of_pos (Real.log_pos ht), ← Real.exp_add]
  congr 1
  unfold omegaRate
  ring

/-- `lem:ew`: a lower deviation for the actual small-prime count.
-/
theorem exists_lower_log_deviation {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ T X : ℕ, 2 ≤ T → T ≤ X →
      (lowerOmegaCount T X (z * Real.log (Real.log T)) : ℝ) ≤
        C * (X : ℝ) * (Real.log T) ^ (-omegaRate z) := by
  obtain ⟨C, hC, hM⟩ := exists_lower_truncated_log_moment hz0.le hz1.le
  refine ⟨C, hC, ?_⟩
  intro T X hT hTX
  have hh := (lowerOmegaCount_rankin hz0 hz1 T X (z * Real.log (Real.log T))).trans
    (mul_le_mul_of_nonneg_left (hM T X hT hTX) (Real.exp_pos _).le)
  have heq : Real.exp (-(z * Real.log (Real.log T)) * Real.log z) *
      (C * (X : ℝ) * (Real.log T) ^ (z - 1)) =
      C * (X : ℝ) * (Real.log T) ^ (-omegaRate z) := by
    rw [show Real.exp (-(z * Real.log (Real.log T)) * Real.log z) *
        (C * (X : ℝ) * (Real.log T) ^ (z - 1)) =
        C * (X : ℝ) * (Real.exp (-(z * Real.log (Real.log T)) * Real.log z) *
        (Real.log T) ^ (z - 1)) by ring,
      rankin_log_decay (by exact_mod_cast (show 1 < T by omega))]
  exact heq ▸ hh

/-- `lem:ew`: upper deviations at the larger endpoint of one squaring shell.
-/
theorem exists_upper_square_log_deviation {z : ℝ} (hz1 : 1 < z) (hzU : z ≤ 5 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ T X : ℕ, 2 ≤ T →
      (upperOmegaCount (T ^ 2) X (z * Real.log (Real.log T)) : ℝ) ≤
        C * (X : ℝ) * (Real.log T) ^ (-omegaRate z) := by
  obtain ⟨C, hC, hM⟩ := exists_upper_truncated_log_moment hz1.le hzU
  refine ⟨C * (2 : ℝ) ^ (z - 1), mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  intro T X hT
  have hT2 : 2 ≤ T ^ 2 := by nlinarith
  have hlT : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < T by omega))
  have hh := (upperOmegaCount_rankin hz1 (T ^ 2) X (z * Real.log (Real.log T))).trans
    (mul_le_mul_of_nonneg_left (hM (T ^ 2) X hT2) (Real.exp_pos _).le)
  have hlog : Real.log ((T ^ 2 : ℕ) : ℝ) = 2 * Real.log (T : ℝ) := by
    simp [Real.log_pow]
  rw [hlog, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hlT.le] at hh
  have heq : Real.exp (-(z * Real.log (Real.log T)) * Real.log z) *
      (C * (X : ℝ) * ((2 : ℝ) ^ (z - 1) * (Real.log T) ^ (z - 1))) =
      (C * (2 : ℝ) ^ (z - 1)) * (X : ℝ) * (Real.log T) ^ (-omegaRate z) := by
    calc
      _ = (C * (2 : ℝ) ^ (z - 1)) * (X : ℝ) *
          (Real.exp (-(z * Real.log (Real.log T)) * Real.log z) * (Real.log T) ^ (z - 1)) := by ring
      _ = _ := by rw [rankin_log_decay (by exact_mod_cast (show 1 < T by omega))]
  exact heq ▸ hh

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.lowerOmegaCount_rankin
#print axioms LambertDigits.Primes.Shifted.upperOmegaCount_rankin
#print axioms LambertDigits.Primes.Shifted.exists_lower_log_deviation
#print axioms LambertDigits.Primes.Shifted.exists_upper_square_log_deviation
