import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ArithmeticSieve
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.Taylor

/-!
# Zero-hit lower bound from literal arithmetic pattern estimates

The theorem in this file starts with per-pattern sieve inequalities for the
actual square-free middle-prime cores of `n+j`.  It derives binomial moments,
applies the full lower Bonferroni sum, estimates the elementary symmetric
error, and uses the proved geometric Taylor remainder.  No moment or
zero-hit probability is an input field.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem alternating_sum_lower_of_errors (actual model err : ℕ → ℝ) (R : ℕ)
    (h : ∀ r ∈ range R, |actual r - model r| ≤ err r) :
    (∑ r ∈ range R, (-1 : ℝ) ^ r * model r) - (∑ r ∈ range R, err r) ≤
      ∑ r ∈ range R, (-1 : ℝ) ^ r * actual r := by
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro r hr
  have habs : |(-1 : ℝ) ^ r * (actual r - model r)| ≤ err r := by
    simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using h r hr
  have hlo := neg_le_of_abs_le habs
  nlinarith

namespace ArithmeticSieveData

noncomputable def momentError (D : ArithmeticSieveData)
    (ε remainder : ℕ → ℝ) (m C : ℝ) (r : ℕ) : ℝ :=
  ε r * (D.totalIntensity ^ r / (r.factorial : ℝ)) + D.collisionWeight r +
    (D.patternCount r : ℝ) * remainder r +
      (r : ℝ) ^ 2 * m * C ^ (r - 1) / (r.factorial : ℝ)

theorem no_hit_lower_from_raw (D : ArithmeticSieveData) (k : ℕ) (hk : 0 < k)
    (ε remainder : ℕ → ℝ) (m C : ℝ)
    (hε : ∀ r ∈ range (2 * k), 0 ≤ ε r) (hm : 0 ≤ m)
    (hatom : ∀ j ∈ D.shifts, D.intensity j ≤ m)
    (hcap : D.totalIntensity ≤ C) (hdegree : 2 * C ≤ 2 * k + 1)
    (hraw : ∀ r ∈ range (2 * k), D.RawExactPatternEstimate r (ε r) (remainder r)) :
    Real.exp (-D.totalIntensity) -
        2 * (Real.exp 1 * D.totalIntensity / (2 * k : ℝ)) ^ (2 * k) -
        (∑ r ∈ range (2 * k), D.momentError ε remainder m C r) ≤
      ∑ n ∈ D.sample, D.weight n * (if D.hitNumber n = 0 then 1 else 0) := by
  have hmom := fun r hr => D.factorial_moment_poisson_error r (ε r) (remainder r) m C
    (hε r hr) hm hatom hcap (hraw r hr)
  have halt := alternating_sum_lower_of_errors
    (fun r => ∑ n ∈ D.sample, D.weight n * ((D.hitNumber n).choose r : ℝ))
    (fun r => D.totalIntensity ^ r / (r.factorial : ℝ))
    (D.momentError ε remainder m C) (2 * k) hmom
  have hb := weighted_bonferroni_lower D.sample D.weight D.hitNumber k D.weight_nonneg
  have ht := neg_exp_taylor_lower_ratio D.totalIntensity_nonneg
    (show 0 < 2 * k by omega) (show 2 * D.totalIntensity ≤ (2 * k : ℕ) + 1 by
      norm_num only [Nat.cast_mul, Nat.cast_ofNat]
      linarith)
  norm_num only [Nat.cast_mul, Nat.cast_ofNat] at ht
  linarith

theorem no_hit_filter_lower_from_raw (D : ArithmeticSieveData) (k : ℕ) (hk : 0 < k)
    (ε remainder : ℕ → ℝ) (m C : ℝ)
    (hε : ∀ r ∈ range (2 * k), 0 ≤ ε r) (hm : 0 ≤ m)
    (hatom : ∀ j ∈ D.shifts, D.intensity j ≤ m)
    (hcap : D.totalIntensity ≤ C) (hdegree : 2 * C ≤ 2 * k + 1)
    (hraw : ∀ r ∈ range (2 * k), D.RawExactPatternEstimate r (ε r) (remainder r)) :
    Real.exp (-D.totalIntensity) -
        2 * (Real.exp 1 * D.totalIntensity / (2 * k : ℝ)) ^ (2 * k) -
        (∑ r ∈ range (2 * k), D.momentError ε remainder m C r) ≤
      ∑ n ∈ D.sample with D.hitNumber n = 0, D.weight n := by
  have h := D.no_hit_lower_from_raw k hk ε remainder m C hε hm hatom hcap hdegree hraw
  simpa only [sum_filter, mul_ite, mul_one, mul_zero] using h

end ArithmeticSieveData

end LambertDigits.Digits.Foundation.Resonant
