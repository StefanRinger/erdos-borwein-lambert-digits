import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.Elementary
import Mathlib.Analysis.Complex.Exponential

/-!
# A genuine Taylor remainder for the zero-hit reduction

For `2 Λ ≤ R+1`, the absolute tail is at most `2 Λ^R/R!`.  The factorial
estimate follows from one nonnegative term of `exp R`; Stirling's formula is
unnecessary.  The final L512 numerical certificate explicitly accommodates
this factor two.
-/

open Finset

namespace LambertDigits.Digits.Foundation.Resonant

theorem real_exp_geometric_remainder {x : ℝ} {R : ℕ}
    (hR : |x| / (R + 1 : ℝ) ≤ 1 / 2) :
    |Real.exp x - ∑ r ∈ range R, x ^ r / (r.factorial : ℝ)| ≤
      2 * |x| ^ R / (R.factorial : ℝ) := by
  have hc : ‖(x : ℂ)‖ / (R.succ : ℝ) ≤ 1 / 2 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, Nat.cast_succ] using hR
  have h := Complex.exp_bound' (x := (x : ℂ)) (n := R) hc
  have ht : |Real.exp x - ∑ r ∈ range R, x ^ r / (r.factorial : ℝ)| ≤
      |x| ^ R / (R.factorial : ℝ) * 2 := by
    convert h using 1 <;> norm_cast
  convert ht using 1
  ring

theorem neg_exp_taylor_lower {Λ : ℝ} (hΛ : 0 ≤ Λ) (R : ℕ)
    (hR : 2 * Λ ≤ R + 1) :
    Real.exp (-Λ) - 2 * Λ ^ R / (R.factorial : ℝ) ≤
      ∑ r ∈ range R, (-1 : ℝ) ^ r * (Λ ^ r / (r.factorial : ℝ)) := by
  have hratio : |(-Λ)| / (R + 1 : ℝ) ≤ 1 / 2 := by
    rw [abs_neg, abs_of_nonneg hΛ]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < R + 1)).mpr
    linarith
  have h := real_exp_geometric_remainder (x := -Λ) hratio
  rw [abs_neg, abs_of_nonneg hΛ] at h
  have hpoly : (∑ r ∈ range R, (-Λ) ^ r / (r.factorial : ℝ)) =
      ∑ r ∈ range R, (-1 : ℝ) ^ r * (Λ ^ r / (r.factorial : ℝ)) := by
    apply sum_congr rfl
    intro r hr
    rw [neg_pow]
    ring
  rw [hpoly] at h
  have h' := (abs_le.mp h).2
  linarith

theorem power_div_factorial_le_exp_ratio {Λ : ℝ} (hΛ : 0 ≤ Λ) {R : ℕ} (hR : 0 < R) :
    Λ ^ R / (R.factorial : ℝ) ≤ (Real.exp 1 * Λ / (R : ℝ)) ^ R := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hRn : (R : ℝ) ≠ 0 := ne_of_gt hRpos
  have hfac : (R.factorial : ℝ) ≠ 0 := by positivity
  have hterm := Real.pow_div_factorial_le_exp (R : ℝ) hRpos.le R
  have hmul := mul_le_mul_of_nonneg_left hterm (show 0 ≤ (Λ / (R : ℝ)) ^ R by positivity)
  have hleft : (Λ / (R : ℝ)) ^ R * ((R : ℝ) ^ R / (R.factorial : ℝ)) =
      Λ ^ R / (R.factorial : ℝ) := by
    rw [div_pow]
    field_simp
  have he : Real.exp (R : ℝ) = Real.exp 1 ^ R := by
    simpa only [mul_one] using Real.exp_nat_mul 1 R
  have hright : (Λ / (R : ℝ)) ^ R * Real.exp (R : ℝ) =
      (Real.exp 1 * Λ / (R : ℝ)) ^ R := by
    rw [he, ← mul_pow]
    congr 1
    ring
  rwa [hleft, hright] at hmul

theorem neg_exp_taylor_lower_ratio {Λ : ℝ} (hΛ : 0 ≤ Λ) {R : ℕ}
    (hRpos : 0 < R) (hR : 2 * Λ ≤ R + 1) :
    Real.exp (-Λ) - 2 * (Real.exp 1 * Λ / (R : ℝ)) ^ R ≤
      ∑ r ∈ range R, (-1 : ℝ) ^ r * (Λ ^ r / (r.factorial : ℝ)) := by
  have h := neg_exp_taylor_lower hΛ R hR
  have hf := power_div_factorial_le_exp_ratio hΛ hRpos
  rw [mul_div_assoc] at h
  linarith

end LambertDigits.Digits.Foundation.Resonant
