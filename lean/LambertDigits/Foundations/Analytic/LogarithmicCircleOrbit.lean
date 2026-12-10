import LambertDigits.Binary.CircleOrbit
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
open Filter
open scoped BigOperators
namespace LambertDigits.Foundations.Analytic

/-- Paper: eq:res-circle-orbit-sum (Equation B.51), the exact integer
power cutoff associated with the positive logarithm, including w = 0. -/
theorem circleOrbitLogPowerBound {B : ℕ} (hB : 2 ≤ B) (w : ℝ) :
    |w| ≤ (B : ℝ) ^ ⌈max 0 (Real.log |w|) / Real.log B⌉₊ := by
  have hBr : (1 : ℝ) < B := by exact_mod_cast hB
  have hBpos : (0 : ℝ) < B := by linarith
  have hlog : 0 < Real.log (B : ℝ) := Real.log_pos hBr
  by_cases hw : |w| ≤ 1
  · exact hw.trans (one_le_pow₀ hBr.le)
  · have hwpos : 0 < |w| := by linarith
    apply (Real.log_le_log_iff hwpos (pow_pos hBpos _)).mp
    rw [Real.log_pow]
    calc
      Real.log |w| ≤ max 0 (Real.log |w|) := le_max_right _ _
      _ = (max 0 (Real.log |w|) / Real.log B) * Real.log B :=
        (div_mul_cancel₀ _ hlog.ne').symm
      _ ≤ (⌈max 0 (Real.log |w|) / Real.log B⌉₊ : ℝ) * Real.log B :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil _) hlog.le

/-- Paper: eq:res-circle-orbit-sum (Equation B.51), the bilateral
orbit is summable under the literal finite denominator hypothesis. -/
theorem circleOrbitLogSummable {B b : ℕ} (hB : 2 ≤ B) {w : ℝ}
    (hb : ∃ k : ℤ, (B : ℝ) ^ b * w = k) :
    Summable (LambertDigits.Binary.circleOrbitNorm B w) :=
  LambertDigits.Binary.circleOrbitNorm_summable hB hb (circleOrbitLogPowerBound hB w)

/-- Paper: eq:res-circle-orbit-sum (Equation B.51), the literal
positive-logarithm bound, with C_B = 2 + 1/log B and no exclusion of w = 0. -/
theorem circleOrbitLogBound {B b : ℕ} (hB : 2 ≤ B) {w : ℝ}
    (hb : ∃ k : ℤ, (B : ℝ) ^ b * w = k) :
    (∑' j : ℤ, LambertDigits.Binary.circleOrbitNorm B w j) ≤
      (2 + 1 / Real.log B) * (1 + (b : ℝ) + max 0 (Real.log |w|)) := by
  have hBr : (1 : ℝ) < B := by exact_mod_cast hB
  have hlog : 0 < Real.log (B : ℝ) := Real.log_pos hBr
  let L : ℝ := max 0 (Real.log |w|)
  have hL : 0 ≤ L := le_max_left _ _
  have hq : 0 ≤ L / Real.log B := div_nonneg hL hlog.le
  have hc : (⌈L / Real.log B⌉₊ : ℝ) ≤ L / Real.log B + 1 :=
    (Nat.ceil_lt_add_one hq).le
  have h := LambertDigits.Binary.circleOrbitNorm_tsum_le hB hb (circleOrbitLogPowerBound hB w)
  change (∑' j : ℤ, LambertDigits.Binary.circleOrbitNorm B w j) ≤
      (2 + 1 / Real.log B) * (1 + (b : ℝ) + L)
  have hbpos : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hi : 0 ≤ (Real.log (B : ℝ))⁻¹ := inv_nonneg.mpr hlog.le
  have hib := mul_nonneg hi hbpos
  have hiL := mul_nonneg hi hL
  change (∑' j : ℤ, LambertDigits.Binary.circleOrbitNorm B w j) ≤
      (b : ℝ) + (⌈L / Real.log B⌉₊ : ℝ) + 1 at h
  simp only [div_eq_mul_inv, one_mul] at hc h ⊢
  nlinarith

end LambertDigits.Foundations.Analytic
