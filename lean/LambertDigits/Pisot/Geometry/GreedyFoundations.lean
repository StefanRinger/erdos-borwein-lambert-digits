import LambertDigits.Pisot.Geometry.Definitions
import LambertDigits.Digits.Foundation.BinaryObstruction.Normality
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Normalization and the genuine greedy dynamics in integer bases

The only comparison with fractional parts of powers is proved here for
integer bases. No such identity is used for a noninteger Pisot base.
-/

noncomputable section

namespace LambertDigits.Pisot.Geometry

theorem normalizationExponent_spec {β : ℝ} (hβ : 1 < β) (t : ℝ) :
    |t| < β ^ normalizationExponent β t := by
  have hex : ∃ M : ℕ, |t| < β ^ M := pow_unbounded_of_one_lt |t| hβ
  rw [normalizationExponent, dif_pos hex]
  exact Nat.find_spec hex

theorem normalizedValue_mem_Ico {β : ℝ} (hβ : 1 < β) (t : ℝ) :
    normalizedValue β t ∈ Set.Ico (0 : ℝ) 1 := by
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  have hp := pow_pos hβ0 (normalizationExponent β t)
  exact ⟨div_nonneg (abs_nonneg t) hp.le,
    (div_lt_one hp).mpr (normalizationExponent_spec hβ t)⟩

/-- Multiplication by an integer commutes with discarding an integer part,
after taking the fractional part of the product. -/
theorem fract_natCast_mul_fract (B : ℕ) (x : ℝ) :
    Int.fract ((B : ℝ) * Int.fract x) = Int.fract ((B : ℝ) * x) := by
  apply Int.fract_eq_fract.mpr
  refine ⟨-(B : ℤ) * ⌊x⌋, ?_⟩
  simp only [Int.fract, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
  ring

/-- For an integer base, and only after specifying a point in `[0,1)`,
the iterated greedy transformation equals the fractional part of the power. -/
theorem betaMap_natCast_iterate (B : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    (betaMap (B : ℝ))^[n] x = Int.fract ((B : ℝ) ^ n * x) := by
  induction n with
  | zero => simpa using (Int.fract_eq_self.mpr hx).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change Int.fract ((B : ℝ) * Int.fract ((B : ℝ) ^ n * x)) = _
    rw [fract_natCast_mul_fract]
    congr 1
    rw [pow_succ]
    ring

/-- The actual greedy digits coincide with the project's canonical digits
for a starting point in the unit interval and an integer base. -/
theorem greedyDigit_natCast (B : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    greedyDigit (B : ℝ) x n = LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x n := by
  rw [greedyDigit, betaMap_natCast_iterate B hx n]
  rfl

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.normalizedValue_mem_Ico
#print axioms LambertDigits.Pisot.Geometry.betaMap_natCast_iterate
#print axioms LambertDigits.Pisot.Geometry.greedyDigit_natCast
