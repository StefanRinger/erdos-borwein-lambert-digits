import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Complex.Basic

/-! # The real values of the actual quadratic Dirichlet character -/
noncomputable section
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable {q : ℕ} (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic)

def realCharacter (z : ZMod q) : ℝ := (χ z).re

include hχ

theorem quadratic_im_zero (z : ZMod q) : (χ z).im = 0 := by
  rcases hχ z with h | h | h <;> simp [h]

theorem realCharacter_cast (z : ZMod q) : (realCharacter χ z : ℂ) = χ z := by
  apply Complex.ext <;> simp [realCharacter, quadratic_im_zero χ hχ]

theorem realCharacter_abs_le_one (z : ZMod q) : |realCharacter χ z| ≤ 1 := by
  rcases hχ z with h | h | h <;> simp [realCharacter, h]

omit hχ in
@[simp] theorem realCharacter_one : realCharacter χ 1 = 1 := by
  simp [realCharacter]

theorem realCharacter_mul (z t : ZMod q) :
    realCharacter χ (z * t) = realCharacter χ z * realCharacter χ t := by
  simp [realCharacter, map_mul, Complex.mul_re, quadratic_im_zero χ hχ]

theorem realCharacter_nat_mul (m n : ℕ) :
    realCharacter χ ((m * n : ℕ) : ZMod q) =
      realCharacter χ (m : ZMod q) * realCharacter χ (n : ZMod q) := by
  rw [Nat.cast_mul, realCharacter_mul χ hχ]

theorem realCharacter_nat_pow (p v : ℕ) :
    realCharacter χ ((p ^ v : ℕ) : ZMod q) = (realCharacter χ (p : ZMod q)) ^ v := by
  induction v with
  | zero => simp
  | succ v ih => rw [pow_succ, realCharacter_nat_mul χ hχ, ih, pow_succ]

end LambertDigits.NumberFields.Binary.TwistedIdeals
