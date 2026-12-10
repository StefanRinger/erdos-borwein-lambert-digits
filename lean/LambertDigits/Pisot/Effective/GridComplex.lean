import LambertDigits.Pisot.Effective.GridProgram
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Complex interpretation of the scaled integer tests -/

noncomputable section
namespace LambertDigits.Pisot.Rates.Effective.Grid

def value (z : Point) : ℂ := z.1 + (z.2 : ℂ)*Complex.I

def point (m : ℕ) (z : Point) : ℂ := value z / m

theorem normSq_cast (z : Point) : (normSq z : ℝ) = ‖value z‖^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hd : 0 ≤ z.1*z.1 + z.2*z.2 := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  simp only [normSq, value]
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hd]
  simp

theorem value_mul (z w : Point) : value (times z w) = value z * value w := by
  apply Complex.ext <;> simp [value, times]

theorem value_step (m : ℕ) (z : Point) (a : ℤ) (s : ℕ × Point) :
    value (step m z a s).2 =
      (a : ℂ) * ((m : ℂ) * s.1) + value z * value s.2 := by
  rw [← value_mul]
  simp only [step, value, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  ring

theorem near_iff {t a b : ℕ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) (x y : Point) :
    near t a b x y ↔ ‖point a x - point b y‖ ≤ 2 / (t : ℝ) := by
  let z : Point := ((b : ℤ)*x.1 - (a : ℤ)*y.1, (b : ℤ)*x.2 - (a : ℤ)*y.2)
  have he : value z = ((a : ℂ) * b) * (point a x - point b y) := by
    simp only [z, point, value, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    field_simp [show (a : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr ha.ne', show (b : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hb.ne']
    ring
  change normSq z * (t*t) ≤ (2*a*b)*(2*a*b) ↔ _
  rw [← Nat.cast_le (α := ℝ)]
  simp only [Nat.cast_mul, Nat.cast_ofNat, normSq_cast, he, Complex.norm_mul, Complex.norm_natCast]
  have hp : 0 < (a : ℝ) * b := by positivity
  have h : 0 < (t : ℝ) := by positivity
  conv_rhs => rw [le_div_iff₀ h, ← mul_le_mul_iff_right₀ hp,
    ← sq_le_sq₀ (by positivity) (by positivity)]
  apply iff_of_eq
  congr 1 <;> ring

end LambertDigits.Pisot.Rates.Effective.Grid
