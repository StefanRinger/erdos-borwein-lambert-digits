import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! The defect recursion of the classical mean value theorem, with degree control. -/
noncomputable section
namespace LambertDigits.Primes.ShortSums

/-- Classical geometrically decreasing defect. -/
def vmvtDefect (k r : ℕ) : ℝ :=
  (k : ℝ) ^ (2 : ℕ) / 2 * (1 - 1 / (k : ℝ)) ^ r

/-- Total exponent for s=rk variables on each side. -/
def vmvtExponent (k r : ℕ) : ℝ :=
  2 * (r : ℝ) * (k : ℝ) - (k : ℝ) * ((k : ℝ) + 1) / 2 + vmvtDefect k r

theorem vmvtDefect_nonneg {k r : ℕ} (hk : 2 ≤ k) : 0 ≤ vmvtDefect k r := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hi : 1 / (k : ℝ) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  unfold vmvtDefect
  positivity

theorem vmvtDefect_le {k r : ℕ} (hk : 2 ≤ k) :
    vmvtDefect k r ≤ (k : ℝ) ^ (2 : ℕ) / 2 := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hi : 1 / (k : ℝ) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hp : (1 - 1 / (k : ℝ)) ^ r ≤ 1 :=
    pow_le_one₀ (by linarith) (sub_le_self _ (by positivity))
  unfold vmvtDefect
  nlinarith [sq_nonneg (k : ℝ)]

theorem vmvtDefect_succ (k r : ℕ) :
    vmvtDefect k (r + 1) = (1 - 1 / (k : ℝ)) * vmvtDefect k r := by
  unfold vmvtDefect
  rw [pow_succ]
  ring

/-- Bernoulli controls the small-N branch without a loss k³ per iteration. -/
theorem vmvtDefect_lower {k r : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ^ (2 : ℕ) / 2 - (r : ℝ) * (k : ℝ) / 2 ≤ vmvtDefect k r := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have hi : 1 / (k : ℝ) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / (k : ℝ)) by linarith) r
  have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ (k : ℝ) ^ (2 : ℕ) / 2 by positivity)
  have heq : (k : ℝ) ^ (2 : ℕ) / 2 * (1 + (r : ℝ) * -(1 / (k : ℝ))) =
      (k : ℝ) ^ (2 : ℕ) / 2 - (r : ℝ) * (k : ℝ) / 2 := by
    field_simp
    ring
  rw [heq] at hm
  simpa only [vmvtDefect, sub_eq_add_neg] using hm

theorem vmvtExponent_bounds {k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) :
    (r : ℝ) * (k : ℝ) ≤ vmvtExponent k r ∧
      vmvtExponent k r ≤ 2 * (r : ℝ) * (k : ℝ) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hlo := vmvtDefect_lower (r := r) hk
  have hhi := vmvtDefect_le (r := r) hk
  unfold vmvtExponent
  constructor <;> nlinarith

theorem vmvtExponent_one {k : ℕ} (hk : 2 ≤ k) : vmvtExponent k 1 = k := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  unfold vmvtExponent vmvtDefect
  norm_num only [Nat.cast_one, pow_one]
  field_simp
  ring

/-- Exact cancellation producing the geometric defect in the recursive branch. -/
theorem vmvtExponent_recurrence {k r : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) + vmvtExponent k r +
      ((k : ℝ) ^ (2 : ℕ) - vmvtDefect k r) / (k : ℝ) =
        vmvtExponent k (r + 1) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [vmvtExponent, vmvtExponent, vmvtDefect_succ]
  push_cast
  field_simp
  ring

/-- The selected10k iterations leave less than k²/1000 defect. -/
theorem vmvtDefect_ten_mul_le {k : ℕ} (hk : 2 ≤ k) :
    vmvtDefect k (10 * k) ≤ (k : ℝ) ^ (2 : ℕ) / 1000 := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have hi : 1 / (k : ℝ) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have he : 1 - 1 / (k : ℝ) ≤ Real.exp (-(1 / (k : ℝ))) := by
    have := Real.add_one_le_exp (-(1 / (k : ℝ)))
    linarith
  have hp := pow_le_pow_left₀ (show 0 ≤ 1 - 1 / (k : ℝ) by linarith) he (10 * k)
  have hexp : (Real.exp (-(1 / (k : ℝ)))) ^ (10 * k) = Real.exp (-10) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  rw [hexp] at hp
  have heone : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    norm_num at this ⊢
    exact this
  have het : (1024 : ℝ) ≤ Real.exp 10 := by
    calc
      _ = (2 : ℝ) ^ (10 : ℕ) := by norm_num
      _ ≤ (Real.exp 1) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) heone _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hen : Real.exp (-10) ≤ (1 : ℝ) / 1024 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) het
  unfold vmvtDefect
  nlinarith [sq_nonneg (k : ℝ), mul_le_mul_of_nonneg_left (hp.trans hen)
    (show 0 ≤ (k : ℝ) ^ (2 : ℕ) by positivity)]

#print axioms vmvtDefect_lower
#print axioms vmvtExponent_recurrence
end LambertDigits.Primes.ShortSums
