import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact two-coordinate Poisson swaps

`poissonWeight` is the actual Poisson mass formula. The two-coordinate
comparison below cancels both exponential factors and the powers of the
mean; only factorial ratios remain. The logarithmic bound is proved from
`log x ≤ x - 1`, without Stirling's formula or an asymptotic remainder.
-/

namespace LambertDigits.Digits.Foundation.PoissonCells

open Finset

noncomputable section

def poissonWeight (μ : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-μ) * μ ^ n / (n.factorial : ℝ)

lemma poissonWeight_pos {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    0 < poissonWeight μ n := by
  unfold poissonWeight
  exact div_pos (mul_pos (Real.exp_pos _) (pow_pos hμ _))
    (by exact_mod_cast n.factorial_pos)

lemma poissonWeight_succ (μ : ℝ) (n : ℕ) :
    poissonWeight μ (n + 1) = poissonWeight μ n * μ / (n + 1 : ℝ) := by
  simp only [poissonWeight, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, pow_succ]
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- The two-coordinate swap preserves the sum of exponents. -/
lemma poisson_two_swap_sum (z v δ : ℕ) :
    (z + δ) + v = z + (v + δ) := by omega

/-- Exact finite product formula for the Poisson likelihood ratio. -/
theorem poisson_two_swap_ratio {μ : ℝ} (hμ : 0 < μ) (z v δ : ℕ) :
    (poissonWeight μ (z + δ) * poissonWeight μ v) /
        (poissonWeight μ z * poissonWeight μ (v + δ)) =
      ∏ i ∈ Finset.range δ, ((v : ℝ) + i + 1) / ((z : ℝ) + i + 1) := by
  induction δ with
  | zero =>
      simp only [Nat.add_zero, range_zero, prod_empty]
      exact div_self (mul_ne_zero (poissonWeight_pos hμ z).ne'
        (poissonWeight_pos hμ v).ne')
  | succ δ ih =>
      rw [Nat.add_succ, Nat.add_succ, poissonWeight_succ,
        poissonWeight_succ, Finset.prod_range_succ, ← ih]
      have hz : poissonWeight μ z ≠ 0 := (poissonWeight_pos hμ z).ne'
      have hv : poissonWeight μ (v + δ) ≠ 0 :=
        (poissonWeight_pos hμ (v + δ)).ne'
      have hzd : (z : ℝ) + δ + 1 ≠ 0 := by positivity
      have hvd : (v : ℝ) + δ + 1 ≠ 0 := by positivity
      push_cast
      field_simp

/-- A logarithm is Lipschitz on a positive half-line, with constant `1/m`. -/
lemma abs_log_sub_log_le {m x y : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / m := by
  have hxpos : 0 < x := hm.trans_le hx
  have hypos : 0 < y := hm.trans_le hy
  have bound : ∀ {a b : ℝ}, m ≤ a → m ≤ b → b ≤ a →
      Real.log a - Real.log b ≤ (a - b) / m := by
    intro a b ha hb hba
    have hapos : 0 < a := hm.trans_le ha
    have hbpos : 0 < b := hm.trans_le hb
    calc
      Real.log a - Real.log b = Real.log (a / b) :=
        (Real.log_div hapos.ne' hbpos.ne').symm
      _ ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos hapos hbpos)
      _ = (a - b) / b := by field_simp
      _ ≤ (a - b) / m := div_le_div_of_nonneg_left (sub_nonneg.mpr hba) hm hb
  rcases le_total y x with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hypos hxy))]
    exact bound hx hy hxy
  · rw [abs_sub_comm (Real.log x), abs_sub_comm x]
    rw [abs_of_nonneg (sub_nonneg.mpr hyx),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hxpos hyx))]
    exact bound hy hx hyx

/-- A direct logarithmic bound for the exact two-coordinate swap ratio. -/
theorem poisson_two_swap_log_bound {μ m : ℝ} (hμ : 0 < μ) (hm : 0 < m)
    (z v δ : ℕ) (hz : m ≤ (z : ℝ) + 1) (hv : m ≤ (v : ℝ) + 1) :
    |Real.log ((poissonWeight μ (z + δ) * poissonWeight μ v) /
        (poissonWeight μ z * poissonWeight μ (v + δ)))| ≤
      (δ : ℝ) * |(v : ℝ) - z| / m := by
  rw [poisson_two_swap_ratio hμ]
  have hpos : ∀ i ∈ Finset.range δ,
      0 < ((v : ℝ) + i + 1) / ((z : ℝ) + i + 1) := by
    intro i hi
    positivity
  rw [Real.log_prod (fun i hi => (hpos i hi).ne')]
  calc
    |∑ i ∈ Finset.range δ,
        Real.log (((v : ℝ) + i + 1) / ((z : ℝ) + i + 1))|
        ≤ ∑ i ∈ Finset.range δ,
          |Real.log (((v : ℝ) + i + 1) / ((z : ℝ) + i + 1))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range δ, |(v : ℝ) - z| / m := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Real.log_div (by positivity) (by positivity)]
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have hvi : m ≤ (v : ℝ) + i + 1 := by linarith
      have hzi : m ≤ (z : ℝ) + i + 1 := by linarith
      have hdiff : ((v : ℝ) + i + 1) - ((z : ℝ) + i + 1) = (v : ℝ) - z := by ring
      simpa only [hdiff] using abs_log_sub_log_le hm hvi hzi
    _ = (δ : ℝ) * |(v : ℝ) - z| / m := by simp; ring

/-- Upper likelihood bound, ready for a finite permutation-fiber comparison. -/
theorem poisson_two_swap_le_exp {μ m : ℝ} (hμ : 0 < μ) (hm : 0 < m)
    (z v δ : ℕ) (hz : m ≤ (z : ℝ) + 1) (hv : m ≤ (v : ℝ) + 1) :
    poissonWeight μ (z + δ) * poissonWeight μ v ≤
      Real.exp ((δ : ℝ) * |(v : ℝ) - z| / m) *
        (poissonWeight μ z * poissonWeight μ (v + δ)) := by
  have hrpos : 0 < (poissonWeight μ (z + δ) * poissonWeight μ v) /
      (poissonWeight μ z * poissonWeight μ (v + δ)) :=
    div_pos (mul_pos (poissonWeight_pos hμ _) (poissonWeight_pos hμ _))
      (mul_pos (poissonWeight_pos hμ _) (poissonWeight_pos hμ _))
  have hl := (le_abs_self _).trans (poisson_two_swap_log_bound hμ hm z v δ hz hv)
  have hexp := Real.exp_le_exp.mpr hl
  rw [Real.exp_log hrpos] at hexp
  exact (div_le_iff₀ (mul_pos (poissonWeight_pos hμ _) (poissonWeight_pos hμ _))).mp hexp

end

end LambertDigits.Digits.Foundation.PoissonCells
