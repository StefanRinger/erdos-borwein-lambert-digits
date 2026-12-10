/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import Mathlib

/-! The enlarged absolute sampling exponent covers every origin residue class. -/
namespace LambertDigits.Correlation.Construction.ComplexGraph
open scoped BigOperators

/-- Paper: as:graph (Lemma E.9), one extra sampling exponent pays for every allowed progression modulus. -/
theorem graphOriginExponentialBudget (L : ℝ) (hL : 4 ≤ L)
    (A : ℕ) (hA : 1 ≤ A) :
    L * Real.exp (L ^ A / 2) ≤ Real.exp (L ^ (A+1) / 2) := by
  have hL0 : 0 < L := by linarith
  have hp : L ≤ L ^ A := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ L by linarith) hA
  have hlog := Real.log_le_sub_one_of_pos hL0
  have hbound : Real.log L + L ^ A / 2 ≤ L ^ (A+1) / 2 := by
    rw [pow_succ]
    nlinarith
  calc
    L * Real.exp (L ^ A / 2) = Real.exp (Real.log L + L ^ A / 2) := by
      rw [Real.exp_add,Real.exp_log hL0]
    _ ≤ _ := Real.exp_le_exp.mpr hbound

/-- Paper: as:graph (Lemma E.9), the natural ceiling of N/l covers N sites. -/
theorem graphOriginClassLength_mul (N l : ℕ) (hl : 0 < l) :
    N ≤ l * ((N+l-1)/l) := by
  have hmod := Nat.mod_lt (N+l-1) hl
  have hdiv := Nat.mod_add_div (N+l-1) l
  omega

/-- Paper: as:graph (Lemma E.9), every padded origin residue class reaches the same required sample length. -/
theorem graphOriginClassLength_lower (L : ℝ) (hL : 4 ≤ L)
    (A : ℕ) (hA : 1 ≤ A) (l N : ℕ) (hl : 0 < l)
    (hlL : (l : ℝ) ≤ L ^ (1/100 : ℝ))
    (hN : Real.exp (L ^ (A+1) / 2) ≤ (N : ℝ)) :
    Real.exp (L ^ A / 2) ≤ (((N+l-1)/l : ℕ) : ℝ) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hLone : 1 ≤ L := by linarith
  have hr : L ^ (1/100 : ℝ) ≤ L := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hLone (by norm_num : (1/100 : ℝ) ≤ 1)
  have hprod : (l : ℝ) * Real.exp (L ^ A / 2) ≤ (N : ℝ) :=
    (mul_le_mul_of_nonneg_right (hlL.trans hr) (Real.exp_pos _).le).trans
      ((graphOriginExponentialBudget L hL A hA).trans hN)
  have hceil : (N : ℝ) ≤ (l : ℝ) * (((N+l-1)/l : ℕ) : ℝ) := by
    exact_mod_cast graphOriginClassLength_mul N l hl
  exact le_of_mul_le_mul_left (hprod.trans hceil) hl0

#print axioms graphOriginExponentialBudget
#print axioms graphOriginClassLength_mul
#print axioms graphOriginClassLength_lower
end LambertDigits.Correlation.Construction.ComplexGraph
