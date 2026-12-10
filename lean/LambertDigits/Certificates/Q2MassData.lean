import LambertDigits.Certificates.Constants.NumericsTail

/-!
# Finite column vectors for the Q₂ certificate calculation

The order is the original height order: coordinate zero is the leading
column. The zero digit is exactly the half-open cylinder `[0, 1/2)`;
no boundary convention is changed in a finite model.
-/

open MeasureTheory Finset
open scoped BigOperators

namespace LambertDigits.Certificates

noncomputable section

/-- A finite binary prefix in the original column order. -/
def finiteBinaryPrefix (J : ℕ) (a : Fin J → ℕ) : ℝ :=
  ∑ j : Fin J, (a j : ℝ) / (2 : ℝ) ^ (j.val + 1)

/-- Forgetting the bounds on a vector of truncated columns. -/
def boundedColumnVector {J K : ℕ} (a : Fin J → Fin (K + 1)) : Fin J → ℕ :=
  fun j => (a j).val

theorem boundedColumnVector_injective (J K : ℕ) :
    Function.Injective (@boundedColumnVector J K) := by
  intro a b h
  funext j
  apply Fin.ext
  exact congrFun h j

@[fun_prop] theorem measurable_finiteBinaryPrefix (J : ℕ) :
    Measurable (finiteBinaryPrefix J) := by
  unfold finiteBinaryPrefix
  fun_prop

theorem finiteBinaryPrefix_projection (J : ℕ) (ω : LambertDigits.Digits.Laws.BinarySample) :
    finiteBinaryPrefix J (fun j : Fin J => ω j.val) =
      LambertDigits.Certificates.Constants.binaryPrefix J ω := by
  unfold finiteBinaryPrefix LambertDigits.Certificates.Constants.binaryPrefix LambertDigits.Digits.Laws.binaryTerm
  exact Fin.sum_univ_eq_sum_range (fun j => (ω j : ℝ) / (2 : ℝ) ^ (j + 1)) J

/-- Rational Poisson weights without the common exponential factor.
The truncated mass is explicitly not renormalized. -/
def finitePoissonZeroCoefficient (J K : ℕ) : ℝ :=
  ∑ a : Fin J → Fin (K + 1),
    if Int.fract (finiteBinaryPrefix J (boundedColumnVector a)) ∈
        Set.Ico (0 : ℝ) (1 / 2) then
      ∏ j : Fin J, (1 : ℝ) / ((a j).val.factorial : ℝ)
    else 0

theorem finitePoissonZeroCoefficient_nonneg (J K : ℕ) :
    0 ≤ finitePoissonZeroCoefficient J K := by
  unfold finitePoissonZeroCoefficient
  exact Finset.sum_nonneg fun a _ => by split_ifs <;> positivity

/-- The same finite zero-digit mass with integer weights `K!/s!`. -/
def finitePoissonIntegerZeroWeight (J K : ℕ) : ℕ :=
  ∑ a : Fin J → Fin (K + 1),
    if Int.fract (finiteBinaryPrefix J (boundedColumnVector a)) ∈
        Set.Ico (0 : ℝ) (1 / 2) then
      ∏ j : Fin J, K.factorial / (a j).val.factorial
    else 0

theorem reciprocal_factorial_eq_weight_div {K s : ℕ} (hs : s ≤ K) :
    (1 : ℝ) / (s.factorial : ℝ) =
      ((K.factorial / s.factorial : ℕ) : ℝ) / (K.factorial : ℝ) := by
  rw [Nat.cast_div_charZero (Nat.factorial_dvd_factorial hs)]
  have hK : (K.factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero K
  have hs' : (s.factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero s
  field_simp

/-- Exact denominator clearing, without approximation or rounding. -/
theorem finitePoissonZeroCoefficient_eq_integerWeight (J K : ℕ) :
    finitePoissonZeroCoefficient J K =
      (finitePoissonIntegerZeroWeight J K : ℝ) / (K.factorial : ℝ) ^ J := by
  classical
  unfold finitePoissonZeroCoefficient finitePoissonIntegerZeroWeight
  rw [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs
  · rw [Nat.cast_prod]
    calc
      (∏ j : Fin J, (1 : ℝ) / ((a j).val.factorial : ℝ)) =
          ∏ j : Fin J, ((K.factorial / (a j).val.factorial : ℕ) : ℝ) /
            (K.factorial : ℝ) := by
        apply Finset.prod_congr rfl
        intro j _
        exact reciprocal_factorial_eq_weight_div (Nat.le_of_lt_succ (a j).isLt)
      _ = _ := by
        rw [Finset.prod_div_distrib]
        simp
  · simp

end
end LambertDigits.Certificates
