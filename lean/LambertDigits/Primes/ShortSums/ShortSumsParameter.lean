import LambertDigits.Primes.ShortSums.Assumptions
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Degree choice and middle degrees for logarithmic short sums

A separate calculation following the parameter choice checked beforehand:
Λ=log|t|/logN, k=ceil(5Λ), m=floor(N^(2/5)).
The subset of middle degrees is chosen explicitly; it has exactly floor(Λ)
elements and lies in the real interval [2Λ,3Λ].
-/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

def shortSumsDegree (Λ : ℝ) : ℕ := Nat.ceil (5 * Λ)

def meanDegrees (Λ : ℝ) : Finset ℕ :=
  Finset.Ico (Nat.ceil (2 * Λ)) (Nat.ceil (2 * Λ) + Nat.floor Λ)

theorem floor_ge_half {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (Nat.floor x : ℝ) := by
  have hf1 : 1 ≤ Nat.floor x := (Nat.one_le_floor_iff x).mpr hx
  have hf1R : (1 : ℝ) ≤ Nat.floor x := by exact_mod_cast hf1
  have hlt := Nat.lt_floor_add_one x
  by_cases hx2 : 2 ≤ x
  · linarith
  · linarith

theorem short_sums_degree_bounds {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    5 ≤ shortSumsDegree Λ ∧ 5 * Λ ≤ shortSumsDegree Λ ∧
      (shortSumsDegree Λ : ℝ) ≤ 6 * Λ := by
  have hlo := Nat.le_ceil (5 * Λ)
  have hhi := Nat.ceil_lt_add_one (show 0 ≤ 5 * Λ by linarith)
  refine ⟨?_, hlo, ?_⟩
  · change 5 ≤ Nat.ceil (5 * Λ)
    have hh : (5 : ℝ) ≤ Nat.ceil (5 * Λ) := by linarith
    exact_mod_cast hh
  · change (Nat.ceil (5 * Λ) : ℝ) ≤ 6 * Λ
    linarith

theorem mean_degrees_card (Λ : ℝ) : (meanDegrees Λ).card = Nat.floor Λ := by
  simp [meanDegrees]

theorem mean_degrees_card_lower {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    Λ / 2 ≤ ((meanDegrees Λ).card : ℝ) := by
  rw [mean_degrees_card]
  exact floor_ge_half hΛ

theorem mem_mean_degrees_bounds {Λ : ℝ} (hΛ : 1 ≤ Λ) {j : ℕ}
    (hj : j ∈ meanDegrees Λ) : 2 * Λ ≤ (j : ℝ) ∧ (j : ℝ) ≤ 3 * Λ := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hj
  have hlowR : (Nat.ceil (2 * Λ) : ℝ) ≤ j := by exact_mod_cast hlo
  have hhighR : (j : ℝ) + 1 ≤ (Nat.ceil (2 * Λ) : ℝ) + Nat.floor Λ := by
    exact_mod_cast hhi
  have hc := Nat.le_ceil (2 * Λ)
  have hch := Nat.ceil_lt_add_one (show 0 ≤ 2 * Λ by linarith)
  have hfl := Nat.floor_le (show 0 ≤ Λ by linarith)
  constructor <;> linarith

theorem mean_degrees_subset {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    meanDegrees Λ ⊆ Finset.Icc 1 (shortSumsDegree Λ) := by
  intro j hj
  obtain ⟨hlo, hhi⟩ := mem_mean_degrees_bounds hΛ hj
  have hk := (short_sums_degree_bounds hΛ).2.1
  apply Finset.mem_Icc.mpr
  constructor
  · have hh : (1 : ℝ) ≤ j := by linarith
    exact_mod_cast hh
  · have hh : (j : ℝ) ≤ shortSumsDegree Λ := by linarith
    exact_mod_cast hh

/-- At every selected degree, all four Diophantine terms save
at least the power 2Λ/5. -/
theorem mean_degrees_exponents {Λ : ℝ} (hΛ : 1 ≤ Λ) {j : ℕ}
    (hj : j ∈ meanDegrees Λ) :
    -(2 / 5 : ℝ) * j ≤ -(2 / 5 : ℝ) * Λ ∧
      Λ - j ≤ -(2 / 5 : ℝ) * Λ ∧
      (j : ℝ) / 5 - Λ ≤ -(2 / 5 : ℝ) * Λ := by
  obtain ⟨hlo, hhi⟩ := mem_mean_degrees_bounds hΛ hj
  constructor
  · linarith
  constructor <;> linarith

theorem short_sums_defect_budget {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    (4 / 5 : ℝ) * (shortSumsDegree Λ : ℝ) ^ 2 / 1000 - Λ ^ 2 / 5 ≤
      -(1 / 10 : ℝ) * Λ ^ 2 := by
  have hk := (short_sums_degree_bounds hΛ).2.2
  have hs : (shortSumsDegree Λ : ℝ) ^ 2 ≤ (6 * Λ) ^ 2 := by
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2
  nlinarith [sq_nonneg Λ]

#print axioms short_sums_degree_bounds
#print axioms mean_degrees_card_lower
#print axioms mean_degrees_exponents
#print axioms short_sums_defect_budget

end LambertDigits.Primes.ShortSums
