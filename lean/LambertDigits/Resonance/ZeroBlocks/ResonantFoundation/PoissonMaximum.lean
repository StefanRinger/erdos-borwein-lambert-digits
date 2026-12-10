import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.EntropyTransfer.PoissonBlocks
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# A uniform Poisson atom bound from the proved factorial inequality

The mode is floor(mu), by the exact consecutive ratio.  The global
Stirling lower bound already proved in Mathlib then gives a uniform
1/sqrt(mu) bound for mu >= 2.  No local central limit theorem is assumed.
-/

open Finset

namespace LambertDigits.Digits.Foundation.Resonant

open LambertDigits.Digits.Foundation.PoissonCells

theorem poissonWeight_step_up {μ : ℝ} (hμ : 0 < μ) {n : ℕ}
    (hn : (n : ℝ) + 1 ≤ μ) : poissonWeight μ n ≤ poissonWeight μ (n + 1) := by
  rw [poissonWeight_succ]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < n + 1)).mpr
  exact mul_le_mul_of_nonneg_left hn (poissonWeight_pos hμ n).le

theorem poissonWeight_step_down {μ : ℝ} (hμ : 0 < μ) {n : ℕ}
    (hn : μ ≤ (n : ℝ) + 1) : poissonWeight μ (n + 1) ≤ poissonWeight μ n := by
  rw [poissonWeight_succ]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).mpr
  exact mul_le_mul_of_nonneg_left hn (poissonWeight_pos hμ n).le

theorem poissonWeight_le_mode {μ : ℝ} (hμ : 0 < μ) (k : ℕ) :
    poissonWeight μ k ≤ poissonWeight μ ⌊μ⌋₊ := by
  let n := ⌊μ⌋₊
  have hlo : (n : ℝ) ≤ μ := Nat.floor_le hμ.le
  have hhi : μ < (n : ℝ) + 1 := Nat.lt_floor_add_one μ
  have hup : Monotone (fun j : ℕ => poissonWeight μ (min j n)) := by
    apply monotone_nat_of_le_succ
    intro j
    by_cases hj : j < n
    · rw [min_eq_left (by omega : j ≤ n), min_eq_left (by omega : j + 1 ≤ n)]
      apply poissonWeight_step_up hμ
      have hjn : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show j + 1 ≤ n by omega)
      push_cast at hjn
      linarith
    · rw [min_eq_right (by omega : n ≤ j), min_eq_right (by omega : n ≤ j + 1)]
  have hdown : Antitone (fun j : ℕ => poissonWeight μ (max j n)) := by
    apply antitone_nat_of_succ_le
    intro j
    by_cases hj : n ≤ j
    · rw [max_eq_left hj, max_eq_left (by omega : n ≤ j + 1)]
      apply poissonWeight_step_down hμ
      have hnj : (n : ℝ) ≤ j := by exact_mod_cast hj
      linarith
    · rw [max_eq_right (by omega : j ≤ n), max_eq_right (by omega : j + 1 ≤ n)]
  rcases le_total k n with hkn | hnk
  · simpa only [min_eq_left hkn, min_self] using hup hkn
  · simpa only [max_eq_left hnk, max_self] using hdown hnk

theorem poisson_numerator_le_factorial_core {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 0 < n) :
    Real.exp (-μ) * μ ^ n ≤ ((n : ℝ) / Real.exp 1) ^ n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hm := Real.mul_exp_neg_le_exp_neg_one (μ / (n : ℝ))
  have hp := pow_le_pow_left₀ (show 0 ≤ μ / (n : ℝ) * Real.exp (-(μ / (n : ℝ))) by positivity) hm n
  have he : Real.exp (-(μ / (n : ℝ))) ^ n = Real.exp (-μ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  have he₁ : Real.exp (-1 : ℝ) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  rw [mul_pow, he, he₁] at hp
  have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ (n : ℝ)^n by positivity)
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnr
  calc
    _ = (n : ℝ)^n * ((μ / (n : ℝ))^n * Real.exp (-μ)) := by
      rw [div_pow]
      field_simp
    _ ≤ (n : ℝ)^n * (Real.exp 1)⁻¹ ^ n := hh
    _ = _ := by simp only [div_pow, inv_pow, div_eq_mul_inv, mul_pow]

theorem poissonWeight_le_inv_sqrt_index {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 0 < n) :
    poissonWeight μ n ≤ 1 / Real.sqrt (2 * Real.pi * (n : ℝ)) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hcore : 0 < ((n : ℝ) / Real.exp 1) ^ n := by positivity
  have hroot : 0 < Real.sqrt (2 * Real.pi * (n : ℝ)) := by positivity
  have hfac := Stirling.le_factorial_stirling n
  have hnum := poisson_numerator_le_factorial_core hμ hn
  unfold poissonWeight
  calc
    _ ≤ ((n : ℝ) / Real.exp 1)^n / (n.factorial : ℝ) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ ((n : ℝ) / Real.exp 1)^n /
        (Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1)^n) :=
      div_le_div_of_nonneg_left hcore.le (mul_pos hroot hcore) hfac
    _ = _ := by field_simp

theorem poissonWeight_le_inv_sqrt {μ : ℝ} (hμ : 2 ≤ μ) (k : ℕ) :
    poissonWeight μ k ≤ 1 / Real.sqrt μ := by
  have hμ0 : 0 < μ := by linarith
  have hn : 1 ≤ ⌊μ⌋₊ := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ μ by norm_num; linarith)
  have hfloor : μ < (⌊μ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one μ
  have hnr : (1 : ℝ) ≤ ⌊μ⌋₊ := by exact_mod_cast hn
  have hpi : 1 ≤ Real.pi := le_trans (by norm_num) Real.two_le_pi
  have harg : μ ≤ 2 * Real.pi * (⌊μ⌋₊ : ℝ) := by nlinarith
  calc
    _ ≤ poissonWeight μ ⌊μ⌋₊ := poissonWeight_le_mode hμ0 k
    _ ≤ 1 / Real.sqrt (2 * Real.pi * (⌊μ⌋₊ : ℝ)) :=
      poissonWeight_le_inv_sqrt_index hμ0 (by omega)
    _ ≤ _ := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hμ0) (Real.sqrt_le_sqrt harg)

end LambertDigits.Digits.Foundation.Resonant
