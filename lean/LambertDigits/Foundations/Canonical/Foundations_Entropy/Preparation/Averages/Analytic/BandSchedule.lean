import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.GeometricBands

/-! # The progression-independent truncation schedule

Lemma uses `m_j = A₀ ceil(G+κ+j+1)`. The schedule controls both independent
remainder moments and the largest retained modulus. This module proves all of
these bounds without a progression modulus or residue parameter.
-/

open Finset

namespace LambertDigits.Averages

/-- The truncation degree in band `j`, with `X=G+κ`.
-/
noncomputable def bandDegree (A₀ : ℕ) (X : ℝ) (j : ℕ) : ℕ :=
  A₀ * ⌈X + j + 1⌉₊

/-- Every scheduled band degree is positive.
-/
theorem bandDegree_pos {A₀ : ℕ} (hA : 1 ≤ A₀) {X : ℝ} (hX : 0 ≤ X) (j : ℕ) :
    0 < bandDegree A₀ X j := by
  exact Nat.mul_pos (by omega) (Nat.ceil_pos.mpr (by positivity))

/-- The linear lower degree bound controls the geometric tail.
-/
theorem le_bandDegree {A₀ : ℕ} (hA : 1 ≤ A₀) (X : ℝ) (j : ℕ) :
    X + j + 1 ≤ (bandDegree A₀ X j : ℝ) := by
  have hceil := Nat.le_ceil (X + j + 1)
  have hA' : (1 : ℝ) ≤ A₀ := by exact_mod_cast hA
  simp only [bandDegree, Nat.cast_mul]
  exact hceil.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hA')

/-- The schedule gives the moment degree needed for the local bound `4⁻ᵐ`.
-/
theorem moment_le_bandDegree {A₀ : ℕ} {B₀ G X : ℝ}
    (hA : 4 * Real.exp 1 * B₀ ≤ A₀) (hG : 0 ≤ G) (hGX : G ≤ X + 1) (j : ℕ) :
    4 * Real.exp 1 * (G * B₀) ≤ (bandDegree A₀ X j : ℝ) := by
  have hceil : G ≤ (⌈X + j + 1⌉₊ : ℝ) := by
    have h := Nat.le_ceil (X + j + 1)
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    linarith
  simp only [bandDegree, Nat.cast_mul]
  calc
    4 * Real.exp 1 * (G * B₀) = (4 * Real.exp 1 * B₀) * G := by ring
    _ ≤ (A₀ : ℝ) * G := mul_le_mul_of_nonneg_right hA hG
    _ ≤ (A₀ : ℝ) * ⌈X + j + 1⌉₊ := mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg _)

/-- Rounding the schedule upward costs at most one in its linear bound.
-/
theorem bandDegree_le {A₀ : ℕ} {X : ℝ} (hX : 0 ≤ X) (j : ℕ) :
    (bandDegree A₀ X j : ℝ) ≤ A₀ * (X + j + 2) := by
  have hceil := (Nat.ceil_lt_add_one (show 0 ≤ X + j + 1 by positivity)).le
  simp only [bandDegree, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (by linarith : (⌈X + j + 1⌉₊ : ℝ) ≤ X + j + 2)
    (Nat.cast_nonneg _)

/-- The complete schedule has a bounded weighted degree budget, independent of
the number of bands.
-/
theorem sum_bandDegree_div_two_pow_le {A₀ : ℕ} {X : ℝ} (hX : 0 ≤ X) (J : ℕ) :
    (∑ j ∈ range J, (bandDegree A₀ X j : ℝ) / (2 : ℝ) ^ j) ≤ A₀ * (2 * X + 6) := by
  calc
    (∑ j ∈ range J, (bandDegree A₀ X j : ℝ) / (2 : ℝ) ^ j) ≤
        ∑ j ∈ range J, (A₀ : ℝ) * ((X + 2 + j) / (2 : ℝ) ^ j) := by
      refine sum_le_sum fun j _ => ?_
      have h := div_le_div_of_nonneg_right (bandDegree_le (A₀ := A₀) hX j)
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j)
      convert h using 1; ring
    _ = A₀ * ∑ j ∈ range J, (X + 2 + j) / (2 : ℝ) ^ j := (mul_sum _ _ _).symm
    _ ≤ A₀ * (2 * (X + 2) + 2) :=
      mul_le_mul_of_nonneg_left (sum_linear_div_two_pow_le (X + 2) (by linarith) J)
        (Nat.cast_nonneg _)
    _ = A₀ * (2 * X + 6) := by ring

/-- The schedule supplies the total geometric tail budget for any finite number
of bands.
-/
theorem sum_four_inv_bandDegree_le {A₀ : ℕ} (hA : 1 ≤ A₀)
    (X : ℝ) (J : ℕ) :
    (∑ j : Fin J, (4 : ℝ)⁻¹ ^ bandDegree A₀ X j) ≤ (4 : ℝ) ^ (-X) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (4 : ℝ)⁻¹ ^ bandDegree A₀ X j) J]
  exact sum_four_inv_pow_le X J (bandDegree A₀ X) (fun j _ => le_bandDegree hA X j)

/-- Products of cutoff powers are exponentials of the weighted degree sum.
-/
theorem prod_bandHeight_pow_eq (y : ℝ) (J : ℕ) (m : ℕ → ℕ) :
    (∏ j : Fin J, bandHeight y j ^ m j) =
      Real.exp (Real.log y * ∑ j ∈ range J, (m j : ℝ) / (2 : ℝ) ^ j) := by
  rw [Fin.prod_univ_eq_prod_range (fun j => bandHeight y j ^ m j) J]
  simp only [bandHeight, ← Real.exp_nat_mul, ← Real.exp_sum]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- The exact cutoff product obeys the exponent bound in Lemma.
-/
theorem prod_bandHeight_bandDegree_le {A₀ : ℕ} {X y : ℝ}
    (hX : 0 ≤ X) (hy : 1 ≤ y) (J : ℕ) :
    (∏ j : Fin J, bandHeight y j ^ bandDegree A₀ X j) ≤
      Real.exp (6 * A₀ * (X + 1) * Real.log y) := by
  rw [prod_bandHeight_pow_eq]
  apply Real.exp_le_exp.mpr
  have hsum := sum_bandDegree_div_two_pow_le (A₀ := A₀) hX J
  have hlog := Real.log_nonneg hy
  calc
    Real.log y * (∑ j ∈ range J, (bandDegree A₀ X j : ℝ) / (2 : ℝ) ^ j) ≤
        Real.log y * (A₀ * (2 * X + 6)) := mul_le_mul_of_nonneg_left hsum hlog
    _ ≤ 6 * A₀ * (X + 1) * Real.log y := by
      have hA : (0 : ℝ) ≤ A₀ := Nat.cast_nonneg _
      have hnonneg : 0 ≤ (A₀ : ℝ) * X * Real.log y :=
        mul_nonneg (mul_nonneg hA hX) hlog
      nlinarith

end LambertDigits.Averages
