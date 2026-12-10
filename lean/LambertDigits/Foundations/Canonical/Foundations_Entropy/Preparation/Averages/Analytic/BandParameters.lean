import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.BandSchedule
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.ProgressionSample

/-! # Substituting the numerical parameters in the band comparison

These elementary inequalities specialize the finite band comparison to the
cutoff `y=N^(1/u)`, the degree scale `ceil(4e B₀)` and the exact rounding term of
Lemma. The progression modulus enters only in the final length estimate.
-/

open Finset

namespace LambertDigits.Averages

/-- The absolute degree multiplier `A₀=ceil(4e B₀)` in Lemma.
-/
noncomputable def bandScale (B₀ : ℝ) : ℕ := ⌈4 * Real.exp 1 * B₀⌉₊

/-- The absolute degree scale dominates its defining real value.
-/
theorem le_bandScale (B₀ : ℝ) : 4 * Real.exp 1 * B₀ ≤ (bandScale B₀ : ℝ) :=
  Nat.le_ceil _

/-- The absolute degree scale is positive for the paper's Mertens constants.
-/
theorem one_le_bandScale {B₀ : ℝ} (hB₀ : 2 ≤ B₀) : 1 ≤ bandScale B₀ := by
  apply Nat.succ_le_iff.mpr
  apply Nat.ceil_pos.mpr
  exact mul_pos (mul_pos (by norm_num) (Real.exp_pos 1)) (by linarith)

/-- The prescribed cutoff parameter is at least eight, independently of every
progression modulus.
-/
theorem eight_le_bandParameter {A₀ : ℕ} (hA : 1 ≤ A₀) {X u : ℝ} (hX : 0 ≤ X)
    (hu : 48 * A₀ * (X + 1) ≤ u) : 8 ≤ u := by
  have hA' : (1 : ℝ) ≤ A₀ := by exact_mod_cast hA
  have hprod : (1 : ℝ) ≤ A₀ * (X + 1) := by nlinarith
  nlinarith

/-- The initial prime cutoff lies below `N^(1/8)` under the paper's parameter
choice.
-/
theorem rpow_one_div_le_eighth {N u : ℝ} (hN : 1 ≤ N) (hu : 8 ≤ u) :
    N ^ (1 / u) ≤ N ^ (1 / 8 : ℝ) := by
  apply Real.rpow_le_rpow_of_exponent_le hN
  exact one_div_le_one_div_of_le (by norm_num) hu

/-- The actual product of scheduled band cutoffs is at most `N^(1/8)`. This
slightly stronger intermediate bound retains the paper's final factor six.
-/
theorem prod_bandCutoffs_le_eighth {A₀ : ℕ} (hA : 1 ≤ A₀) {N X u : ℝ}
    (hN : 1 ≤ N) (hX : 0 ≤ X) (hu : 48 * A₀ * (X + 1) ≤ u) (J : ℕ) :
    (∏ j : Fin J, bandHeight (N ^ (1 / u)) j ^ bandDegree A₀ X j) ≤
      N ^ (1 / 8 : ℝ) := by
  have hu8 := eight_le_bandParameter hA hX hu
  have hu0 : 0 < u := by linarith
  have hN0 : 0 < N := by linarith
  have hy : 1 ≤ N ^ (1 / u) := Real.one_le_rpow hN (by positivity)
  have hratio : 6 * A₀ * (X + 1) / u ≤ (1 / 8 : ℝ) :=
    (div_le_iff₀ hu0).mpr (by linarith)
  calc
    (∏ j : Fin J, bandHeight (N ^ (1 / u)) j ^ bandDegree A₀ X j) ≤
        Real.exp (6 * A₀ * (X + 1) * Real.log (N ^ (1 / u))) :=
      prod_bandHeight_bandDegree_le hX hy J
    _ = Real.exp (Real.log N * (6 * A₀ * (X + 1) / u)) := by
      rw [Real.log_rpow hN0]
      congr 1
      ring
    _ ≤ Real.exp (Real.log N * (1 / 8)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hratio (Real.log_nonneg hN))
    _ = N ^ (1 / 8 : ℝ) := (Real.rpow_def_of_pos hN0 _).symm

/-- The algebraic identity behind the rounding exponent `7/8` in Lemma.
-/
theorem rpow_eighth_div_self {N : ℝ} (hN : 0 < N) :
    N ^ (1 / 8 : ℝ) / N = 1 / N ^ (7 / 8 : ℝ) := by
  calc
    N ^ (1 / 8 : ℝ) / N = N ^ ((1 / 8 : ℝ) - 1) := by
      rw [Real.rpow_sub hN, Real.rpow_one]
    _ = N ^ (-(7 / 8 : ℝ)) := by norm_num
    _ = 1 / N ^ (7 / 8 : ℝ) := by rw [Real.rpow_neg hN.le, one_div]

/-- The two polynomial rounding errors specialize to the exact coefficient `24L`
and exponent `7/8` in Lemma.
-/
theorem band_rounding_le {N : ℝ} {L : ℕ} (hL : 0 < L) (hN : 2 * (L : ℝ) ≤ N)
    (s : ℤ) (C G : ℝ) :
    2 * ((6 * N ^ (1 / 8 : ℝ)) * Real.exp (C * G) *
        (Real.log (6 * N ^ (1 / 8 : ℝ))) ^ G) /
        ((progressionStop N L s : ℝ) - progressionStart N L s) ≤
      (24 * L / N ^ (7 / 8 : ℝ)) * Real.exp (C * G) *
        (Real.log (6 * N ^ (1 / 8 : ℝ))) ^ G := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hpow : 1 ≤ N ^ (1 / 8 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hlog : 0 < Real.log (6 * N ^ (1 / 8 : ℝ)) := Real.log_pos (by linarith)
  have hnum : 0 ≤ 2 * ((6 * N ^ (1 / 8 : ℝ)) * Real.exp (C * G) *
      (Real.log (6 * N ^ (1 / 8 : ℝ))) ^ G) := by positivity
  calc
    _ ≤ 2 * ((6 * N ^ (1 / 8 : ℝ)) * Real.exp (C * G) *
        (Real.log (6 * N ^ (1 / 8 : ℝ))) ^ G) / (N / (2 * L)) :=
      div_le_div_of_nonneg_left hnum (by positivity) (progression_length_bounds hL hN s).1
    _ = 24 * L * (N ^ (1 / 8 : ℝ) / N) * Real.exp (C * G) *
        (Real.log (6 * N ^ (1 / 8 : ℝ))) ^ G := by field_simp; ring
    _ = _ := by rw [rpow_eighth_div_self hN0]; ring

end LambertDigits.Averages
