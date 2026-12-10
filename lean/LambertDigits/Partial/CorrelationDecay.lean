import LambertDigits.Partial.Assumptions
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform decay after summing the short source gaps -/

noncomputable section
open Filter LambertDigits.Correlation.Interface
open scoped BigOperators Classical Topology
namespace LambertDigits.Partial

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the actual logarithmic scale diverges.
-/
theorem lambdaTendsto : Tendsto lam atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

/-- Paper: thm:res-partial (Theorem 3.19(ii)), the rounded range has quadratic size.
-/
theorem shortGapRadiusEventuallyLe :
    ∀ᶠ X : ℝ in atTop, shortGapRadius X ≤ 3 * lam X ^ (2 : ℕ) := by
  filter_upwards [lambdaTendsto.eventually_ge_atTop 1] with X hlam
  have hh := Nat.ceil_lt_add_one (show 0 ≤ 2 * lam X ^ (2 : ℕ) by positivity)
  change shortGapRadius X < 2 * lam X ^ (2 : ℕ) + 1 at hh
  nlinarith

/-- Paper: prop:partial-import (Proposition C.1), the exponential AS error
is genuinely `o(lambda^(-2))`, before any frequencies or gaps are selected. -/
theorem exponentialErrorWeightedTendsto {a : ℝ} (ha : 0 < a) (C : ℝ) :
    Tendsto (fun X => lam X ^ (2 : ℕ) *
      (C * Real.exp (-(a * Real.sqrt (lam X))))) atTop (𝓝 0) := by
  have hs : Tendsto (fun X => Real.sqrt (lam X)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp lambdaTendsto
  have ht : Tendsto (fun X => C * ((Real.sqrt (lam X)) ^ (4 : ℝ) *
      Real.exp (-a * Real.sqrt (lam X)))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 a ha).comp hs).const_mul C
  apply ht.congr'
  filter_upwards [lambdaTendsto.eventually_ge_atTop 0] with X hlam
  simp only [Real.rpow_ofNat]
  rw [show Real.sqrt (lam X) ^ (4 : ℕ) = lam X ^ (2 : ℕ) by
    calc
      Real.sqrt (lam X) ^ (4 : ℕ) = (Real.sqrt (lam X) ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
      _ = lam X ^ (2 : ℕ) := by rw [Real.sq_sqrt hlam]]
  simp only [neg_mul]
  ring

/-- Paper: thm:res-partial (Theorem 3.19(ii)), all the literal short gaps
fit the uniform exponential AS range after one common threshold.
-/
theorem shortGapRadiusEventuallyLeExponential {a : ℝ} (ha : 0 < a) :
    ∀ᶠ X : ℝ in atTop, shortGapRadius X ≤ Real.exp (a * Real.sqrt (lam X)) := by
  have ht : Tendsto (fun X => shortGapRadius X *
      Real.exp (-(a * Real.sqrt (lam X)))) atTop (𝓝 0) := by
    apply squeeze_zero'
      (Eventually.of_forall fun X =>
        mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
    · filter_upwards [shortGapRadiusEventuallyLe] with X hX
      exact mul_le_mul_of_nonneg_right hX (Real.exp_pos _).le
    · simpa only [mul_assoc, mul_comm, mul_left_comm] using
        exponentialErrorWeightedTendsto ha 3
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with X hX
  rw [Real.exp_neg] at hX
  exact ((mul_inv_lt_iff₀ (Real.exp_pos _)).mp hX).le.trans_eq (one_mul _)

/-- Paper: prop:half-import (Proposition E.16(i)), making a given common
error nonnegative preserves its exact weighted little-o limit. -/
theorem absoluteErrorWeightedTendsto {error : ℝ → ℝ}
    (herror : Tendsto (fun X => lam X ^ (2 : ℕ) * error X) atTop (𝓝 0)) :
    Tendsto (fun X => lam X ^ (2 : ℕ) * |error X|) atTop (𝓝 0) := by
  have ht := herror.abs
  simpa only [abs_zero, abs_mul, abs_pow, sq_abs] using ht

/-- Paper: thm:res-partial (Theorem 3.19(ii)), a common `o(lambda^(-2))`
error remains negligible after summing any `O(lambda^2)` family. The finite
sets, summands, and hence the selected gaps may all vary with the scale.
-/
theorem shortGapSumTendstoZero {ι : Type*} (S : ℝ → Finset ι)
    (F : ℝ → ι → ℂ) (error : ℝ → ℝ) (C : ℝ)
    (herror : ∀ᶠ X : ℝ in atTop, 0 ≤ error X)
    (hdecay : Tendsto (fun X => lam X ^ (2 : ℕ) * error X) atTop (𝓝 0))
    (hcard : ∀ᶠ X : ℝ in atTop, ((S X).card : ℝ) ≤ C * lam X ^ (2 : ℕ))
    (hbound : ∀ᶠ X : ℝ in atTop, ∀ i ∈ S X, ‖F X i‖ ≤ error X) :
    Tendsto (fun X => ∑ i ∈ S X, F X i) atTop (𝓝 0) := by
  classical
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun X => norm_nonneg _)
  · filter_upwards [herror, hcard, hbound] with X he hc hb
    calc
      ‖∑ i ∈ S X, F X i‖ ≤ ∑ i ∈ S X, ‖F X i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ S X, error X := Finset.sum_le_sum hb
      _ = ((S X).card : ℝ) * error X := by simp
      _ ≤ (C * lam X ^ (2 : ℕ)) * error X :=
        mul_le_mul_of_nonneg_right hc he
      _ = C * (lam X ^ (2 : ℕ) * error X) := by ring
  · simpa only [mul_zero] using hdecay.const_mul C

end LambertDigits.Partial
