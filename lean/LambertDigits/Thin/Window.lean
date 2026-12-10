import LambertDigits.Thin.Series

/-!
# The geometric window bound (9.6)
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin
open LambertDigits.Applications.Classical LambertDigits.Averages

/-- The precise linear majorant has sum N + 2 in base two. -/
theorem hasSum_linear_half_window (N : ℕ) :
    HasSum (fun i : ℕ => ((N : ℝ) + i + 1) / (2 : ℝ) ^ (i + 1)) ((N : ℝ) + 2) := by
  have hgeo : HasSum (fun i : ℕ => 1 / (2 : ℝ) ^ (i + 1)) 1 := by
    have hg := (summable_one_div_base_pow (B := 2) (by decide)).hasSum
    rw [tsum_one_div_base_pow (by decide : 2 ≤ 2)] at hg
    norm_num at hg
    simpa only [one_div] using hg
  have h := hasSum_half_prefix_kernel.add (hgeo.mul_left ((N : ℝ) - 1))
  convert h using 1
  · funext i
    ring
  · ring

theorem summable_abs_windowSeries {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : IsThin c) (N : ℕ) :
    Summable (fun i : ℕ => |(LambertDigits.Pisot.Geometry.fullDivisorSum c (N + i + 1) : ℝ)| /
      (B : ℝ) ^ (i + 1)) := by
  simpa only [Real.norm_eq_abs, abs_div, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg B : (0 : ℝ) ≤ B)]
    using (summable_windowSeries hB hc N).norm

/-- The second inequality in (9.6), with the exact constant N + 2. -/
theorem abs_window_sum_le {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : IsThin c) (N : ℕ) :
    (∑' i : ℕ, |(LambertDigits.Pisot.Geometry.fullDivisorSum c (N + i + 1) : ℝ)| /
      (B : ℝ) ^ (i + 1)) ≤ reciprocalCoeffMass c * ((N : ℝ) + 2) := by
  have hbound (i : ℕ) : |(LambertDigits.Pisot.Geometry.fullDivisorSum c (N + i + 1) : ℝ)| /
      (B : ℝ) ^ (i + 1) ≤
        reciprocalCoeffMass c * (((N : ℝ) + i + 1) / (2 : ℝ) ^ (i + 1)) := by
    calc
      _ ≤ (reciprocalCoeffMass c * (N + i + 1 : ℕ)) / (B : ℝ) ^ (i + 1) :=
        div_le_div_of_nonneg_right (abs_fullDivisorSum_le_mass_mul hc _) (by positivity)
      _ ≤ (reciprocalCoeffMass c * (N + i + 1 : ℕ)) / (2 : ℝ) ^ (i + 1) := by
        apply div_le_div_of_nonneg_left
          (mul_nonneg (reciprocalCoeffMass_nonneg c) (Nat.cast_nonneg _)) (by positivity)
        exact_mod_cast Nat.pow_le_pow_left hB (i + 1)
      _ = _ := by push_cast; ring
  calc
    _ ≤ ∑' i : ℕ, reciprocalCoeffMass c *
        (((N : ℝ) + i + 1) / (2 : ℝ) ^ (i + 1)) :=
      (summable_abs_windowSeries hB hc N).tsum_le_tsum hbound
        ((hasSum_linear_half_window N).summable.mul_left (reciprocalCoeffMass c))
    _ = _ := by rw [tsum_mul_left, (hasSum_linear_half_window N).tsum_eq]

theorem abs_windowSeries_le {B : ℕ} (hB : 2 ≤ B)
    {c : ℕ → ℤ} (hc : IsThin c) (N : ℕ) :
    |windowSeries B c N| ≤ reciprocalCoeffMass c * ((N : ℝ) + 2) := by
  have h : |windowSeries B c N| ≤ ∑' i : ℕ,
      |(LambertDigits.Pisot.Geometry.fullDivisorSum c (N + i + 1) : ℝ)| / (B : ℝ) ^ (i + 1) := by
    simpa only [windowSeries, arithmeticTail, Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg B : (0 : ℝ) ≤ B)] using
        norm_tsum_le_tsum_norm (summable_windowSeries hB hc N).norm
  exact h.trans (abs_window_sum_le hB hc N)

end LambertDigits.Thin
