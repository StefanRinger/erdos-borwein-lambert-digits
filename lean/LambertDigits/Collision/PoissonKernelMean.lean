import LambertDigits.Collision.PoissonSymmetry
import LambertDigits.Collision.PoissonExpectation
import LambertDigits.Collision.KernelNatDistances

/-!
# From pointwise kernel grids to the actual Poisson expectation

The expectation space remains the
full product law on ℕ×ℕ. One tail event controls the truncation loss;
the grid sum is bounded independently of its length.
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

/-- The finite symmetric grid sum is uniformly bounded everywhere. -/
theorem kernelSymmetricSum_norm_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ K : ℕ, ∀ J : ℤ,
      ‖kernelSymmetricSum L K J‖ ≤ C := by
  obtain ⟨C₀, hC₀, hnull⟩ := kernel_uniform_bound
  obtain ⟨C₁, hC₁, hsum⟩ := kernel_nat_finset_norm_bound
  refine ⟨C₀ + 2 * C₁, by positivity, ?_⟩
  intro L hL K J
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hzero : ‖kernel L J‖ ≤ C₀ := (hnull L hLp J).trans (div_le_self hC₀.le hL)
  have hminus : (∑ b ∈ Icc 1 K, ‖kernel L ((J : ℝ) - (b : ℝ))‖) ≤ C₁ := by
    simpa only [Int.cast_sub, Int.cast_natCast] using hsum L hL (Icc 1 K) J
  have hplus := hsum L hL (Icc 1 K) (-J)
  have he (b : ℕ) : kernel L (((-J - (b : ℤ) : ℤ) : ℝ)) =
      kernel L ((J : ℝ) + (b : ℝ)) := by
    rw [Int.cast_sub, Int.cast_neg, Int.cast_natCast,
      show -(J : ℝ) - (b : ℝ) = -((J : ℝ) + (b : ℝ)) by ring, kernel_even]
  simp_rw [he] at hplus
  calc
    ‖kernelSymmetricSum L K J‖ ≤ ‖kernel L J‖ +
        ‖∑ b ∈ Icc 1 K, (kernel L ((J : ℝ) - (b : ℝ)) +
          kernel L ((J : ℝ) + (b : ℝ)))‖ := norm_add_le _ _
    _ ≤ ‖kernel L J‖ + ∑ b ∈ Icc 1 K,
        ‖kernel L ((J : ℝ) - (b : ℝ)) + kernel L ((J : ℝ) + (b : ℝ))‖ :=
      add_le_add le_rfl (norm_sum_le _ _)
    _ ≤ C₀ + ∑ b ∈ Icc 1 K,
        (‖kernel L ((J : ℝ) - (b : ℝ))‖ + ‖kernel L ((J : ℝ) + (b : ℝ))‖) :=
      add_le_add hzero (sum_le_sum (fun b hb => norm_add_le _ _))
    _ = C₀ + ((∑ b ∈ Icc 1 K, ‖kernel L ((J : ℝ) - (b : ℝ))‖) +
        ∑ b ∈ Icc 1 K, ‖kernel L ((J : ℝ) + (b : ℝ))‖) := by rw [sum_add_distrib]
    _ ≤ C₀ + 2 * C₁ := by linarith

/-- An expectation estimate with a small central bound and a fixed global
bound. The tail is the actual tail already established. -/
theorem poisson_difference_mean_two_bounds {μ h a B : ℝ} (hμ : 0 ≤ μ)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (F : ℤ → ℂ)
    (hglobal : ∀ J, ‖F J‖ ≤ B)
    (hcentral : ∀ J : ℤ, |(J : ℝ)| ≤ h → ‖F J‖ ≤ a) :
    ‖poissonDifferenceMean μ F‖ ≤ a + B * poissonDifferenceTail μ h := by
  have htail : Summable (fun nm : ℕ × ℕ =>
      if h < |poissonDifference nm| then poissonPairMass μ nm else 0) := by
    convert (poisson_pair_mass_has_sum hμ).summable.indicator
      {nm : ℕ × ℕ | h < |poissonDifference nm|} using 1 <;> rfl
  have hsum : HasSum (fun nm : ℕ × ℕ => poissonPairMass μ nm * a +
      B * (if h < |poissonDifference nm| then poissonPairMass μ nm else 0))
      (a + B * poissonDifferenceTail μ h) := by
    simpa only [one_mul, poissonDifferenceTail] using
      ((poisson_pair_mass_has_sum hμ).mul_right a).add (htail.hasSum.mul_left B)
  change ‖∑' nm : ℕ × ℕ, (poissonPairMass μ nm : ℂ) * F ((nm.2 : ℤ) - nm.1)‖ ≤ _
  apply tsum_of_norm_bounded hsum
  intro nm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (poisson_pair_mass_nonneg hμ nm)]
  have hmass := poisson_pair_mass_nonneg hμ nm
  by_cases hbad : h < |poissonDifference nm|
  · rw [if_pos hbad]
    have hh := mul_le_mul_of_nonneg_left (hglobal ((nm.2 : ℤ) - nm.1)) hmass
    nlinarith [mul_nonneg hmass ha]
  · rw [if_neg hbad, mul_zero, add_zero]
    have hgood : |(((nm.2 : ℤ) - nm.1 : ℤ) : ℝ)| ≤ h := by
      simpa only [Int.cast_sub, Int.cast_natCast, poissonDifference] using not_lt.mp hbad
    exact mul_le_mul_of_nonneg_left (hcentral _ hgood) hmass

/-- The ratio of kernel width to collision window tends to zero. -/
theorem L₀_div_H_tendsto : Tendsto (fun X => L₀ X / (H X : ℝ)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun X => 1 / lambda X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop lambda_tendsto
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [lambda_tendsto.eventually_ge_atTop 0] with X hlam
    exact div_nonneg (rpow_nonneg hlam _) (Nat.cast_nonneg _)
  · filter_upwards [lambda_tendsto.eventually_ge_atTop 1] with X hlam
    have hlam0 : 0 < lambda X := by linarith
    have hH : lambda X ^ (2 : ℕ) ≤ (H X : ℝ) := Nat.le_ceil _
    have hL : L₀ X ≤ lambda X := rpow_le_self_of_one_le hlam (by norm_num : (1 / 4 : ℝ) ≤ 1)
    calc
      L₀ X / (H X : ℝ) ≤ L₀ X / lambda X ^ (2 : ℕ) :=
        div_le_div_of_nonneg_left (rpow_nonneg (by linarith) _) (sq_pos_of_pos hlam0) hH
      _ ≤ lambda X / lambda X ^ (2 : ℕ) :=
        div_le_div_of_nonneg_right hL (sq_nonneg _)
      _ = 1 / lambda X := by field_simp

#print axioms kernelSymmetricSum_norm_bound
#print axioms poisson_difference_mean_two_bounds
#print axioms L₀_div_H_tendsto

end LambertDigits.Collision
