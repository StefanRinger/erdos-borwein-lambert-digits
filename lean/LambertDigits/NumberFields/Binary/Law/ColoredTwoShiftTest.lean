import LambertDigits.NumberFields.Binary.Law.ColoredTwoShiftModel

/-! # The unmarked weighted two-site test with exact rounding cost

the original source normalization adds only `M/u`.
-/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped BigOperators Topology Classical
namespace LambertDigits.NumberFields.Binary.Law
variable {ι : Type} [Fintype ι]

theorem colored_test_uniform :
    ∀ᶠ X : ℝ in atTop, ∀ color : ℕ → ι, ∀ weight : ι → ℕ,
      ∀ u ∈ Set.Icc (Real.sqrt X) X, ∀ b : ℕ, 1 ≤ b → b ≤ H X →
      ∀ (F : ℤ → ℂ) (M : ℝ), (∀ j, ‖F j‖ ≤ M) →
        ‖sourcesMean u (fun n => F
            (weightedWindowDifference (twoShiftPrimeWindow X u) color weight n b)) -
          WeightedPoisson.mean weight (coloredMeans (twoShiftPrimeWindow X u) color)
            (colored_means_nonneg _ _) F‖ ≤ 16 * M / lambda X ^ 4 + M / u := by
  filter_upwards [colored_periodic_test_uniform (ι := ι) (by decide : 0 < 1),
    Real.tendsto_sqrt_atTop.eventually_ge_atTop 1] with X htest hsize
  intro color weight u hu b hb hbH F M hF
  have hu1 : 1 ≤ u := hsize.trans hu.1
  have hM : 0 ≤ M := (norm_nonneg (F 0)).trans (hF 0)
  let Z := WeightedPoisson.mean weight (coloredMeans (twoShiftPrimeWindow X u) color)
    (colored_means_nonneg _ _) F
  have hz : ‖Z‖ ≤ M := WeightedPoisson.norm_mean_le _ _ _ _ hF
  have hh := htest color weight u hu b hb hbH (fun _ => 1)
    (by intro n; simp) (by intro n; rfl) F M hF
  simp only [one_mul] at hh
  have hone : sourcesMean u (fun _ : ℕ => (1 : ℂ)) =
      ((((sample u).card : ℝ) / u : ℝ) : ℂ) := by
    simp [sourcesMean]
  have hround : ‖sourcesMean u (fun _ : ℕ => (1 : ℂ)) * Z - Z‖ ≤ M / u := by
    rw [hone]
    have h := norm_rescaled_difference (sample_normalization_factor hu1).1
      (show ‖Z - Z‖ ≤ (0 : ℝ) by simp) hz
    simp only [mul_zero, zero_add] at h
    exact h.trans ((mul_le_mul_of_nonneg_right
      (sample_normalization_factor hu1).2.2 hM).trans_eq (by ring))
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (sourcesMean u (fun _ : ℕ => 1) * Z) _).trans (add_le_add hh hround)

#print axioms colored_test_uniform
end LambertDigits.NumberFields.Binary.Law
