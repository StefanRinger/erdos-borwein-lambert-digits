import LambertDigits.Partial.WeightedKernel

/-! # Absolute rational kernel weights on natural source gaps -/

noncomputable section
open Finset LambertDigits.Collision
open scoped BigOperators Classical
namespace LambertDigits.Partial

/-- Paper: prop:res-collision-upper (Proposition 3.4), the already
proved absolute rational weight bound on the positive source-gap type. -/
theorem rationalNaturalPoissonWeightsBound :
    ∃ C : ℝ, 0 < C ∧ ∀ r t : ℕ, 0 < r → 0 < t →
      ∀ μ : ℝ, 0 ≤ μ → ∀ L : ℝ, 1 ≤ L → ∀ S : Finset ℕ,
        (∑ b ∈ S, ‖poissonDifferenceMean μ
          (fun J => kernel L ((J : ℝ) - (r : ℝ) * (b : ℝ) / t))‖) ≤
            (t : ℝ) * C := by
  obtain ⟨C, hC, hbound⟩ := rationalPoissonKernelWeightsBound
  refine ⟨C, hC, ?_⟩
  intro r t hr ht μ hμ L hL S
  calc
    _ = ∑ z ∈ S.image (fun b : ℕ => (b : ℤ)),
        ‖poissonDifferenceMean μ
          (fun J => kernel L ((J : ℝ) - (r : ℝ) * z / t))‖ := by
      rw [sum_image]
      · simp only [Int.cast_natCast]
      · intro a ha b hb hab
        change (a : ℤ) = (b : ℤ) at hab
        exact_mod_cast hab
    _ ≤ _ := hbound r t hr ht μ hμ L hL _

/-- Paper: prop:res-collision-upper (Proposition 3.4), the fixed
mark/phase error is paid after summing the natural-gap kernel weights,
with no factor equal to the number of source gaps. -/
theorem rationalNaturalWeightedError :
    ∃ C : ℝ, 0 < C ∧ ∀ r t : ℕ, 0 < r → 0 < t →
      ∀ μ : ℝ, 0 ≤ μ → ∀ L : ℝ, 1 ≤ L → ∀ S : Finset ℕ,
      ∀ A B : ℕ → ℂ, ∀ ε : ℝ, 0 ≤ ε →
        (∀ b ∈ S, ‖A b - B b‖ ≤ ε) →
        ‖(∑ b ∈ S, A b * poissonDifferenceMean μ
            (fun J => kernel L ((J : ℝ) - (r : ℝ) * (b : ℝ) / t))) -
          (∑ b ∈ S, B b * poissonDifferenceMean μ
            (fun J => kernel L ((J : ℝ) - (r : ℝ) * (b : ℝ) / t)))‖ ≤
          ε * ((t : ℝ) * C) := by
  obtain ⟨C, hC, hweights⟩ := rationalNaturalPoissonWeightsBound
  refine ⟨C, hC, ?_⟩
  intro r t hr ht μ hμ L hL S A B ε hε hAB
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ b ∈ S, ‖A b * poissonDifferenceMean μ
        (fun J => kernel L ((J : ℝ) - (r : ℝ) * (b : ℝ) / t)) -
      B b * poissonDifferenceMean μ
        (fun J => kernel L ((J : ℝ) - (r : ℝ) * (b : ℝ) / t))‖ := norm_sum_le _ _
    _ ≤ ∑ b ∈ S, ε * ‖poissonDifferenceMean μ
        (fun J => kernel L ((J : ℝ) - (r : ℝ) * (b : ℝ) / t))‖ := by
      apply sum_le_sum
      intro b hb
      rw [← sub_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (hAB b hb) (norm_nonneg _)
    _ = ε * ∑ b ∈ S, ‖poissonDifferenceMean μ
        (fun J => kernel L ((J : ℝ) - (r : ℝ) * (b : ℝ) / t))‖ := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hweights r t hr ht μ hμ L hL S) hε

end LambertDigits.Partial
