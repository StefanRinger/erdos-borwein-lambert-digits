import LambertDigits.NumberFields.Binary.Law.WeightedKernel

/-! # Uniform rational kernel bounds for every finite class family

the absolute constant precedes the finite class
type, its weights and means, as well as every arithmetic dataset.
-/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped BigOperators Classical
namespace LambertDigits.NumberFields.Binary.Law.WeightedPoisson

/-- The literal full-source sum, defined before a nonnegativity proof is
supplied. At nonnegative means this is exactly the probability expectation. -/
def rawMean {ι : Type} [Fintype ι] (w : ι → ℕ) (μ : ι → ℝ) (F : ℤ → ℂ) : ℂ :=
  ∑' x : Source ι, (poissonProductWeight (fun bi : Bool × ι => μ bi.2) x : ℂ) *
    F (difference w x)

theorem rawMean_eq_mean {ι : Type} [Fintype ι] (w : ι → ℕ) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (F : ℤ → ℂ) : rawMean w μ F = mean w μ hμ F := rfl

/-- The class-independent absolute bound on natural source gaps. -/
theorem rationalNaturalWeightsBound :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (w : ι → ℕ)
      (μ : ι → ℝ), (∀ i, 0 ≤ μ i) →
      ∀ r t : ℕ, 0 < r → 0 < t → ∀ L : ℝ, 1 ≤ L → ∀ S : Finset ℕ,
        (∑ b ∈ S, ‖rawMean w μ
          (fun J => kernel L ((J : ℝ) - (r : ℝ) * (b : ℝ) / t))‖) ≤
            (t : ℝ) * C := by
  obtain ⟨C, hC, hgrid⟩ := LambertDigits.Partial.rationalKernelNormSumBound
  obtain ⟨C₀, _, hpoint⟩ := kernel_uniform_bound
  refine ⟨C, hC, ?_⟩
  intro ι _ w μ hμ r t hr ht L hL S
  simp_rw [rawMean_eq_mean w μ hμ]
  apply sum_norm_mean_le w μ hμ S _ (fun _ => C₀ / L)
  · intro b hb J
    exact hpoint L (lt_of_lt_of_le zero_lt_one hL) _
  · intro J
    calc
      _ = ∑ z ∈ S.image (fun b : ℕ => (b : ℤ)),
          ‖kernel L ((J : ℝ) - (r : ℝ) * z / t)‖ := by
        rw [sum_image]
        · simp only [Int.cast_natCast]
        · intro a ha b hb hab
          exact Int.ofNat.inj hab
      _ ≤ _ := hgrid r t hr ht L hL _ J

/-- The fixed record error is paid after summing the actual full-source
kernel weights, with no factor counting source gaps. -/
theorem rationalNaturalWeightedError :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (w : ι → ℕ)
      (μ : ι → ℝ), (∀ i, 0 ≤ μ i) →
      ∀ r t : ℕ, 0 < r → 0 < t → ∀ L : ℝ, 1 ≤ L → ∀ S : Finset ℕ,
      ∀ A B : ℕ → ℂ, ∀ ε : ℝ, 0 ≤ ε →
        (∀ b ∈ S, ‖A b - B b‖ ≤ ε) →
        ‖(∑ b ∈ S, A b * rawMean w μ
            (fun J => kernel L ((J : ℝ) - (r : ℝ) * (b : ℝ) / t))) -
          (∑ b ∈ S, B b * rawMean w μ
            (fun J => kernel L ((J : ℝ) - (r : ℝ) * (b : ℝ) / t)))‖ ≤
          ε * ((t : ℝ) * C) := by
  obtain ⟨C, hC, hweights⟩ := rationalNaturalWeightsBound
  refine ⟨C, hC, ?_⟩
  intro ι _ w μ hμ r t hr ht L hL S A B ε hε hAB
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ b ∈ S, ‖A b * rawMean w μ
        (fun J => kernel L ((J : ℝ) - (r : ℝ) * (b : ℝ) / t)) -
      B b * rawMean w μ
        (fun J => kernel L ((J : ℝ) - (r : ℝ) * (b : ℝ) / t))‖ := norm_sum_le _ _
    _ ≤ ∑ b ∈ S, ε * ‖rawMean w μ
        (fun J => kernel L ((J : ℝ) - (r : ℝ) * (b : ℝ) / t))‖ := by
      apply sum_le_sum
      intro b hb
      rw [← sub_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (hAB b hb) (norm_nonneg _)
    _ = ε * ∑ b ∈ S, ‖rawMean w μ
        (fun J => kernel L ((J : ℝ) - (r : ℝ) * (b : ℝ) / t))‖ := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hweights ι w μ hμ r t hr ht L hL S) hε

#print axioms rationalNaturalWeightedError
end LambertDigits.NumberFields.Binary.Law.WeightedPoisson
