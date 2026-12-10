import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.WeightedMatrixTest

noncomputable section
open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: as:directed, the weighted row estimate tests
two unrelated bounded vectors, with the original constant.
-/
theorem weightedMatrixBilinearUniform {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℂ) (g : V → ℝ) (R G : ℝ)
    (hg : ∀ i, 0 < g i) (hR : 0 ≤ R) (hGnonneg : 0 ≤ G)
    (v w : EuclideanSpace ℂ V)
    (hv : ∀ i, ‖v i‖ ≤ g i) (hw : ∀ i, ‖w i‖ ≤ g i)
    (hrow : ∀ i, v i ≠ 0 → ∑ k, ‖A i k‖ * g k / g i ≤ R)
    (hG : ∀ i, v i ≠ 0 → (g i)^2 ≤ G) :
    ‖inner ℂ v (matrixOperator A w)‖ ≤ Fintype.card V * R * G := by
  rw [PiLp.inner_apply]
  apply (norm_sum_le _ _).trans
  calc
    (∑ i, ‖inner ℂ (v i) (matrixOperator A w i)‖) ≤ ∑ _i : V, R*G := by
      apply sum_le_sum
      intro i _
      by_cases hi : v i = 0
      · simpa only [hi,inner_zero_left,norm_zero] using mul_nonneg hR hGnonneg
      · calc
          _ ≤ ‖v i‖ * ‖matrixOperator A w i‖ := norm_inner_le_norm _ _
          _ ≤ g i * (∑ k, ‖A i k‖ * g k) := by
            apply mul_le_mul (hv i) _ (norm_nonneg _) (hg i).le
            rw [matrixOperator_apply]
            apply (norm_sum_le _ _).trans
            exact sum_le_sum (fun k _ => by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (hw k) (norm_nonneg _))
          _ = (∑ k, ‖A i k‖ * g k / g i) * (g i)^2 := by
            rw [← sum_div]
            field_simp [(hg i).ne']
          _ ≤ R * (g i)^2 := mul_le_mul_of_nonneg_right (hrow i hi) (sq_nonneg _)
          _ ≤ R*G := mul_le_mul_of_nonneg_left (hG i hi) hR
    _ = _ := by simp; ring

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.weightedMatrixBilinearUniform
