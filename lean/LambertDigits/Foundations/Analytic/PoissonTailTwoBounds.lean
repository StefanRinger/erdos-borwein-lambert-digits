import LambertDigits.Collision.PoissonWeights
import LambertDigits.Collision.PoissonKernelMean

/-!
# Finite norm sums with central and global Poisson bounds

The existing phase-rotation argument for finite norms is applied to
separate central and global estimates under the actual Poisson difference
law. No independence between a remainder and the Poisson variable is used.
-/

noncomputable section
open Finset LambertDigits.Collision
open scoped Classical BigOperators

namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: eq:res-kernel-gap-tail (Equation C.13), finite Jensen with
separate central and global bounds for the actual Poisson difference law. -/
theorem poissonFiniteNormSumTwoBounds {μ h a B : ℝ} (hμ : 0 ≤ μ)
    (ha : 0 ≤ a) (hB : 0 ≤ B) {I : Type} (S : Finset I)
    (F : I → ℤ → ℂ) (M : I → ℝ)
    (hF : ∀ i ∈ S, ∀ j, ‖F i j‖ ≤ M i)
    (hglobal : ∀ j, (∑ i ∈ S, ‖F i j‖) ≤ B)
    (hcentral : ∀ j : ℤ, |(j : ℝ)| ≤ h → (∑ i ∈ S, ‖F i j‖) ≤ a) :
    (∑ i ∈ S, ‖poissonDifferenceMean μ (F i)‖) ≤
      a + B * poissonDifferenceTail μ h := by
  choose c hc he using fun i : I =>
    Complex.exists_norm_eq_mul_self (poissonDifferenceMean μ (F i))
  have htest (i : I) (hi : i ∈ S) (j : ℤ) : ‖c i * F i j‖ ≤ M i := by
    rw [norm_mul, hc, one_mul]
    exact hF i hi j
  have hsum (j : ℤ) :
      ‖∑ i ∈ S, c i * F i j‖ ≤ ∑ i ∈ S, ‖F i j‖ := by
    calc
      _ ≤ ∑ i ∈ S, ‖c i * F i j‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_mul, hc, one_mul]
  have hh := poisson_difference_mean_two_bounds hμ ha hB
    (fun j => ∑ i ∈ S, c i * F i j)
    (fun j => (hsum j).trans (hglobal j))
    (fun j hj => (hsum j).trans (hcentral j hj))
  rw [poisson_difference_mean_finset_sum hμ S (fun i j => c i * F i j) M htest] at hh
  simp_rw [poisson_difference_mean_const_mul] at hh
  have hs : (∑ i ∈ S, c i * poissonDifferenceMean μ (F i)) =
      ((∑ i ∈ S, ‖poissonDifferenceMean μ (F i)‖ : ℝ) : ℂ) := by
    push_cast
    apply sum_congr rfl
    intro i hi
    exact (he i).symm
  rw [hs, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg (fun i hi => norm_nonneg _))] at hh
  exact hh

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.poissonFiniteNormSumTwoBounds
