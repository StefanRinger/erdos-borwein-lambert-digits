import LambertDigits.Collision.PoissonWeights
import LambertDigits.Collision.PeriodicMean
import LambertDigits.Collision.PoissonDifferenceRates

/-!
# Fixed mark approximation after absolute weight summation

The inner u average is retained while
the mark is truncated at a fixed K. The error is multiplied by the
entire absolute Poisson kernel mass.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

def poissonKernelWeight (X u : ℝ) (b : ℕ) : ℂ :=
  poissonDifferenceMean (LambertDigits.Arithmetic.Model.ModelImport.mean (twoShiftPrimeWindow X u))
    (fun J => kernel (L₀ X) ((J : ℝ) - (b : ℝ)))

def marksPoissonSum (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (X u : ℝ) : ℂ :=
  ∑ b ∈ Icc 1 (H X), poissonKernelWeight X u b * (truePairMarkAverage R γ b u : ℂ)

def periodicMarksPoissonSum (K R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    (X u : ℝ) : ℂ :=
  ∑ b ∈ Icc 1 (H X), poissonKernelWeight X u b * (periodicPairMarkAverage K R γ b u : ℂ)

def periodsDensityPoissonSum (K R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    (X u : ℝ) : ℂ :=
  ∑ b ∈ Icc 1 (H X), poissonKernelWeight X u b * (periodicPairClassDensity K R γ b : ℂ)

theorem poisson_kernel_weight_norm_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ X u : ℝ, 1 ≤ L₀ X →
      (∑ b ∈ Icc 1 (H X), ‖poissonKernelWeight X u b‖) ≤ C := by
  obtain ⟨C, hC, hw⟩ := poisson_kernel_weights_bound
  refine ⟨C, hC, ?_⟩
  intro X u hL
  exact hw _ (LambertDigits.Arithmetic.Model.ModelImport.mean_nonneg _) _ hL _

theorem marks_poisson_sum_periodic_error {K : ℕ} (hK : 1 ≤ K) (R : ℕ)
    (γ : LambertDigits.Digits.Laws.OddResidue R) {X u : ℝ} (hu : 1 ≤ u) (hH : (H X : ℝ) ≤ u) :
    ‖marksPoissonSum R γ X u - periodicMarksPoissonSum K R γ X u‖ ≤
      (6 / (K : ℝ)) * ∑ b ∈ Icc 1 (H X), ‖poissonKernelWeight X u b‖ := by
  apply weighted_pairMarkAverage_periodic_error hK R γ (Icc 1 (H X))
    (poissonKernelWeight X u) hu
  intro b hb
  exact (by exact_mod_cast (mem_Icc.mp hb).2 : (b : ℝ) ≤ H X).trans hH

theorem periodic_marks_poisson_sum_density_error (K R : ℕ)
    (γ : LambertDigits.Digits.Laws.OddResidue R) {X u : ℝ} (hu : 1 ≤ u) :
    ‖periodicMarksPoissonSum K R γ X u - periodsDensityPoissonSum K R γ X u‖ ≤
      ((2 * (LambertDigits.Digits.Laws.markPeriod K : ℝ) + 1) / u) *
        ∑ b ∈ Icc 1 (H X), ‖poissonKernelWeight X u b‖ := by
  have hup : 0 < u := lt_of_lt_of_le zero_lt_one hu
  apply weighted_complex_error_le
  · positivity
  · intro b hb
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact periodicPairMarkAverage_density_error K R γ b hu

#print axioms poisson_kernel_weight_norm_sum_bound
#print axioms marks_poisson_sum_periodic_error
#print axioms periodic_marks_poisson_sum_density_error

end LambertDigits.Collision
