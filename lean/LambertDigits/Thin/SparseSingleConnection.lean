import LambertDigits.Thin.SparseCoordinates
import LambertDigits.Thin.SparseFirstMean
import LambertDigits.Thin.SparseSecondEvents

/-!
# Substituting the four single-element bounds into the actual events

The geometric window bounds are translated into precisely the coordinate
hypotheses needed. The right-hand sides are the named expressions in the
final finite summation.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin
open LambertDigits.Applications.Classical LambertDigits.Averages

/-- The first single-element bound at the fully constructed window. -/
theorem sparse_first_shift_bound_of_window_bounds {a b M z T X L₁ L₂ : ℕ}
    (ha : 0 < a) (hM : 0 < M) (hT : 0 < T)
    (hcoords : ∀ w ∈ sparseInitialSample M z T,
      ∀ σ ∈ allowedSigma M z (sparseInitialPosition b M z w),
        ∀ t' ∈ Icc (1 : ℤ) (T : ℤ),
          SparseWindowBounds b X L₁ L₂ (sparseInitialPosition b M z w)
            (sparseNextPosition M (smallPrimeProduct z) (sparseInitialPosition b M z w) σ t'))
    {i : ℤ} (hi : i ∈ sparseWindowOffsets L₁ L₂) :
    sparseProbability b M z T (fun N _ => (a : ℤ) ∣ N + i) ≤
      sparseFirstShiftBound a b z T X i := by
  have hfirst := sparse_first_coordinates_of_window_bounds hM hT hcoords
  exact sparse_first_shift_probability_le ha hM hT i (fun w hw => (hfirst w hw).2 i hi)

/-- The second single-element bound at the fully constructed center. -/
theorem sparse_first_center_bound_of_window_bounds {a b M z T X L₁ L₂ : ℕ}
    (ha : 0 < a) (hM : 0 < M) (hT : 0 < T)
    (hcoords : ∀ w ∈ sparseInitialSample M z T,
      ∀ σ ∈ allowedSigma M z (sparseInitialPosition b M z w),
        ∀ t' ∈ Icc (1 : ℤ) (T : ℤ),
          SparseWindowBounds b X L₁ L₂ (sparseInitialPosition b M z w)
            (sparseNextPosition M (smallPrimeProduct z) (sparseInitialPosition b M z w) σ t')) :
    sparseProbability b M z T (fun N _ => (a : ℤ) ∣ N) ≤
      sparseFirstCenterBound a b z T X := by
  have hfirst := sparse_first_coordinates_of_window_bounds hM hT hcoords
  exact sparse_first_center_probability_le ha hM hT (fun w hw => (hfirst w hw).1)

/-- The third single-element bound with the actual endpoint 2X. -/
theorem sparse_second_shift_bound_of_window_bounds {a b M z T X L₁ L₂ : ℕ}
    (ha : 0 < a) (hM : 0 < M) (hT : 0 < T)
    (hcoords : ∀ w ∈ sparseInitialSample M z T,
      ∀ σ ∈ allowedSigma M z (sparseInitialPosition b M z w),
        ∀ t' ∈ Icc (1 : ℤ) (T : ℤ),
          SparseWindowBounds b X L₁ L₂ (sparseInitialPosition b M z w)
            (sparseNextPosition M (smallPrimeProduct z) (sparseInitialPosition b M z w) σ t'))
    {i : ℤ} (hi : i ∈ sparseWindowOffsets L₁ L₂) :
    sparseProbability b M z T (fun _ N' => (a : ℤ) ∣ N' + i) ≤
      sparseSecondShiftBound a b M z T X i := by
  have hsecond := sparse_second_coordinates_of_window_bounds hcoords
  exact sparseProbability_next_shift_divisibility_le ha hM hT i
    (fun w hw σ hσ t' ht' => (hsecond w hw σ hσ t' ht').2 i hi)

/-- The fourth single-element bound with the roughness indicator and endpoint X. -/
theorem sparse_second_center_bound_of_window_bounds {a b M z T X L₁ L₂ : ℕ}
    (ha : 0 < a) (hM : 0 < M) (hT : 0 < T)
    (hcoords : ∀ w ∈ sparseInitialSample M z T,
      ∀ σ ∈ allowedSigma M z (sparseInitialPosition b M z w),
        ∀ t' ∈ Icc (1 : ℤ) (T : ℤ),
          SparseWindowBounds b X L₁ L₂ (sparseInitialPosition b M z w)
            (sparseNextPosition M (smallPrimeProduct z) (sparseInitialPosition b M z w) σ t')) :
    sparseProbability b M z T (fun _ N' => (a : ℤ) ∣ N') ≤
      sparseSecondCenterBound a b M z T X := by
  have hsecond := sparse_second_coordinates_of_window_bounds hcoords
  exact sparseProbability_next_divisibility_le ha hM hT
    (fun w hw σ hσ t' ht' => (hsecond w hw σ hσ t' ht').1)

/-- The full finite probability upper bound, proved using all four
single-element interfaces and without named proof obligations. -/
theorem sparseBadProbabilitySum_le_rhs_of_window_bounds (c : ℕ → ℤ)
    {b M z T X L₁ L₂ : ℕ} (hM : 0 < M) (hT : 0 < T)
    (hcoords : ∀ w ∈ sparseInitialSample M z T,
      ∀ σ ∈ allowedSigma M z (sparseInitialPosition b M z w),
        ∀ t' ∈ Icc (1 : ℤ) (T : ℤ),
          SparseWindowBounds b X L₁ L₂ (sparseInitialPosition b M z w)
            (sparseNextPosition M (smallPrimeProduct z) (sparseInitialPosition b M z w) σ t')) :
    sparseBadProbabilitySum c b M z T L₁ L₂ ≤
      sparseRhsSum (residualPrefix c M (2 * X)) b M z T X L₁ L₂ := by
  apply (sparseBadProbabilitySum_le_individual c b M z T X L₁ L₂ hcoords).trans
  apply sparseIndividualProbabilitySum_le_rhs
  · intro a ha i hi
    exact sparse_first_shift_bound_of_window_bounds
      (residualPrefix_residual ha).1 hM hT hcoords hi
  · intro a ha
    exact sparse_first_center_bound_of_window_bounds
      (residualPrefix_residual (mem_of_mem_erase ha)).1 hM hT hcoords
  · intro a ha i hi
    exact sparse_second_shift_bound_of_window_bounds
      (residualPrefix_residual ha).1 hM hT hcoords hi
  · intro a ha
    exact sparse_second_center_bound_of_window_bounds
      (residualPrefix_residual ha).1 hM hT hcoords

/-- The right-hand side at the paper's actual external K parameters. -/
def residualRhsSum (B q : ℕ) (c : ℕ → ℤ) (K : ℕ) : ℝ :=
  let b := residualMinimum c K
  let M := supportLcm c K
  let z := sparseSmallPrimeCutoff b
  let T := sparseSampleLength b M (smallPrimeProduct z)
  let X := residualUpperPosition c K
  sparseRhsSum (residualPrefix c M (2 * X)) b M z T X
    (residualFirstLength B q c K) (residualSecondLength B q c K)

/-- The upper-bound interface for the final limiting contradiction. -/
theorem eventually_residualBadProbabilitySum_le_rhs {B : ℕ} (hB : 2 ≤ B) (q : ℕ)
    {c : ℕ → ℤ} (hinf : Set.Infinite {a : ℕ | c a ≠ 0})
    (hS : HasSparseSupport {a : ℕ | c a ≠ 0}) :
    ∀ᶠ K : ℕ in atTop, residualBadProbabilitySum B q c K ≤ residualRhsSum B q c K := by
  filter_upwards [eventually_residual_sample_window_bounds hB q hinf hS] with K hK
  have hT : 0 < sparseSampleLength (residualMinimum c K) (supportLcm c K)
      (smallPrimeProduct (sparseSmallPrimeCutoff (residualMinimum c K))) := by
    unfold sparseSampleLength sparseScale
    exact pow_pos (mul_pos (mul_pos (mul_pos (by norm_num) (residualMinimum_pos hinf K))
      (supportLcm_pos c K)) (smallPrimeProduct_pos _)) _
  exact sparseBadProbabilitySum_le_rhs_of_window_bounds c (supportLcm_pos c K) hT hK

#print axioms sparseBadProbabilitySum_le_rhs_of_window_bounds
#print axioms eventually_residualBadProbabilitySum_le_rhs

end LambertDigits.Thin
