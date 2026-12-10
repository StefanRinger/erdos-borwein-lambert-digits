import LambertDigits.Applications.Extensions.ThinLambertKernels
import LambertDigits.Applications.Extensions.ThinPisot
import LambertDigits.Pisot.Twist.PrimeLambert
import LambertDigits.Pisot.Twist.PeriodicFactors

/-! Literal thin changes of arbitrary natural index
sets, including zero, one and every even composite index. Series use only
positive indices, so a possible element zero contributes nothing. -/
noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Twist
open scoped BigOperators Classical Topology symmDiff
namespace LambertDigits.Applications.Extensions

/-- Paper: cor:prime-index (Corollary 9.18), the signed actual index change.
-/
def indexDifference (A P : Set ℕ) (n : ℕ) : ℤ :=
  integerSetIndicator A n - integerSetIndicator P n

/-- Paper: cor:prime-index (Corollary 9.18), no artificial support or
parity restriction is introduced into the changed index set.
-/
theorem indexDifferenceBound (A P : Set ℕ) (n : ℕ) :
    |(indexDifference A P n : ℝ)| ≤ 1 := by
  rw [indexDifference, integerSetIndicator_sub_abs]
  split_ifs <;> norm_num

/-- Paper: cor:prime-index (Corollary 9.18), the paper's exact symmetric
difference hypothesis is the reciprocal absolute coefficient condition.
-/
theorem indexDifferenceThin (A P : Set ℕ)
    (hthin : Summable (fun n : ℕ => if n ∈ A ∆ P then (n : ℝ)⁻¹ else 0)) :
    Summable (fun n : ℕ => |(indexDifference A P n : ℝ)| / n) :=
  summable_integerSetIndicator_sub_of_thin_symmDiff A P hthin

/-- Paper: cor:prime-index (Corollary 9.18), subtraction of the actual
convergent geometric rows agrees with subtraction of their integer weights.
-/
theorem periodicKernelSeriesSub {β : ℝ} (hβ : 1 < β)
    (c₁ c₂ : ℕ → ℤ) (g : ℤ → ℤ)
    (hc₁ : ∀ a : ℕ, |(c₁ a : ℝ)| ≤ 1)
    (hc₂ : ∀ a : ℕ, |(c₂ a : ℝ)| ≤ 1)
    (hg : ∀ z : ℤ, |(g z : ℝ)| ≤ 1) :
    periodicKernelSeries β (fun a => c₁ a - c₂ a) g =
      periodicKernelSeries β c₁ g - periodicKernelSeries β c₂ g := by
  have hs₁ := summable_weighted_lambert_rows hβ c₁ (fun j => g (j : ℤ)) hc₁
    (fun j => hg j)
  have hs₂ := summable_weighted_lambert_rows hβ c₂ (fun j => g (j : ℤ)) hc₂
    (fun j => hg j)
  unfold periodicKernelSeries
  rw [← hs₁.tsum_sub hs₂]
  apply tsum_congr
  intro a
  rw [Int.cast_sub, sub_mul]

/-- Paper: cor:prime-index (Corollary 9.18), the unchanged plus kernel
equals its exact periodic geometric row for every natural index set.
-/
theorem plusIndexSeriesEqKernel {β : ℝ} (hβ : 1 < β) (A : Set ℕ) :
    primePlusSeries β A = periodicKernelSeries β (integerSetIndicator A) chiAlt := by
  unfold primePlusSeries periodicKernelSeries
  apply tsum_congr
  intro a
  rw [chiAlt_lambert_row hβ a]
  by_cases ha : (a : ℕ) ∈ A <;> simp [integerSetIndicator, ha]

/-- Paper: cor:prime-index (Corollary 9.18), the exact signed difference
of the original plus-index sums.
-/
theorem plusIndexDifferenceEqKernel {β : ℝ} (hβ : 1 < β) (A P : Set ℕ) :
    primePlusSeries β A - primePlusSeries β P =
      periodicKernelSeries β (indexDifference A P) chiAlt := by
  rw [plusIndexSeriesEqKernel hβ A, plusIndexSeriesEqKernel hβ P]
  exact (periodicKernelSeriesSub hβ (integerSetIndicator A) (integerSetIndicator P)
    chiAlt (integerSetIndicator_abs_le_one A) (integerSetIndicator_abs_le_one P)
    (fun z => (chiAlt_abs_eq_one z).le)).symm

/-- Paper: cor:prime-index (Corollary 9.18), the arbitrary thin change
of plus indices has a genuine mean-periodic orbit in every Pisot base.
-/
theorem thinPlusIndexDifferenceMeanPeriodic {β : ℝ} (hβ : IsPisot β)
    (A P : Set ℕ)
    (hthin : Summable (fun n : ℕ => if n ∈ A ∆ P then (n : ℝ)⁻¹ else 0)) :
    MeanPeriodicApproximation (torusPowerOrbit β
      (primePlusSeries β A - primePlusSeries β P) (pisotDegree β)) := by
  rw [plusIndexDifferenceEqKernel hβ.1 A P]
  exact thinPeriodicKernelSeriesMeanPeriodic hβ (indexDifference A P) chiAlt
    (indexDifferenceBound A P) (indexDifferenceThin A P hthin)
    (fun z => (chiAlt_abs_eq_one z).le) 2 (by decide) chiAlt_periodic

/-- Paper: cor:prime-index (Corollary 9.18), Haar genericity of the
literal plus series is invariant under the entire thin index change.
-/
theorem thinPlusIndexHaarTransfer {β : ℝ} (hβ : IsPisot β) (A P : Set ℕ)
    (hthin : Summable (fun n : ℕ => if n ∈ A ∆ P then (n : ℝ)⁻¹ else 0)) :
    HaarGeneric (torusPowerOrbit β (primePlusSeries β A) (pisotDegree β)) ↔
      HaarGeneric (torusPowerOrbit β (primePlusSeries β P) (pisotDegree β)) := by
  have ht := haarGeneric_torusPowerOrbit_add_iff (t := primePlusSeries β P) hβ
    (thinPlusIndexDifferenceMeanPeriodic hβ A P hthin)
  have he : primePlusSeries β P + (primePlusSeries β A - primePlusSeries β P) =
      primePlusSeries β A := by ring
  rwa [he] at ht

end LambertDigits.Applications.Extensions
