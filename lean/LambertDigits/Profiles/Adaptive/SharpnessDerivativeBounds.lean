import LambertDigits.Profiles.Adaptive.SharpnessGluing
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact

/-! # Finite logarithmic-derivative bounds for the actual cell templates -/
noncomputable section
open Real Set Filter Finset
open scoped Classical Topology ContDiff BigOperators
namespace LambertDigits.Profiles.Adaptive

/-- Paper: rem:profile-window-sharpness (Remark F.34), each prescribed
positive smooth cell has a finite logarithmic-derivative bound on its
whole closed cell, including both gluing boundaries.
-/
theorem sharpnessCellLogBoundExists (A δ : ℝ) (hδ : 0 < δ)
    (hA : 1 / 8 < A) :
    ∃ L : ℝ, 0 < L ∧ ∀ y ∈ Icc (0 : ℝ) 1,
      |deriv (sharpnessCellVelocity A δ hδ) y /
        sharpnessCellVelocity A δ hδ y| ≤ L := by
  have hs := sharpnessCellVelocitySmooth A hδ
  have hc : ContinuousOn (fun y =>
      |deriv (sharpnessCellVelocity A δ hδ) y /
        sharpnessCellVelocity A δ hδ y|) (Icc (0 : ℝ) 1) :=
    ((hs.continuous_deriv (by simp)).continuousOn.div hs.continuous.continuousOn
      (fun y hy => (sharpnessCellVelocityPositive hA hδ hy).ne')).abs
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨1 + |C|, by positivity, ?_⟩
  intro y hy
  exact (hC (Set.mem_image_of_mem _ hy)).trans (by linarith [le_abs_self C])

/-- Paper: rem:profile-window-sharpness (Remark F.34), a fixed bound
chosen from the actual template, independently of every stage endpoint.
-/
def sharpnessCellLogBound (A δ : ℝ) (hδ : 0 < δ) (hA : 1 / 8 < A) : ℝ :=
  Classical.choose (sharpnessCellLogBoundExists A δ hδ hA)

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessCellLogBoundPositive (A δ : ℝ) (hδ : 0 < δ) (hA : 1 / 8 < A) :
    0 < sharpnessCellLogBound A δ hδ hA :=
  (Classical.choose_spec (sharpnessCellLogBoundExists A δ hδ hA)).1

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessCellLogBoundSpec (A δ : ℝ) (hδ : 0 < δ) (hA : 1 / 8 < A)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    |deriv (sharpnessCellVelocity A δ hδ) y /
      sharpnessCellVelocity A δ hδ y| ≤ sharpnessCellLogBound A δ hδ hA :=
  (Classical.choose_spec (sharpnessCellLogBoundExists A δ hδ hA)).2 y hy

/-- Paper: rem:profile-window-sharpness (Remark F.34), a monotone finite
majorant of the first j+1 genuine stage templates.
-/
def sharpnessLogPrefixBound (A δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n)
    (hA : ∀ n, 1 / 8 < A n) (j : ℕ) : ℝ :=
  1 + ∑ i ∈ range (j + 1), sharpnessCellLogBound (A i) (δ i) (hδ i) (hA i)

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessLogPrefixBoundPositive (A δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n)
    (hA : ∀ n, 1 / 8 < A n) (j : ℕ) :
    0 < sharpnessLogPrefixBound A δ hδ hA j := by
  have hs : 0 ≤ ∑ i ∈ range (j + 1),
      sharpnessCellLogBound (A i) (δ i) (hδ i) (hA i) :=
    sum_nonneg fun i _ => (sharpnessCellLogBoundPositive _ _ _ _).le
  dsimp [sharpnessLogPrefixBound]
  linarith

/-- Paper: rem:profile-window-sharpness (Remark F.34). Every earlier
template is controlled by the same finite prefix majorant.
-/
theorem sharpnessCellLogBoundLePrefix (A δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n)
    (hA : ∀ n, 1 / 8 < A n) {i j : ℕ} (hij : i ≤ j) :
    sharpnessCellLogBound (A i) (δ i) (hδ i) (hA i) ≤
      sharpnessLogPrefixBound A δ hδ hA j := by
  have hsum := single_le_sum
    (s := range (j + 1))
    (f := fun i => sharpnessCellLogBound (A i) (δ i) (hδ i) (hA i))
    (fun i _ => (sharpnessCellLogBoundPositive _ _ _ _).le)
    (mem_range.mpr (Nat.lt_succ_of_le hij))
  dsimp [sharpnessLogPrefixBound]
  linarith

end LambertDigits.Profiles.Adaptive
