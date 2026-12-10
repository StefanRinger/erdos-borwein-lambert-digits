import LambertDigits.Profiles.Adaptive.SharpnessGluing
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # One smooth primitive, integer cell coding, and the global majorant -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology ContDiff BigOperators

namespace LambertDigits.Profiles.Adaptive

/-- Paper: rem:profile-window-sharpness (Remark F.34). The actual global
primitive for a prescribed sequence of unit-cell masses.
-/
def sharpnessPrimitive (A δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) (y : ℝ) : ℝ :=
  1 / 2 + ∫ u in (0 : ℝ)..y, sharpnessVelocity A δ hδ u

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessPrimitiveHasDeriv (A δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n)
    (hsmall : ∀ n, δ n < 1 / 2) (y : ℝ) :
    HasDerivAt (sharpnessPrimitive A δ hδ) (sharpnessVelocity A δ hδ y) y := by
  have hc := (sharpnessVelocitySmooth A δ hδ hsmall).continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _

/-- Paper: rem:profile-window-sharpness (Remark F.34).
-/
theorem sharpnessPrimitiveSmooth (A δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n)
    (hsmall : ∀ n, δ n < 1 / 2) : ContDiff ℝ ∞ (sharpnessPrimitive A δ hδ) := by
  apply contDiff_infty_iff_deriv.mpr
  constructor
  · intro y
    exact (sharpnessPrimitiveHasDeriv A δ hδ hsmall y).differentiableAt
  · have hd : deriv (sharpnessPrimitive A δ hδ) = sharpnessVelocity A δ hδ := by
      funext y
      exact (sharpnessPrimitiveHasDeriv A δ hδ hsmall y).deriv
    rw [hd]
    exact sharpnessVelocitySmooth A δ hδ hsmall

/-- Paper: rem:profile-window-sharpness (Remark F.34). The primitive
is strictly increasing on the whole nonnegative half-line.
-/
theorem sharpnessPrimitiveIncreasing {A δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hsmall : ∀ n, δ n < 1 / 2) (hA : ∀ n, 1 / 8 < A n) :
    StrictMonoOn (sharpnessPrimitive A δ hδ) (Ici (0 : ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
    (sharpnessPrimitiveSmooth A δ hδ hsmall).continuous.continuousOn
  intro y hy
  rw [(sharpnessPrimitiveHasDeriv A δ hδ hsmall y).deriv]
  exact sharpnessVelocityPositive hδ hsmall hA (interior_subset hy)

/-- Paper: rem:profile-window-sharpness (Remark F.34). The exact integral
of any partial translated cell, including the cell endpoints.
-/
theorem sharpnessVelocityCellIntegral {A δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hsmall : ∀ n, δ n < 1 / 2) (n : ℕ) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) :
    (∫ u in (n : ℝ)..(n : ℝ) + y, sharpnessVelocity A δ hδ u) =
      ∫ u in (0 : ℝ)..y, sharpnessCellVelocity (A n) (δ n) (hδ n) u := by
  have ht := intervalIntegral.integral_comp_add_left
    (a := (0 : ℝ)) (b := y) (sharpnessVelocity A δ hδ) (n : ℝ)
  rw [add_zero] at ht
  rw [← ht]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hy.1] at hu
  exact sharpnessVelocityOnCell hδ hsmall n ⟨hu.1, hu.2.trans hy.2⟩

/-- Paper: rem:profile-window-sharpness (Remark F.34). The integer
endpoint is precisely the sum of all preceding prescribed masses.
-/
theorem sharpnessPrimitiveNat (A δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n)
    (hsmall : ∀ n, δ n < 1 / 2) (n : ℕ) :
    sharpnessPrimitive A δ hδ n = 1 / 2 + ∑ k ∈ Finset.range n, A k := by
  unfold sharpnessPrimitive
  congr 1
  have hc := (sharpnessVelocitySmooth A δ hδ hsmall).continuous
  have hs := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := n)
    (a := fun k : ℕ => (k : ℝ)) (fun k _ => hc.intervalIntegrable (k : ℝ) (k + 1 : ℕ))
  simp only [Nat.cast_zero] at hs
  rw [← hs]
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.cast_add, Nat.cast_one,
    sharpnessVelocityCellIntegral hδ hsmall k (by simp),
    sharpnessCellVelocityIntegral (A k) (hδ k) (hsmall k)]

/-- Paper: rem:profile-window-sharpness (Remark F.34). Exact global
cell coding; this includes every previous stage through the finite prefix sum.
-/
theorem sharpnessPrimitiveOnCell (A δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n)
    (hsmall : ∀ n, δ n < 1 / 2) (n : ℕ) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) :
    sharpnessPrimitive A δ hδ ((n : ℝ) + y) =
      (∑ k ∈ Finset.range n, A k) + sharpnessCellPrimitive (A n) (δ n) (hδ n) y := by
  have hc := (sharpnessVelocitySmooth A δ hδ hsmall).continuous
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (0 : ℝ) (n : ℝ))
    (hc.intervalIntegrable (n : ℝ) ((n : ℝ) + y))
  have hn := sharpnessPrimitiveNat A δ hδ hsmall n
  unfold sharpnessPrimitive at hn ⊢
  rw [← hadd, sharpnessVelocityCellIntegral hδ hsmall n hy]
  unfold sharpnessCellPrimitive
  linarith

/-- Paper: rem:profile-window-sharpness (Remark F.34). The positive
global primitive has a lower bound independent of every future choice of masses.
-/
theorem sharpnessPrimitiveLower {A δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hsmall : ∀ n, δ n < 1 / 2) (hA : ∀ n, 1 / 8 < A n)
    {y : ℝ} (hy : 0 ≤ y) : 1 / 2 ≤ sharpnessPrimitive A δ hδ y := by
  have hm := (sharpnessPrimitiveIncreasing hδ hsmall hA).monotoneOn
    (show (0 : ℝ) ∈ Ici 0 by simp) hy hy
  simpa only [sharpnessPrimitive, intervalIntegral.integral_same, add_zero] using hm

/-- Paper: rem:profile-window-sharpness (Remark F.34). The genuine
future-independent quadratic majorant follows from the cellwise bound A(n)≤n+C.
-/
theorem sharpnessPrimitiveUpper {A δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hsmall : ∀ n, δ n < 1 / 2) (hA : ∀ n, 1 / 8 < A n)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ n, A n ≤ n + C)
    {y : ℝ} (hy : 0 ≤ y) :
    sharpnessPrimitive A δ hδ y ≤ 1 / 2 + (y + 1) * (y + 1 + C) := by
  let N := ⌈y⌉₊
  have hyN : y ≤ (N : ℝ) := Nat.le_ceil y
  have hN : (N : ℝ) ≤ y + 1 := (Nat.ceil_lt_add_one hy).le
  have hm := (sharpnessPrimitiveIncreasing hδ hsmall hA).monotoneOn
    hy (show 0 ≤ (N : ℝ) by positivity) hyN
  rw [sharpnessPrimitiveNat A δ hδ hsmall N] at hm
  have hsum : (∑ k ∈ Finset.range N, A k) ≤ (N : ℝ) * ((N : ℝ) + C) := by
    calc
      _ ≤ ∑ _k ∈ Finset.range N, ((N : ℝ) + C) := by
        apply Finset.sum_le_sum
        intro k hk
        have hkN : (k : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.mp hk).le
        exact (hbound k).trans (by linarith)
      _ = _ := by simp; ring
  have hmul : (N : ℝ) * ((N : ℝ) + C) ≤ (y + 1) * (y + 1 + C) :=
    mul_le_mul hN (by linarith) (by positivity) (by linarith)
  linarith

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.sharpnessPrimitiveSmooth
#print axioms LambertDigits.Profiles.Adaptive.sharpnessPrimitiveOnCell
#print axioms LambertDigits.Profiles.Adaptive.sharpnessPrimitiveUpper
