import LambertDigits.NumberFields.Binary.Law.PairConditions
import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison
import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceCollisionLower
import LambertDigits.NumberFields.Binary.Law.PairCrossingRate

/-! # The original classwise pair limits -/

noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical
namespace LambertDigits.NumberFields.Binary.Law

namespace PartiallyActiveData
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- the original conditional pair interface.
-/
theorem collisionConstant_nonneg (r R γ : ℕ) : 0 ≤ d.collisionConstant r R γ := by
  unfold collisionConstant
  positivity

/-- the original conditional pair interface.
-/
theorem totalCollisionConstant_nonneg (r R : ℕ) : 0 ≤ d.totalCollisionConstant r R :=
  sum_nonneg (fun γ hγ => d.collisionConstant_nonneg r R γ)

/-- the original conditional pair interface.
-/
theorem totalCumulativePairs_mono (r R : ℕ) : Monotone (d.totalCumulativePairs r R) := by
  intro X Y hXY
  exact sum_le_sum (fun γ hγ => Nat.cast_le.mpr (d.cumulativePairs_mono r R γ hXY))

/-- the original conditional pair interface.
-/
theorem class_cumulative_limits_of_upper (r R : ℕ) (hr : 0 < r)
    (hup : d.CumulativeUpper r R) : d.ClassCumulativeLimits r R := by
  intro γ hγ
  apply component_limits_of_total_upper (d.unitClasses r R)
    (fun γ X => (d.cumulativePairs r R γ X : ℝ) / X)
    (d.collisionConstant r R) _ _ γ hγ
  · intro j hj ε hε
    filter_upwards [d.cumulativePairs_lower r R j hr ε hε,
      eventually_gt_atTop (0 : ℝ)] with X hlow hX
    exact (le_div_iff₀ hX).mpr hlow
  · intro ε hε
    simpa only [totalCumulativePairs, totalCollisionConstant, sum_div] using hup ε hε

/-- the original conditional pair interface.
-/
theorem upper_of_class_cumulative_limits (r R : ℕ)
    (hlim : d.ClassCumulativeLimits r R) : d.CumulativeUpper r R := by
  have hh := tendsto_finset_sum (d.unitClasses r R) (fun γ hγ => hlim γ hγ)
  have hsum : Tendsto (fun X => d.totalCumulativePairs r R X / X) atTop
      (𝓝 (d.totalCollisionConstant r R)) := by
    simpa only [totalCumulativePairs, totalCollisionConstant, sum_div] using hh
  intro ε hε
  exact (hsum.eventually (gt_mem_nhds (by linarith :
    d.totalCollisionConstant r R < d.totalCollisionConstant r R + ε))).mono (fun _ h => h.le)

/-- the original conditional pair interface.
-/
theorem class_dyadic_limits_of_cumulative (r R : ℕ) (hr : 0 < r)
    (hlim : d.ClassCumulativeLimits r R) : d.ClassDyadicLimits r R :=
  fun γ hγ => d.collision_tendsto_of_cumulative r R γ hr (hlim γ hγ)

/-- the original conditional pair interface.
-/
theorem paperExcess_tendsto_of_class_dyadic (r R : ℕ)
    (hlim : d.ClassDyadicLimits r R) : Tendsto (d.paperExcess r R) atTop (𝓝 0) := by
  have hpoint : Tendsto (d.pointExcess r R) atTop (𝓝 0) := by
    have hh := tendsto_finset_sum (d.unitClasses r R) (fun γ hγ =>
      (tendsto_const_nhds (x := (0 : ℝ))).max ((hlim γ hγ).sub_const (d.collisionConstant r R γ)))
    change Tendsto (fun Y => ∑ γ ∈ d.unitClasses r R,
      max 0 (d.collision r R γ Y - d.collisionConstant r R γ)) atTop (𝓝 0)
    simpa only [sub_self, max_self, sum_const_zero] using hh
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp
    (hpoint.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2)))
  filter_upwards [eventually_ge_atTop (max 1 Y₀)] with Y hY
  have hYpos : 0 < Y := by linarith [(le_max_left (1 : ℝ) Y₀).trans hY]
  have hM : (0 : ℝ) < M Y (1 / 2) := by
    exact_mod_cast M_pos Y (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hb : d.paperExcess r R Y ≤ ε / 2 := by
    apply (div_le_iff₀ hM).mpr
    calc
      _ ≤ ∑ _a ∈ words Y (1 / 2), ε / 2 := by
        apply sum_le_sum
        intro a ha
        have ha0 : (0 : ℝ) < a := by exact_mod_cast dilations_pos ha
        have haD : (a : ℝ) ≤ D Y := by exact_mod_cast dilations_le ha
        have hYu : Y ≤ (D Y : ℝ) * Y / a := by
          apply (le_div_iff₀ ha0).mpr
          nlinarith
        exact (hY₀ _ (((le_max_right (1 : ℝ) Y₀).trans hY).trans hYu)).le
      _ = _ := by simp only [sum_const, nsmul_eq_mul, M]; ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (d.paperExcess_nonneg r R Y)]
  linarith

end PartiallyActiveData
end LambertDigits.NumberFields.Binary.Law
