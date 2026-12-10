import LambertDigits.Collision.KernelDecay
import LambertDigits.Collision.KernelGrid
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The remainder envelope and its summed cost

The remainder may depend on the original
source point and on the gap. A pointwise envelope is first obtained
that depends only on the count defect. Its grid sum costs w/L.
No independence between the remainder and a Poisson count is assumed.
-/

noncomputable section
open MeasureTheory Filter Finset Set
open scoped Topology BigOperators

namespace LambertDigits.Collision

theorem gridProfile_shift_le {L x z : ℝ} (hL : 0 < L) (hd : |z - x| ≤ L) :
    gridProfile L z ≤ 4 * gridProfile L x := by
  have habs : |x| ≤ |z| + L := by
    calc
      |x| = |z + (x - z)| := by congr 1; ring
      _ ≤ |z| + |x - z| := abs_add_le _ _
      _ = |z| + |z - x| := by rw [abs_sub_comm]
      _ ≤ |z| + L := add_le_add le_rfl hd
  have hdiv : |x| / L ≤ |z| / L + 1 := by
    simpa only [add_div, div_self hL.ne'] using
      div_le_div_of_nonneg_right habs hL.le
  have hx : 0 < 1 + |x| / L := by positivity
  have hz : 0 < 1 + |z| / L := by positivity
  have hbase : 1 + |x| / L ≤ 2 * (1 + |z| / L) := by
    have hzn : 0 ≤ |z| / L := by positivity
    linarith
  have hp := pow_le_pow_left₀ hx.le hbase 2
  unfold gridProfile inverseSquareProfile
  calc
    _ ≤ 4 / (1 + |x| / L) ^ 2 := by
      apply (div_le_div_iff₀ (pow_pos hz 2) (pow_pos hx 2)).mpr
      nlinarith
    _ = _ := by ring

/-- The exact quantitative remainder envelope, before any probabilistic coupling. -/
theorem kernel_small_shift_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 < L → ∀ w : ℝ, 0 ≤ w → w ≤ L →
      ∀ x δ : ℝ, |δ| ≤ w →
        ‖kernel L (x + δ) - kernel L x‖ ≤
          (C * w / L ^ 2) * gridProfile L x := by
  obtain ⟨C, hC, hdecay⟩ := kernel_deriv_polynomial_decay 2
  refine ⟨4 * C, by positivity, ?_⟩
  intro L hL w hw hwL x δ hδ
  have hdiff : Differentiable ℝ (kernel L) :=
    (kernel_contDiff hL.ne').differentiable (by simp)
  have hbound : ∀ z ∈ Metric.closedBall x w,
      ‖deriv (kernel L) z‖ ≤ (4 * C / L ^ 2) * gridProfile L x := by
    intro z hz
    have hd : |z - x| ≤ L := by
      exact (show |z - x| ≤ w by simpa [Metric.mem_closedBall, Real.dist_eq] using hz).trans hwL
    calc
      _ ≤ (C / L ^ 2) * gridProfile L z := by
        simpa only [gridProfile, inverseSquareProfile, div_eq_mul_inv, one_mul] using hdecay L hL z
      _ ≤ (C / L ^ 2) * (4 * gridProfile L x) :=
        mul_le_mul_of_nonneg_left (gridProfile_shift_le hL hd) (by positivity)
      _ = _ := by ring
  have hx : x ∈ Metric.closedBall x w := by simp [hw]
  have hy : x + δ ∈ Metric.closedBall x w := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hδ
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => hdiff.differentiableAt) hbound (convex_closedBall x w) hx hy
  have hM : 0 ≤ (4 * C / L ^ 2) * gridProfile L x :=
    mul_nonneg (by positivity) (gridProfile_nonneg L x)
  calc
    _ ≤ ((4 * C / L ^ 2) * gridProfile L x) * |δ| := by
      simpa only [Real.norm_eq_abs, add_sub_cancel_left] using hmv
    _ ≤ ((4 * C / L ^ 2) * gridProfile L x) * w :=
      mul_le_mul_of_nonneg_left hδ hM
    _ = _ := by ring

/-- A uniform absolute grid sum of the kernel; its coefficient is independent
of `L`, the integer center and the number of gaps. -/
theorem kernel_finset_norm_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ S : Finset ℤ, ∀ J : ℤ,
      (∑ b ∈ S, ‖kernel L ((J - b : ℤ) : ℝ)‖) ≤ C := by
  obtain ⟨C, hC, hdecay⟩ := kernel_polynomial_decay 2
  refine ⟨3 * C, by positivity, ?_⟩
  intro L hL S J
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  calc
    _ ≤ ∑ b ∈ S, (C / L) * gridProfile L ((J - b : ℤ) : ℝ) := by
      apply sum_le_sum
      intro b hb
      simpa only [gridProfile, inverseSquareProfile, div_eq_mul_inv, one_mul] using
        hdecay L hLp ((J - b : ℤ) : ℝ)
    _ = (C / L) * ∑ b ∈ S, gridProfile L ((J - b : ℤ) : ℝ) := by rw [mul_sum]
    _ ≤ (C / L) * (3 * L) :=
      mul_le_mul_of_nonneg_left (gridProfile_finset_sum_le hL S J) (by positivity)
    _ = 3 * C := by field_simp

theorem kernel_lattice_norm_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ J : ℤ,
      Summable (fun b : ℤ => ‖kernel L ((J - b : ℤ) : ℝ)‖) ∧
      (∑' b : ℤ, ‖kernel L ((J - b : ℤ) : ℝ)‖) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := kernel_finset_norm_bound
  refine ⟨C, hC, ?_⟩
  intro L hL J
  exact ⟨summable_of_sum_le (fun b => norm_nonneg _) (fun S => hbound L hL S J),
    Real.tsum_le_of_sum_le (fun b => norm_nonneg _) (fun S => hbound L hL S J)⟩

/-- The summed remainder cost: `C*w/L`, independent of the number of gaps.
The shifts `δ b` may differ for each `b`. -/
theorem kernel_finset_remainder_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ w : ℝ, 0 ≤ w → w ≤ L →
      ∀ S : Finset ℤ, ∀ J : ℤ, ∀ δ : ℤ → ℝ,
        (∀ b ∈ S, |δ b| ≤ w) →
        (∑ b ∈ S, ‖kernel L (((J - b : ℤ) : ℝ) + δ b) -
          kernel L ((J - b : ℤ) : ℝ)‖) ≤ C * w / L := by
  obtain ⟨C, hC, hshift⟩ := kernel_small_shift_bound
  refine ⟨3 * C, by positivity, ?_⟩
  intro L hL w hw hwL S J δ hδ
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  calc
    _ ≤ ∑ b ∈ S, (C * w / L ^ 2) * gridProfile L ((J - b : ℤ) : ℝ) := by
      apply sum_le_sum
      intro b hb
      exact hshift L hLp w hw hwL _ _ (hδ b hb)
    _ = (C * w / L ^ 2) * ∑ b ∈ S, gridProfile L ((J - b : ℤ) : ℝ) := by rw [mul_sum]
    _ ≤ (C * w / L ^ 2) * (3 * L) :=
      mul_le_mul_of_nonneg_left (gridProfile_finset_sum_le hL S J) (by positivity)
    _ = (3 * C) * w / L := by field_simp

#print axioms kernel_small_shift_bound
#print axioms kernel_lattice_norm_bound
#print axioms kernel_finset_remainder_bound

end LambertDigits.Collision
