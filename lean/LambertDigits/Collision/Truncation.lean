import LambertDigits.Collision.Foundations
import LambertDigits.Collision.ImportFidelity
import LambertDigits.Collision.FrequencyRates
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The fixed smooth frequency cutoff

An actual smooth even function is
chosen; the existence of such a cutoff does not remain as a
mathematical assumption.
-/

noncomputable section
open Real
open scoped Topology ContDiff

namespace LambertDigits.Collision

/-- A fixed cutoff with inner radius 1 and outer radius 2. -/
def etaBump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def eta (x : ℝ) : ℝ := etaBump x

theorem eta_contDiff : ContDiff ℝ ∞ eta := etaBump.contDiff
theorem eta_continuous : Continuous eta := etaBump.continuous
theorem eta_nonneg (x : ℝ) : 0 ≤ eta x := etaBump.nonneg
theorem eta_le_one (x : ℝ) : eta x ≤ 1 := etaBump.le_one
theorem eta_even (x : ℝ) : eta (-x) = eta x := etaBump.neg x
theorem eta_hasCompactSupport : HasCompactSupport eta := etaBump.hasCompactSupport

theorem eta_eq_one {x : ℝ} (hx : |x| ≤ 1) : eta x = 1 := by
  apply etaBump.one_of_mem_closedBall
  simpa [Metric.mem_closedBall, Real.dist_eq, etaBump] using hx

theorem eta_eq_zero {x : ℝ} (hx : 2 ≤ |x|) : eta x = 0 := by
  apply etaBump.zero_of_le_dist
  simpa [Real.dist_eq, etaBump] using hx

@[simp] theorem eta_zero : eta 0 = 1 := eta_eq_one (by norm_num)

/-- High frequencies receive weight `1-η(L₀θ)`. -/
def highWeight (X θ : ℝ) : ℝ := 1 - eta (L₀ X * θ)

theorem high_weight_nonneg (X θ : ℝ) : 0 ≤ highWeight X θ := by
  exact sub_nonneg.mpr (eta_le_one _)

theorem high_weight_le_one (X θ : ℝ) : highWeight X θ ≤ 1 := by
  have h := eta_nonneg (L₀ X * θ)
  dsimp [highWeight]
  linarith

theorem high_weight_continuous (X : ℝ) : Continuous (highWeight X) :=
  continuous_const.sub (eta_continuous.comp (continuous_const.mul continuous_id))

/-- On the centered frequency interval, a nonzero high frequency weight
can occur only in the actual range covered by the imported theorem. -/
theorem high_weight_support {X θ : ℝ} (hX : 0 < lambda X)
    (hθ : |θ| ≤ 1 / 2) (hw : highWeight X θ ≠ 0) :
    distanceOfIntegers ((lambda X) ^ (-1 / 4 : ℝ)) θ := by
  have hL : 0 < L₀ X := Real.rpow_pos_of_pos hX _
  have hlarge : 1 < |L₀ X * θ| := by
    by_contra h
    have he := eta_eq_one (le_of_not_gt h)
    exact hw (by simp [highWeight, he])
  rw [abs_mul, abs_of_pos hL] at hlarge
  have hsmall : (1 / L₀ X : ℝ) ≤ |θ| :=
    ((div_lt_iff₀ hL).mpr (by simpa [mul_comm] using hlarge)).le
  have he : (lambda X) ^ (-1 / 4 : ℝ) = 1 / L₀ X := by
    rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num, Real.rpow_neg hX.le]
    simp [L₀, one_div]
  rw [he, distance_of_integers_iff_circle_norm]
  have hnorm : ‖(θ : UnitAddCircle)‖ = |θ| :=
    (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num : (1 : ℝ) ≠ 0)).mpr (by simpa using hθ)
  rw [hnorm]
  exact hsmall

end LambertDigits.Collision
