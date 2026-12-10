import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Sum-minus-integral cells for Hurwitz continuation

The cells are defined by a closed-form antiderivative difference.
Their holomorphy for `s ≠ 1` is therefore immediate, while the norm
bound follows from real differentiation.
-/

noncomputable section
open Complex Set MeasureTheory intervalIntegral
open scoped Topology BigOperators

namespace LambertDigits.Primes.ShortSums

/-- The elementary antiderivative of `x ↦ x^(-s)` on the positive axis. -/
def hurwitzRoot (a : ℝ) (s : ℂ) : ℂ :=
  (a : ℂ) ^ (-s + 1) / (-s + 1)

/-- Individual error in replacing a sum by the cell integral. -/
def hurwitzCellsError (a : ℝ) (s : ℂ) : ℂ :=
  (a : ℂ) ^ (-s) - (hurwitzRoot (a + 1) s - hurwitzRoot a s)

theorem has_deriv_at_hurwitz_root {a : ℝ} {s : ℂ} (ha : 0 < a) (hs : s ≠ 1) :
    HasDerivAt (fun x : ℝ => hurwitzRoot x s) ((a : ℂ) ^ (-s)) a := by
  apply hasDerivAt_ofReal_cpow_const' ha.ne'
  exact fun h => hs (neg_injective h)

theorem hurwitz_cells_error_eq_integral {a : ℝ} {s : ℂ}
    (ha : 0 < a) (hsre : 0 < s.re) (hs : s ≠ 1) :
    hurwitzCellsError a s = (a : ℂ) ^ (-s) -
      ∫ x in a..a + 1, (x : ℂ) ^ (-s) := by
  have hs0 : -s ≠ 0 := neg_ne_zero.mpr (by intro h; simpa [h] using hsre)
  have hpos : ∀ x ∈ uIcc a (a + 1), 0 < x := by
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact ha.trans_le hx.1
  have hint : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s)) volume a (a + 1) := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    exact (hasDerivAt_ofReal_cpow_const (hpos x hx).ne' hs0).continuousAt.continuousWithinAt
  rw [hurwitzCellsError, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => has_deriv_at_hurwitz_root (hpos x hx) hs) hint]

/-- Uniform cell-error bound; its exponent improves summability
by one over the original Hurwitz series. -/
theorem norm_hurwitz_cells_error_le {a : ℝ} {s : ℂ}
    (ha : 0 < a) (hsre : 0 < s.re) (hs : s ≠ 1) :
    ‖hurwitzCellsError a s‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
  let F : ℝ → ℂ := fun x => (x : ℂ) ^ (-s)
  let D : ℝ := ‖s‖ * a ^ (-s.re - 1)
  have hs0 : -s ≠ 0 := neg_ne_zero.mpr (by intro h; simpa [h] using hsre)
  have hpos : ∀ x ∈ Icc a (a + 1), 0 < x := fun x hx => ha.trans_le hx.1
  have hderiv (x : ℝ) (hx : x ∈ Icc a (a + 1)) :
      HasDerivAt F ((-s) * (x : ℂ) ^ (-s - 1)) x :=
    hasDerivAt_ofReal_cpow_const (hpos x hx).ne' hs0
  have hderivBound (x : ℝ) (hx : x ∈ Icc a (a + 1)) : ‖deriv F x‖ ≤ D := by
    rw [(hderiv x hx).deriv, norm_mul, norm_neg,
      Complex.norm_cpow_eq_rpow_re_of_pos (hpos x hx)]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha hx.1 (by linarith)) (norm_nonneg s)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hcont : ContinuousOn F (uIcc a (a + 1)) := by
    rw [uIcc_of_le (by linarith)]
    intro x hx
    exact (hderiv x hx).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable F volume a (a + 1) := hcont.intervalIntegrable
  have heq : hurwitzCellsError a s = ∫ x in a..a + 1, (F a - F x) := by
    rw [hurwitz_cells_error_eq_integral ha hsre hs,
      intervalIntegral.integral_sub intervalIntegrable_const hint,
      intervalIntegral.integral_const]
    simp [F]
  rw [heq]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := a + 1) (f := fun x => F a - F x) (C := D) (by
      intro x hx
      rw [uIoc_of_le (by linarith)] at hx
      have hxc : x ∈ Icc a (a + 1) := ⟨hx.1.le, hx.2⟩
      have hm := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun y hy => (hderiv y hy).differentiableAt) hderivBound
        (convex_Icc a (a + 1)) (left_mem_Icc.mpr (by linarith)) hxc
      rw [norm_sub_rev] at hm
      have hdist : ‖x - a‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
        linarith [hx.2]
      exact hm.trans (mul_le_of_le_one_right hD hdist))
  simpa only [add_sub_cancel_left, abs_one, mul_one] using h

#print axioms norm_hurwitz_cells_error_le

end LambertDigits.Primes.ShortSums
