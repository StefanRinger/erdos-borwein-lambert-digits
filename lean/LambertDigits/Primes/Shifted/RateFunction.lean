import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # The uniform elementary Rankin exponent

`lem:ew`: throughout the needed parameter interval the rate
function is at least one third of the squared displacement from one.
-/

noncomputable section
open Real Set

namespace LambertDigits.Primes.Shifted

/-- The elementary Poisson rate in `lem:ew`.
-/
def omegaRate (z : ℝ) : ℝ := z * Real.log z - z + 1

private def rateRemainder (z : ℝ) : ℝ := omegaRate z - (z - 1) ^ 2 / 3

private theorem rateRemainder_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt rateRemainder (Real.log x - (2 / 3 : ℝ) * (x - 1)) x := by
  have h := ((((hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne')).sub
    (hasDerivAt_id x)).add_const 1).sub
    (((hasDerivAt_id x).sub_const 1).pow 2 |>.div_const 3)
  convert h using 1
  · rfl
  · simp only [id_eq]
    field_simp
    ring

/-- `lem:ew`: a quadratic lower bound for the rate on the whole required interval.
-/
theorem omegaRate_quadratic {z : ℝ} (hz0 : 1 / 2 ≤ z) (hz1 : z ≤ 3 / 2) :
    (z - 1) ^ 2 / 3 ≤ omegaRate z := by
  have hc : ContinuousOn rateRemainder (Icc (1 / 2 : ℝ) (3 / 2)) := by
    intro x hx
    exact (rateRemainder_deriv (by linarith [hx.1])).continuousAt.continuousWithinAt
  by_cases hz : 1 ≤ z
  · have hm : MonotoneOn rateRemainder (Icc (1 : ℝ) (3 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact hc.mono (by intro x hx; exact ⟨by linarith [hx.1], hx.2⟩)
      · intro x hx
        rw [interior_Icc] at hx
        exact (rateRemainder_deriv (by linarith [hx.1])).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx0 : 0 < x := by linarith [hx.1]
        rw [(rateRemainder_deriv hx0).deriv]
        have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
        rw [Real.log_inv] at hl
        have hi : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0.ne'
        have hprod := mul_le_mul_of_nonneg_left hl hx0.le
        have hquad : 0 ≤ (x - 1) * (3 - 2 * x) := mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])
        nlinarith
    have h := hm (by norm_num) ⟨hz, hz1⟩ hz
    norm_num [rateRemainder, omegaRate] at h
    exact h
  · have hm : AntitoneOn rateRemainder (Icc (1 / 2 : ℝ) 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact hc.mono (by intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩)
      · intro x hx
        rw [interior_Icc] at hx
        exact (rateRemainder_deriv (by linarith [hx.1])).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx0 : 0 < x := by linarith [hx.1]
        rw [(rateRemainder_deriv hx0).deriv]
        linarith [Real.log_le_sub_one_of_pos hx0, hx.2]
    have h := hm ⟨hz0, le_of_not_ge hz⟩ (by norm_num) (le_of_not_ge hz)
    norm_num [rateRemainder, omegaRate] at h
    exact h

/-- `lem:ew`: both of the chosen parameters give the printed exponent.
-/
theorem omegaRate_two_parameters {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ε ^ 2 / 12 ≤ omegaRate (1 - ε / 2) ∧
      ε ^ 2 / 12 ≤ omegaRate (1 + ε / 2) := by
  constructor
  · have h := omegaRate_quadratic (z := 1 - ε / 2) (by linarith) (by linarith)
    nlinarith
  · have h := omegaRate_quadratic (z := 1 + ε / 2) (by linarith) (by linarith)
    nlinarith

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.omegaRate_quadratic
#print axioms LambertDigits.Primes.Shifted.omegaRate_two_parameters
