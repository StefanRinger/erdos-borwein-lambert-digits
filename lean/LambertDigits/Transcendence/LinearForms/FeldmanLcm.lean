import LambertDigits.Transcendence.LinearForms.FeldmanIntegrality
import Mathlib.NumberTheory.Chebyshev

/-!
# Exponential Feldman denominator bound from Mathlib's Chebyshev theorem

The convenient constant seven suffices for the reserves in the CW
specialization.
-/

noncomputable section

namespace LambertDigits.Transcendence.LinearForms

theorem feldmanLcm_eq_lcmUpto (R : ℕ) : feldmanLcm R = Nat.lcmUpto R := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro m hm
    apply Finset.dvd_lcm (s := Finset.Icc 1 R) (f := id)
    simp only [Finset.mem_Icc]
    exact ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩
  · apply Finset.lcm_dvd
    intro m hm
    exact dvd_feldmanLcm (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2

theorem log_feldmanLcm_le_seven_mul (R : ℕ) :
    Real.log (feldmanLcm R : ℝ) ≤ 7 * (R : ℝ) := by
  rw [feldmanLcm_eq_lcmUpto, ← Chebyshev.psi_eq_log_lcmUpto]
  apply (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg R)).trans
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg R)

theorem feldmanLcm_le_exp_seven_mul (R : ℕ) :
    (feldmanLcm R : ℝ) ≤ Real.exp (7 * (R : ℝ)) := by
  have hp : (0 : ℝ) < feldmanLcm R := by exact_mod_cast feldmanLcm_pos R
  calc
    (feldmanLcm R : ℝ) = Real.exp (Real.log (feldmanLcm R : ℝ)) := (Real.exp_log hp).symm
    _ ≤ Real.exp (7 * (R : ℝ)) := Real.exp_le_exp.mpr (log_feldmanLcm_le_seven_mul R)

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.feldmanLcm_eq_lcmUpto
#print axioms LambertDigits.Transcendence.LinearForms.log_feldmanLcm_le_seven_mul
#print axioms LambertDigits.Transcendence.LinearForms.feldmanLcm_le_exp_seven_mul
