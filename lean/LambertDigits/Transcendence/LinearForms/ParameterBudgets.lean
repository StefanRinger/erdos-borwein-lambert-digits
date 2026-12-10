import LambertDigits.Transcendence.LinearForms.Parameter
import LambertDigits.Transcendence.LinearForms.FeldmanLcm

/-! Common pure H/G budgets. -/

noncomputable section

namespace LambertDigits.Transcendence.LinearForms

theorem cw_pow_six_le_seven (ν : ℕ) (hν : 1 ≤ ν) :
    (ν : ℝ) ^ 6 ≤ (ν : ℝ) ^ 7 := by
  have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  calc
    (ν : ℝ) ^ 6 = (ν : ℝ) ^ 6 * 1 := by ring
    _ ≤ (ν : ℝ) ^ 6 * ν := mul_le_mul_of_nonneg_left hνr (by positivity)
    _ = (ν : ℝ) ^ 7 := by ring

theorem cw_budget_TR (d ν : ℕ) (B : ℝ) (hν : 2 ≤ ν) (hB : 2 ≤ B) :
    ((cwParameters d ν B).T : ℝ) * (cwParameters d ν B).R ≤
      2 * cwScale ν 7 B := by
  have hR := (cw_R_bounds d ν B (by omega) hB).2
  have hh := mul_le_mul_of_nonneg_left hR (show 0 ≤ (ν : ℝ) ^ 6 by positivity)
  calc
    ((cwParameters d ν B).T : ℝ) * (cwParameters d ν B).R =
        (ν : ℝ) ^ 6 * (cwParameters d ν B).R := by simp only [cwParameters, Nat.cast_pow]
    _ ≤ (ν : ℝ) ^ 6 * (2 * (ν : ℝ) * (1 + Real.log B)) := hh
    _ = 2 * cwScale ν 7 B := by unfold cwScale; ring

theorem cw_budget_MSR (d ν : ℕ) (B : ℝ) (hν : 2 ≤ ν) (hB : 2 ≤ B) :
    ((cwParameters d ν B).M : ℝ) *
      ((cwParameters d ν B).S + 2 * (cwParameters d ν B).R + 1) ≤
        60 * (d : ℝ) * cwScale ν 7 B := by
  have hR := (cw_R_bounds d ν B (by omega) hB).2
  have hS := (cw_S_bounds d ν B (by omega) hB).2
  have hW := cw_weight_one_le hB
  have hνr : (2 : ℝ) ≤ ν := by exact_mod_cast hν
  have hpoly : 4 * (ν : ℝ) + 1 ≤ 3 * (ν : ℝ) ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hpoly (by linarith : 0 ≤ 1 + Real.log B)
  have hsum : ((cwParameters d ν B).S : ℝ) + 2 * (cwParameters d ν B).R + 1 ≤
      5 * (ν : ℝ) ^ 2 * (1 + Real.log B) := by nlinarith
  have hscaled := mul_le_mul_of_nonneg_left hsum
    (show 0 ≤ 12 * (d : ℝ) * (ν : ℝ) ^ 5 by positivity)
  calc
    ((cwParameters d ν B).M : ℝ) *
        ((cwParameters d ν B).S + 2 * (cwParameters d ν B).R + 1) =
      (12 * (d : ℝ) * (ν : ℝ) ^ 5) *
        ((cwParameters d ν B).S + 2 * (cwParameters d ν B).R + 1) := by
          simp only [cwParameters, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    _ ≤ (12 * (d : ℝ) * (ν : ℝ) ^ 5) *
        (5 * (ν : ℝ) ^ 2 * (1 + Real.log B)) := hscaled
    _ = 60 * (d : ℝ) * cwScale ν 7 B := by unfold cwScale; ring

theorem cw_budget_LS (d ν : ℕ) (B : ℝ) (hν : 2 ≤ ν) (hB : 2 ≤ B) :
    ((cwParameters d ν B).L : ℝ) * (cwParameters d ν B).S ≤
      2 * cwScale ν 7 B := by
  have hS := (cw_S_bounds d ν B (by omega) hB).2
  have hh := mul_le_mul_of_nonneg_left hS (show 0 ≤ (ν : ℝ) ^ 4 by positivity)
  have hp := mul_le_mul_of_nonneg_right (cw_pow_six_le_seven ν (by omega))
    (show 0 ≤ 1 + Real.log B by linarith [cw_weight_one_le hB])
  simp only [cwParameters, cwScale, Nat.cast_pow] at hh ⊢
  nlinarith

theorem cw_budget_T_log (d ν : ℕ) (B : ℝ) (hν : 2 ≤ ν) (hB : 2 ≤ B) :
    ((cwParameters d ν B).T : ℝ) * Real.log B ≤ cwScale ν 7 B := by
  have hp := mul_le_mul_of_nonneg_right (cw_pow_six_le_seven ν (by omega))
    (show 0 ≤ 1 + Real.log B by linarith [cw_weight_one_le hB])
  simp only [cwParameters, cwScale, Nat.cast_pow]
  nlinarith [pow_nonneg (Nat.cast_nonneg ν : (0 : ℝ) ≤ ν) 6]

theorem cw_budget_columns (d ν : ℕ) (B : ℝ) (hν : 2 ≤ ν) (hB : 2 ≤ B) :
    (((cwParameters d ν B).R * (cwParameters d ν B).M *
      ((cwParameters d ν B).L + 1) ^ 2 : ℕ) : ℝ) ≤
    (2 * (ν : ℝ) * (cwParameters d ν B).M * ((cwParameters d ν B).L + 1) ^ 2) * B := by
  have hR := (cw_R_bounds d ν B (by omega) hB).2
  have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < B)
  have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg ν
  have hR' : ((cwParameters d ν B).R : ℝ) ≤ 2 * (ν : ℝ) * B := by nlinarith
  have hh := mul_le_mul_of_nonneg_right hR'
    (show 0 ≤ ((cwParameters d ν B).M : ℝ) * ((cwParameters d ν B).L + 1) ^ 2 by positivity)
  push_cast
  nlinarith [hh]

theorem cw_budget_log_denominator_lcm (d ν : ℕ) (B : ℝ) (hν : 2 ≤ ν) (hB : 2 ≤ B) :
    ((cwParameters d ν B).T : ℝ) * Real.log (feldmanLcm (cwParameters d ν B).R : ℝ) ≤
      14 * cwScale ν 7 B := by
  have hlog := mul_le_mul_of_nonneg_left (log_feldmanLcm_le_seven_mul (cwParameters d ν B).R)
    (Nat.cast_nonneg (cwParameters d ν B).T : (0 : ℝ) ≤ _)
  have hTR := cw_budget_TR d ν B hν hB
  nlinarith

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.cw_pow_six_le_seven
#print axioms LambertDigits.Transcendence.LinearForms.cw_budget_TR
#print axioms LambertDigits.Transcendence.LinearForms.cw_budget_MSR
#print axioms LambertDigits.Transcendence.LinearForms.cw_budget_LS
#print axioms LambertDigits.Transcendence.LinearForms.cw_budget_T_log
#print axioms LambertDigits.Transcendence.LinearForms.cw_budget_columns
#print axioms LambertDigits.Transcendence.LinearForms.cw_budget_log_denominator_lcm
