import LambertDigits.Transcendence.LinearForms.ValueGapDenominator
import LambertDigits.Transcendence.LinearForms.ParameterBudgets

/-! Denominator budget for the exactly defined algebraic half-jet. -/

noncomputable section

namespace LambertDigits.Transcendence.LinearForms

theorem cw_dyadic_log_budget (d ν : ℕ) (B : ℝ) (J : ℕ)
    (hν : 2 ≤ ν) (hJ : J < (cwParameters d ν B).last) :
    ((J + 1 : ℕ) : ℝ) * Real.log 2 ≤ 6 * (ν : ℝ) := by
  have hp : 2 ^ (J + 1) < ν ^ 6 :=
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.succ_le_of_lt hJ)).trans_lt
      (cw_dyadic_window ν hν).1
  have hν0 : (0 : ℝ) < ν := by exact_mod_cast (show 0 < ν by omega)
  have hle : (2 : ℝ) ^ (J + 1) ≤ (ν : ℝ) ^ 6 := by exact_mod_cast hp.le
  have hlog := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hle
  rw [Real.log_pow, Real.log_pow] at hlog
  have hνlog := Real.log_le_sub_one_of_pos hν0
  norm_num only [Nat.cast_ofNat] at hlog
  linarith

theorem cw_budget_two_RM (d ν : ℕ) (B : ℝ) (hν : 2 ≤ ν) (hB : 2 ≤ B) :
    ((2 * (cwParameters d ν B).R * (cwParameters d ν B).M : ℕ) : ℝ) ≤
      48 * (d : ℝ) * (ν : ℝ) ^ 6 * (1 + Real.log B) := by
  have hR := (cw_R_bounds d ν B (by omega) hB).2
  have hh := mul_le_mul_of_nonneg_left hR
    (show 0 ≤ 24 * (d : ℝ) * (ν : ℝ) ^ 5 by positivity)
  calc
    ((2 * (cwParameters d ν B).R * (cwParameters d ν B).M : ℕ) : ℝ) =
        (24 * (d : ℝ) * (ν : ℝ) ^ 5) * (cwParameters d ν B).R := by
          simp only [cwParameters, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
          ring
    _ ≤ (24 * (d : ℝ) * (ν : ℝ) ^ 5) * (2 * (ν : ℝ) * (1 + Real.log B)) := hh
    _ = _ := by ring

theorem cw_budget_rational_denominator (d ν : ℕ) (B : ℝ) (J : ℕ)
    (hν : 2 ≤ ν) (hB : 2 ≤ B) (hJ : J < (cwParameters d ν B).last) :
    ((2 * (cwParameters d ν B).R * (cwParameters d ν B).M : ℕ) : ℝ) *
        (((J + 1 : ℕ) : ℝ) * Real.log 2) ≤
      288 * (d : ℝ) * cwScale ν 7 B := by
  have hlog := cw_dyadic_log_budget d ν B J hν hJ
  have hRM := cw_budget_two_RM d ν B hν hB
  have hlog0 : 0 ≤ ((J + 1 : ℕ) : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hbound0 : 0 ≤ 48 * (d : ℝ) * (ν : ℝ) ^ 6 * (1 + Real.log B) := by
    have hW := cw_weight_one_le hB
    positivity
  have hh := mul_le_mul hRM hlog hlog0 hbound0
  calc
    _ ≤ (48 * (d : ℝ) * (ν : ℝ) ^ 6 * (1 + Real.log B)) * (6 * (ν : ℝ)) := hh
    _ = _ := by unfold cwScale; ring

theorem cw_budget_dyadic_derivative_denominator (d ν : ℕ) (B : ℝ) (J : ℕ)
    (hν : 2 ≤ ν) (hB : 2 ≤ B) (hJ : J < (cwParameters d ν B).last) :
    ((J * (cwParameters d ν B).T : ℕ) : ℝ) * Real.log 2 ≤ 6 * cwScale ν 7 B := by
  have hlog := cw_dyadic_log_budget d ν B J hν hJ
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hJlog : (J : ℝ) * Real.log 2 ≤ 6 * (ν : ℝ) := by
    push_cast at hlog
    nlinarith
  have hh := mul_le_mul_of_nonneg_left hJlog (show 0 ≤ (ν : ℝ) ^ 6 by positivity)
  have hW := cw_weight_one_le hB
  have hX : (ν : ℝ) ^ 7 ≤ cwScale ν 7 B := by
    unfold cwScale
    nlinarith [pow_nonneg (Nat.cast_nonneg ν : (0 : ℝ) ≤ ν) 7]
  simp only [cwParameters, Nat.cast_mul, Nat.cast_pow]
  nlinarith [hh]

theorem cwHalfJetDenominator_log_le (d ν : ℕ) (B : ℝ) (q J : ℕ)
    (hd : 1 ≤ d) (hν : 2 ≤ ν) (hB : 2 ≤ B) (hq : 1 ≤ q) (hqB : (q : ℝ) ≤ B)
    (hJ : J < (cwParameters d ν B).last) :
    Real.log (cwHalfJetDenominator (cwParameters d ν B) q J : ℝ) ≤
      310 * (d : ℝ) * cwScale ν 7 B := by
  let P := cwParameters d ν B
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hL0 : (0 : ℝ) < feldmanLcm P.R := by exact_mod_cast feldmanLcm_pos P.R
  have hqlog := mul_le_mul_of_nonneg_left (Real.log_le_log hq0 hqB)
    (Nat.cast_nonneg P.T : (0 : ℝ) ≤ _)
  have hqbudget : (P.T : ℝ) * Real.log q ≤ cwScale ν 7 B :=
    hqlog.trans (cw_budget_T_log d ν B hν hB)
  have hr := cw_budget_rational_denominator d ν B J hν hB hJ
  have hL := cw_budget_log_denominator_lcm d ν B hν hB
  have hD := cw_budget_dyadic_derivative_denominator d ν B J hν hB hJ
  have hX0 : 0 ≤ cwScale ν 7 B := by
    have hW := cw_weight_one_le hB
    unfold cwScale
    positivity
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hbig := mul_le_mul_of_nonneg_right hdR hX0
  have heq : Real.log (cwHalfJetDenominator P q J : ℝ) =
      ((2 * P.R * P.M : ℕ) : ℝ) * (((J + 1 : ℕ) : ℝ) * Real.log 2) +
        (P.T : ℝ) * Real.log (feldmanLcm P.R : ℝ) +
        ((J * P.T : ℕ) : ℝ) * Real.log 2 + (P.T : ℝ) * Real.log q := by
    simp only [cwHalfJetDenominator, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  rw [heq]
  change _ ≤ _ at hr hL hD
  dsimp [P] at hqbudget ⊢
  nlinarith

theorem cwHalfJetDenominator_le_exp (d ν : ℕ) (B : ℝ) (q J : ℕ)
    (hd : 1 ≤ d) (hν : 2 ≤ ν) (hB : 2 ≤ B) (hq : 1 ≤ q) (hqB : (q : ℝ) ≤ B)
    (hJ : J < (cwParameters d ν B).last) :
    (cwHalfJetDenominator (cwParameters d ν B) q J : ℝ) ≤
      Real.exp (310 * (d : ℝ) * cwScale ν 7 B) := by
  apply (Real.log_le_iff_le_exp (by
    exact_mod_cast cwHalfJetDenominator_pos (cwParameters d ν B) q J hq)).mp
  exact cwHalfJetDenominator_log_le d ν B q J hd hν hB hq hqB hJ

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.cw_dyadic_log_budget
#print axioms LambertDigits.Transcendence.LinearForms.cw_budget_two_RM
#print axioms LambertDigits.Transcendence.LinearForms.cw_budget_rational_denominator
#print axioms LambertDigits.Transcendence.LinearForms.cw_budget_dyadic_derivative_denominator
#print axioms LambertDigits.Transcendence.LinearForms.cwHalfJetDenominator_log_le
#print axioms LambertDigits.Transcendence.LinearForms.cwHalfJetDenominator_le_exp
