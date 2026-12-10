import LambertDigits.Foundations.Analytic.PaperGlobalEvent

/-! # The literal simultaneous divisibility errors on the outer scale -/

noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped Classical Topology BigOperators
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: eq:res-global-bad (Equation C.9), the two divisibility costs
for every signed gap together are at most forty-five lambda to minus nine. -/
theorem paperDivisibilityRateLe {X : ℝ} (hlambda : 1 ≤ lambda X) :
    3 * (2 * H X + 1 : ℕ) *
      (1 / (P X : ℝ) + (P X : ℝ) * (lambda X) ^ (-30 : ℝ)) ≤
        45 * (lambda X) ^ (-9 : ℝ) := by
  have hlambda0 : 0 < lambda X := lt_of_lt_of_le zero_lt_one hlambda
  have hsquare : (1 : ℝ) ≤ lambda X ^ (2 : ℕ) := one_le_pow₀ hlambda
  have hpower : (1 : ℝ) ≤ lambda X ^ (12 : ℕ) := one_le_pow₀ hlambda
  have hHceil := Nat.ceil_lt_add_one (sq_nonneg (lambda X))
  change (H X : ℝ) < lambda X ^ (2 : ℕ) + 1 at hHceil
  have hPceil := Nat.ceil_lt_add_one (pow_nonneg hlambda0.le (12 : ℕ))
  change (P X : ℝ) < lambda X ^ (12 : ℕ) + 1 at hPceil
  have hgap : ((2 * H X + 1 : ℕ) : ℝ) ≤ 5 * lambda X ^ (2 : ℕ) := by
    push_cast
    linarith
  have hPlo : lambda X ^ (12 : ℕ) ≤ (P X : ℝ) := Nat.le_ceil _
  have hPhi : (P X : ℝ) ≤ 2 * lambda X ^ (12 : ℕ) := by linarith
  have hrec : 1 / (P X : ℝ) ≤ 1 / lambda X ^ (12 : ℕ) :=
    one_div_le_one_div_of_le (pow_pos hlambda0 12) hPlo
  have hbody : 1 / (P X : ℝ) + (P X : ℝ) * (lambda X) ^ (-30 : ℝ) ≤
      1 / lambda X ^ (12 : ℕ) +
        (2 * lambda X ^ (12 : ℕ)) * (lambda X) ^ (-30 : ℝ) :=
    add_le_add hrec (mul_le_mul_of_nonneg_right hPhi (by positivity))
  have hdivide : lambda X ^ (-10 : ℝ) =
      lambda X ^ (2 : ℕ) / lambda X ^ (12 : ℕ) := by
    have h := rpow_sub hlambda0 (2 : ℝ) 12
    norm_num only [show (2 : ℝ) - 12 = -10 by norm_num, rpow_ofNat] at h
    exact h
  have hproduct : lambda X ^ (14 : ℕ) * lambda X ^ (-30 : ℝ) =
      lambda X ^ (-16 : ℝ) := by
    have h := rpow_add hlambda0 (14 : ℝ) (-30)
    norm_num only [show (14 : ℝ) + -30 = -16 by norm_num, rpow_ofNat] at h
    exact h.symm
  calc
    _ ≤ (15 * lambda X ^ (2 : ℕ)) *
        (1 / lambda X ^ (12 : ℕ) +
          (2 * lambda X ^ (12 : ℕ)) * (lambda X) ^ (-30 : ℝ)) := by
      apply mul_le_mul _ hbody (by positivity) (by positivity)
      nlinarith
    _ = 15 * (lambda X ^ (2 : ℕ) / lambda X ^ (12 : ℕ)) +
        30 * (lambda X ^ (14 : ℕ) * lambda X ^ (-30 : ℝ)) := by ring
    _ = 15 * lambda X ^ (-10 : ℝ) + 30 * lambda X ^ (-16 : ℝ) := by
      rw [← hdivide, hproduct]
    _ ≤ _ := by
      have h10 := rpow_le_rpow_of_exponent_le hlambda (show (-10 : ℝ) ≤ -9 by norm_num)
      have h16 := rpow_le_rpow_of_exponent_le hlambda (show (-16 : ℝ) ≤ -9 by norm_num)
      linarith

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.paperDivisibilityRateLe
