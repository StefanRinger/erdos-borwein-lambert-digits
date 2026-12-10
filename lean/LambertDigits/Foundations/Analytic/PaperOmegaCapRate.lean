import LambertDigits.Collision.GlobalRates

/-!
# The literal Omega cap absorbs the ninth power of the outer lambda
-/

noncomputable section
open Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: eq:res-global-bad (Equation C.9), the full simultaneous
Omega-cap majorant, multiplied by lambda to the ninth power, tends to zero. -/
theorem twiceGlobalBetaPowerNineTendsto :
    Tendsto (fun X => lambda X ^ (9 : ℕ) * (2 * globalBeta X)) atTop (𝓝 0) := by
  let c : ℝ := 18 * exp (momentError (3 / 2))
  have hcap : Tendsto (fun X => c *
      (lambda X ^ (11 : ℕ) * (3 / 2 : ℝ) ^ (-(w X : ℝ)) *
        exp (10 * log (lambda X)))) atTop (𝓝 0) := by
    have h := (LambertDigits.Arithmetic.Model.PaperParameter.cap_rate_tendsto
      (z := (3 / 2 : ℝ)) (by norm_num) 8 10).const_mul c
    norm_num only [show (8 : ℝ) + 3 = 11 by norm_num, rpow_ofNat, mul_zero] at h
    exact h
  apply squeeze_zero' ?_ ?_ hcap
  · filter_upwards [lambda_tendsto.eventually_ge_atTop 0] with X hlam
    exact mul_nonneg (pow_nonneg hlam _) (mul_nonneg (by norm_num) (globalBeta_nonneg X))
  · filter_upwards [eventually_H_le_two_sq, lambda_tendsto.eventually_ge_atTop 1]
      with X hH hlam
    have hlam0 : 0 ≤ lambda X := by linarith
    have hlam2 : (1 : ℝ) ≤ lambda X ^ (2 : ℕ) := one_le_pow₀ hlam
    have hH1 : ((H X + 1 : ℕ) : ℝ) ≤ 3 * lambda X ^ (2 : ℕ) := by
      push_cast
      linarith
    have hcoef : lambda X ^ (9 : ℕ) * (2 * (3 * (H X + 1 : ℕ))) ≤
        18 * lambda X ^ (11 : ℕ) := by
      calc
        _ ≤ lambda X ^ (9 : ℕ) * (2 * (3 * (3 * lambda X ^ (2 : ℕ)))) := by gcongr
        _ = _ := by ring
    calc
      lambda X ^ (9 : ℕ) * (2 * globalBeta X) =
          (lambda X ^ (9 : ℕ) * (2 * (3 * (H X + 1 : ℕ)))) *
            (3 / 2 : ℝ) ^ (-(w X : ℝ)) *
              exp (10 * log (lambda X) + momentError (3 / 2)) := by
        unfold globalBeta
        ring
      _ ≤ (18 * lambda X ^ (11 : ℕ)) * (3 / 2 : ℝ) ^ (-(w X : ℝ)) *
          exp (10 * log (lambda X) + momentError (3 / 2)) := by gcongr
      _ = c * (lambda X ^ (11 : ℕ) * (3 / 2 : ℝ) ^ (-(w X : ℝ)) *
          exp (10 * log (lambda X))) := by
        dsimp [c]
        rw [exp_add]
        ring

/-- Paper: eq:res-global-bad (Equation C.9), the common signed Omega
cap cost is eventually bounded by lambda to minus nine. -/
theorem twiceGlobalBetaLePowerNine :
    ∀ᶠ X : ℝ in atTop, 2 * globalBeta X ≤ (lambda X) ^ (-9 : ℝ) := by
  filter_upwards [twiceGlobalBetaPowerNineTendsto.eventually
    (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    lambda_tendsto.eventually_gt_atTop 0] with X hsmall hlam
  have hbound : 2 * globalBeta X ≤ 1 / lambda X ^ (9 : ℕ) :=
    (le_div_iff₀ (pow_pos hlam 9)).mpr (by nlinarith)
  simpa only [rpow_neg hlam.le, rpow_ofNat, one_div] using hbound

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.twiceGlobalBetaPowerNineTendsto
#print axioms LambertDigits.Foundations.Analytic.twiceGlobalBetaLePowerNine
