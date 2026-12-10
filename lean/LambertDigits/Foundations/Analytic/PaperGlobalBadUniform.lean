import LambertDigits.Foundations.Analytic.PaperGlobalBadFinite
import LambertDigits.Foundations.Analytic.PaperDivisibilityRate
import LambertDigits.Foundations.Analytic.PaperOmegaCapRate

/-! # The literal simultaneous the corresponding statement bad-event bound on every real inner scale
-/

noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped Classical Topology BigOperators
namespace LambertDigits.Foundations.Analytic
set_option backward.isDefEq.respectTransparency false

/-- Paper: eq:res-global-bad (Equation C.9), a single uniform majorant
for the literal common event, with all signed shifts and the full outside Omega. -/
theorem paperGlobalBadMassMajorantUniform :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, sqrt X ≤ u →
      paperGlobalBadMass X u ≤
        3 * (2 * H X + 1 : ℕ) *
          (1 / (P X : ℝ) + (P X : ℝ) * (lambda X) ^ (-30 : ℝ)) +
            2 * globalBeta X := by
  filter_upwards [outside_prime_sum_uniform, eventually_H_le_sqrt,
    tendsto_sqrt_atTop.eventually_ge_atTop 1,
    lambda_tendsto.eventually_ge_atTop 1] with X hsum hH hsqrt hlam
  intro u hu
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one (hsqrt.trans hu)
  have hlam0 : 0 < lambda X := lt_of_lt_of_le zero_lt_one hlam
  have hP : 1 ≤ P X := by
    exact_mod_cast ((one_le_pow₀ hlam : (1 : ℝ) ≤ lambda X ^ (12 : ℕ)).trans
      (Nat.le_ceil _))
  have hexp : exp (((3 / 2 : ℝ) - 1) * outsidePrimeSum X u + momentError (3 / 2)) ≤
      exp (10 * log (lambda X) + momentError (3 / 2)) := by
    apply exp_le_exp.mpr
    nlinarith [hsum u hu]
  have hcoef : (3 : ℝ) * ((2 * H X + 1 : ℕ) : ℝ) ≤
      2 * (3 * ((H X + 1 : ℕ) : ℝ)) := by
    push_cast
    linarith
  have homega : 3 * (2 * H X + 1 : ℕ) *
      ((3 / 2 : ℝ) ^ (-(w X : ℝ)) *
        exp (((3 / 2 : ℝ) - 1) * outsidePrimeSum X u + momentError (3 / 2))) ≤
      2 * globalBeta X := by
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef
        (show 0 ≤ (3 / 2 : ℝ) ^ (-(w X : ℝ)) from by positivity))
      (exp_pos (10 * log (lambda X) + momentError (3 / 2))).le
    calc
      _ ≤ 3 * (2 * H X + 1 : ℕ) *
          ((3 / 2 : ℝ) ^ (-(w X : ℝ)) *
            exp (10 * log (lambda X) + momentError (3 / 2))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity)
      _ ≤ _ := by
        unfold globalBeta
        convert hh using 1 <;> ring
  calc
    paperGlobalBadMass X u ≤ 3 * (2 * H X + 1 : ℕ) *
        (1 / (P X : ℝ) + (P X : ℝ) * (lambda X) ^ (-30 : ℝ) +
          (3 / 2 : ℝ) ^ (-(w X : ℝ)) *
            exp (((3 / 2 : ℝ) - 1) * outsidePrimeSum X u + momentError (3 / 2))) :=
      paperGlobalBadMassMomentLe hu0 (hH.trans hu) hP hlam0
        (z := (3 / 2 : ℝ)) (by norm_num) (by norm_num)
    _ = 3 * (2 * H X + 1 : ℕ) *
        (1 / (P X : ℝ) + (P X : ℝ) * (lambda X) ^ (-30 : ℝ)) +
        3 * (2 * H X + 1 : ℕ) *
          ((3 / 2 : ℝ) ^ (-(w X : ℝ)) *
            exp (((3 / 2 : ℝ) - 1) * outsidePrimeSum X u + momentError (3 / 2))) := by ring
    _ ≤ _ := add_le_add le_rfl homega

/-- Paper: eq:res-global-bad (Equation C.9), the literal simultaneous
bad event has arithmetic mass at most 46 lambda^(-9), uniformly over
every original real scale sqrt(X)≤u≤X. No stronger good event is imposed. -/
theorem paperGlobalBadMassUniform :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      paperGlobalBadMass X u ≤ 46 * (lambda X) ^ (-9 : ℝ) := by
  filter_upwards [paperGlobalBadMassMajorantUniform, twiceGlobalBetaLePowerNine,
    lambda_tendsto.eventually_ge_atTop 1] with X hmass homega hlam
  intro u hu
  exact (hmass u hu.1).trans (by nlinarith [paperDivisibilityRateLe hlam])

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.paperGlobalBadMassMajorantUniform
#print axioms LambertDigits.Foundations.Analytic.paperGlobalBadMassUniform
