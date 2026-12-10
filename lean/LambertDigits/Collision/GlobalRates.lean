import LambertDigits.Collision.GlobalMertens

/-!
# The actual global exception vanishes after the entire pair sum

The exceptional proportion β_X
is determined jointly for all gaps; H·β_X/L₀ then remains small as well.
All constants are explicit, with no new assumption.
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical

namespace LambertDigits.Collision

/-- An explicit majorant for the common exception, independent of the inner u. -/
def globalBeta (X : ℝ) : ℝ :=
  3 * (H X + 1 : ℕ) * (3 / 2 : ℝ) ^ (-(w X : ℝ)) *
    exp (10 * log (lambda X) + momentError (3 / 2))

theorem globalBeta_nonneg (X : ℝ) : 0 ≤ globalBeta X := by
  unfold globalBeta
  positivity

/-- The same β_X applies at every inner scale. No exceptional set depends
on a frequency or an individual pair gap. -/
theorem global_exception_uniform :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, sqrt X ≤ u →
      globalException X u ≤ globalBeta X := by
  filter_upwards [outside_prime_sum_uniform, eventually_H_le_sqrt,
    tendsto_sqrt_atTop.eventually_ge_atTop 1] with X hsum hH hsqrt
  intro u hu
  refine (global_exception_moment_le (hsqrt.trans hu) (hH.trans hu)
    (z := (3 / 2 : ℝ)) (by norm_num) (by norm_num)).trans ?_
  unfold globalBeta
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  have hh := hsum u hu
  nlinarith

/-- The pair sum, including its prefactor 1/L₀, retains a vanishing total
loss; in particular, no factor H is missing. -/
theorem H_mul_globalBeta_div_L₀_tendsto :
    Tendsto (fun X => (H X : ℝ) * globalBeta X / L₀ X) atTop (𝓝 0) := by
  let c : ℝ := 18 * exp (momentError (3 / 2))
  have hcap : Tendsto (fun X => c *
      (lambda X ^ (4 : ℕ) * (3 / 2 : ℝ) ^ (-(w X : ℝ)) *
        exp (10 * log (lambda X)))) atTop (𝓝 0) := by
    have hh := (LambertDigits.Arithmetic.Model.PaperParameter.cap_rate_tendsto
      (z := (3 / 2 : ℝ)) (by norm_num) 1 10).const_mul c
    norm_num only [show (1 : ℝ) + 3 = 4 by norm_num, rpow_ofNat, mul_zero] at hh
    exact hh
  apply squeeze_zero' ?_ ?_ hcap
  · filter_upwards [lambda_tendsto.eventually_ge_atTop 0] with X hlam
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (globalBeta_nonneg X))
      (rpow_nonneg hlam _)
  · filter_upwards [eventually_H_le_two_sq, lambda_tendsto.eventually_ge_atTop 1]
      with X hH hlam
    have hlam2 : (1 : ℝ) ≤ lambda X ^ (2 : ℕ) := one_le_pow₀ hlam
    have hH1 : ((H X + 1 : ℕ) : ℝ) ≤ 3 * lambda X ^ (2 : ℕ) := by
      push_cast
      linarith
    have hL : 1 ≤ L₀ X := one_le_rpow hlam (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hcoef : (H X : ℝ) * (3 * (H X + 1 : ℕ)) ≤ 18 * lambda X ^ (4 : ℕ) := by
      calc
        _ ≤ (2 * lambda X ^ (2 : ℕ)) * (3 * (3 * lambda X ^ (2 : ℕ))) := by
          gcongr
        _ = _ := by ring
    calc
      (H X : ℝ) * globalBeta X / L₀ X ≤ (H X : ℝ) * globalBeta X :=
        div_le_self (mul_nonneg (Nat.cast_nonneg _) (globalBeta_nonneg X)) hL
      _ = ((H X : ℝ) * (3 * (H X + 1 : ℕ))) *
          (3 / 2 : ℝ) ^ (-(w X : ℝ)) *
            exp (10 * log (lambda X) + momentError (3 / 2)) := by
        unfold globalBeta
        ring
      _ ≤ (18 * lambda X ^ (4 : ℕ)) * (3 / 2 : ℝ) ^ (-(w X : ℝ)) *
            exp (10 * log (lambda X) + momentError (3 / 2)) := by
        gcongr
      _ = c * (lambda X ^ (4 : ℕ) * (3 / 2 : ℝ) ^ (-(w X : ℝ)) *
            exp (10 * log (lambda X))) := by
        dsimp [c]
        rw [exp_add]
        ring

/-- The threshold form directly for the actual exception at every inner scale. -/
theorem global_exception_kernel_cost_uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, sqrt X ≤ u →
      (H X : ℝ) * globalException X u / L₀ X ≤ ε := by
  filter_upwards [global_exception_uniform,
    H_mul_globalBeta_div_L₀_tendsto.eventually (ge_mem_nhds hε),
    lambda_tendsto.eventually_ge_atTop 0] with X hbad hlimit hlam
  intro u hu
  refine le_trans ?_ hlimit
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hbad u hu) (Nat.cast_nonneg _)) (rpow_nonneg hlam _)

#print axioms global_exception_uniform
#print axioms H_mul_globalBeta_div_L₀_tendsto
#print axioms global_exception_kernel_cost_uniform

end LambertDigits.Collision
