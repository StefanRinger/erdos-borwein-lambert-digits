import LambertDigits.Foundations.Analytic.AntipinningPowerBounds
import LambertDigits.NumberFields.Galois.ResonanceRates

/-!
# The explicit active arithmetic antipinning rate on real scales
-/

noncomputable section
open Filter LambertDigits.Arithmetic.Model
open scoped Topology
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.NumberFields.Galois.ActiveSourceModel

/-- Paper: eq:arith-antipin (Equation B.40), the two terms printed.
-/
def arithmeticAntipinningRate (Y : ℝ) : ℝ :=
  lambda Y ^ (-1 / 4 : ℝ) +
    nu Y ^ (-9 / 32 : ℝ) * Real.log (2 + nu Y)

/-- Paper: eq:arith-antipin (Equation B.40), the printed rate tends to zero
on the unchanged real source. -/
theorem arithmeticAntipinningRateTendsto :
    Tendsto arithmeticAntipinningRate atTop (𝓝 0) := by
  have hfirst : Tendsto (fun Y : ℝ => lambda Y ^ (-1 / 4 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp lambda_tendsto
  have hsecond : Tendsto
      (fun Y : ℝ => nu Y ^ (-9 / 32 : ℝ) * Real.log (2 + nu Y)) atTop (𝓝 0) := by
    have hlim := (log_nu_pow_div_tendsto (9 / 32) (by norm_num) 1).const_mul 2
    simp only [pow_one, mul_zero] at hlim
    apply squeeze_zero' (g := fun Y => 2 * (Real.log (nu Y) / nu Y ^ (9 / 32 : ℝ)))
      ?_ ?_ hlim
    · filter_upwards [nu_tendsto.eventually_ge_atTop 16] with Y hν
      exact mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (Real.log_nonneg (by linarith))
    · filter_upwards [nu_tendsto.eventually_ge_atTop 16] with Y hν
      have hn : 0 ≤ nu Y := by linarith
      rw [show (-9 / 32 : ℝ) = -(9 / 32) by norm_num, Real.rpow_neg hn]
      calc
        _ = Real.log (2 + nu Y) / nu Y ^ (9 / 32 : ℝ) := by ring
        _ ≤ (2 * Real.log (nu Y)) / nu Y ^ (9 / 32 : ℝ) :=
          div_le_div_of_nonneg_right (log_shift_le_twice Y (by linarith))
            (Real.rpow_nonneg hn _)
        _ = _ := by ring
  change Tendsto (fun Y : ℝ => lambda Y ^ (-1 / 4 : ℝ) +
    nu Y ^ (-9 / 32 : ℝ) * Real.log (2 + nu Y)) atTop (𝓝 0)
  simpa only [add_zero] using hfirst.add hsecond

/-- Paper: eq:arith-antipin (Equation B.40), the actual active Poisson
antipinning majorant has the full printed quantitative rate. -/
theorem activeAntipinningMajorantBound {P₀ : Set ℕ} {κ : ℝ}
    (hκ : 0 < κ) (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P₀ κ)
    {A h : ℝ} (hA : 0 ≤ A) (hh : 0 < h) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      2 * Real.sqrt (eta P₀ Y) +
          3 * m1 Y * LambertDigits.Arithmetic.Model.PaperArray.normBudget A h Y /
            Real.log (1 / eta P₀ Y) ≤ C * arithmeticAntipinningRate Y := by
  let C₁ := 2 * Real.sqrt 2 * (κ / 2) ^ (-1 / 4 : ℝ)
  let C₂ := 864 * A / h
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  refine ⟨C₁ + C₂ + 1, by positivity, ?_⟩
  filter_upwards [mean_eventually_lower hκ hM,
    lambda_tendsto.eventually_gt_atTop 0,
    nu_tendsto.eventually_ge_atTop 16,
    eventually_log_eta_lower hκ hM] with Y hμ hlam hν hlog
  have hfirst : 2 * Real.sqrt (eta P₀ Y) ≤ C₁ * lambda Y ^ (-1 / 4 : ℝ) := by
    have hroot := poissonAtomCapSquareRootBound (by positivity : 0 < κ / 2) hlam hμ
    have htwo := mul_le_mul_of_nonneg_left hroot (by norm_num : (0 : ℝ) ≤ 2)
    simpa only [eta, C₁, mul_assoc] using htwo
  have hbudget := antipinningProductRateBound hν (rho_majorant_nonneg Y)
    (rho_majorant_le Y hν) (log_w_nonneg Y) (log_w_le Y (by linarith)) hlog
  have hsecond : 3 * m1 Y * LambertDigits.Arithmetic.Model.PaperArray.normBudget A h Y /
      Real.log (1 / eta P₀ Y) ≤
        C₂ * (nu Y ^ (-9 / 32 : ℝ) * Real.log (2 + nu Y)) := by
    have hhbudget := mul_le_mul_of_nonneg_left hbudget
      (by positivity : (0 : ℝ) ≤ 36 * A / h)
    dsimp only [m1, LambertDigits.Arithmetic.Model.PaperArray.normBudget]
    dsimp only [C₂]
    convert hhbudget using 1 <;> ring
  have hlam0 : 0 ≤ lambda Y ^ (-1 / 4 : ℝ) := Real.rpow_nonneg hlam.le _
  have hnu0 : 0 ≤ nu Y ^ (-9 / 32 : ℝ) * Real.log (2 + nu Y) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg (by linarith))
  have hsum := add_le_add hfirst hsecond
  unfold arithmeticAntipinningRate
  nlinarith [mul_nonneg hC₂ hlam0, mul_nonneg hC₁.le hnu0]

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.arithmeticAntipinningRateTendsto
#print axioms LambertDigits.Foundations.Analytic.activeAntipinningMajorantBound
