import LambertDigits.Profiles.Adaptive.ExponentialProfileExtension
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Gaussian integrability of the final paper's exponential profile envelope -/

noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped Classical NNReal

namespace LambertDigits.Profiles.Adaptive

/-- Paper: prop:bounded (Proposition F.33), Steps 2--3.
The absolute exponential is controlled by its two signed exponentials.
-/
theorem exponentialAbsLeSignedSum (a x : ℝ) :
    exp (a * |x|) ≤ exp (a * x) + exp ((-a) * x) := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (exp_pos _).le
  · rw [abs_of_neg (lt_of_not_ge hx)]
    have he : a * (-x) = (-a) * x := by ring
    rw [he]
    exact le_add_of_nonneg_left (exp_pos _).le

/-- Paper: prop:bounded (Proposition F.33), Steps 2--3.
Every fixed exponential in |x| is integrable under every real Gaussian law.
-/
theorem gaussianAbsoluteRpowIntegrable {M : ℝ} (hM : 0 < M) (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ => M ^ |x|) (gaussianReal μ v) := by
  have hmajor := (integrable_exp_mul_gaussianReal (μ := μ) (v := v) (log M)).add
    (integrable_exp_mul_gaussianReal (μ := μ) (v := v) (-log M))
  apply hmajor.mono'
    (((Real.continuous_const_rpow hM.ne').comp continuous_abs).aestronglyMeasurable)
  exact ae_of_all _ fun x => by
    change ‖M ^ |x|‖ ≤ exp (log M * x) + exp ((-log M) * x)
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hM _), Real.rpow_def_of_pos hM]
    exact exponentialAbsLeSignedSum (log M) x

/-- Paper: prop:bounded (Proposition F.33), Step 2.
The actual limiting variable ξ_t=g(t+G) has finite first absolute moment,
using the exponential envelope rather than the original linear one.
-/
theorem ExponentialLimitProfile.shiftedGaussianIntegrable
    {g : ℝ → ℤ} {C M : ℝ} (hg : ExponentialLimitProfile g C M)
    (hC : 0 ≤ C) (hM : 1 ≤ M) (t : ℝ) :
    Integrable (fun x : ℝ => (g (t + x) : ℝ)) (gaussianReal 0 1) := by
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hmajor := (gaussianAbsoluteRpowIntegrable hM0 0 1).const_mul (C * M ^ |t|)
  have hmeas : Measurable (fun x : ℝ => (g (t + x) : ℝ)) :=
    (continuous_of_discreteTopology : Continuous (fun n : ℤ => (n : ℝ))).measurable.comp
      (hg.monotone.measurable.comp (measurable_const.add measurable_id))
  apply hmajor.mono' hmeas.aestronglyMeasurable
  exact ae_of_all _ fun x => by
    have hpow : M ^ |t + x| ≤ M ^ |t| * M ^ |x| := by
      calc
        M ^ |t + x| ≤ M ^ (|t| + |x|) := Real.rpow_le_rpow_of_exponent_le hM (abs_add_le t x)
        _ = _ := Real.rpow_add hM0 _ _
    calc
      ‖(g (t + x) : ℝ)‖ = |(g (t + x) : ℝ)| := Real.norm_eq_abs _
      _ ≤ C * M ^ |t + x| := hg.growth (t + x)
      _ ≤ C * (M ^ |t| * M ^ |x|) := mul_le_mul_of_nonneg_left hpow hC
      _ = (C * M ^ |t|) * M ^ |x| := by ring

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.exponentialAbsLeSignedSum
#print axioms LambertDigits.Profiles.Adaptive.gaussianAbsoluteRpowIntegrable
#print axioms LambertDigits.Profiles.Adaptive.ExponentialLimitProfile.shiftedGaussianIntegrable
