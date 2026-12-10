import LambertDigits.Pairs.FixedGap.SkellamBounds
import LambertDigits.Pairs.FixedGap.GaussianMoments

/-!
# Fourier coefficients in the local Skellam law

The definitions here are the literal Fourier integrals. Their identification
with the actual Poisson difference probabilities is a separate step.
-/

noncomputable section
open MeasureTheory

namespace LambertDigits.Pairs.FixedGap

/-- Paper: app:proof-single-gap (Appendix C.2), the exact real
characteristic function after the substitution x = 2πθ. -/
def skellamWeight (μ x : ℝ) : ℝ := Real.exp (-2 * μ * (1 - Real.cos x))

/-- Paper: app:proof-single-gap (Appendix C.2), the Fourier integral
for the j-th mass, before identifying it with the Poisson pair sum. -/
def skellamFourierMass (μ : ℝ) (j : ℤ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ x in Set.Icc (-Real.pi) Real.pi,
    skellamWeight μ x * Real.cos ((j : ℝ) * x)

/-- Paper: app:proof-single-gap (Appendix C.2), continuity of the
exact characteristic function. -/
theorem skellamWeightContinuous (μ : ℝ) : Continuous (skellamWeight μ) := by
  unfold skellamWeight
  fun_prop

/-- Paper: app:proof-single-gap (Appendix C.2), the difference from
the zero Fourier coefficient has a nonnegative integrand. -/
theorem skellamFourierDifferenceIdentity (μ : ℝ) (j : ℤ) :
    skellamFourierMass μ 0 - skellamFourierMass μ j =
      (1 / (2 * Real.pi)) * ∫ x in Set.Icc (-Real.pi) Real.pi,
        skellamWeight μ x * (1 - Real.cos ((j : ℝ) * x)) := by
  unfold skellamFourierMass
  simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
  have hi : IntegrableOn
      (fun x : ℝ => skellamWeight μ x * Real.cos ((j : ℝ) * x))
      (Set.Icc (-Real.pi) Real.pi) := by
    apply Continuous.integrableOn_Icc
    exact (skellamWeightContinuous μ).mul (by fun_prop)
  rw [← mul_sub, ← integral_sub (skellamWeightContinuous μ).integrableOn_Icc hi]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  ring

/-- Paper: app:proof-single-gap (Appendix C.2), the zero coefficient
dominates every other coefficient, without an asymptotic assumption. -/
theorem skellamFourierDifferenceNonnegative (μ : ℝ) (j : ℤ) :
    0 ≤ skellamFourierMass μ 0 - skellamFourierMass μ j := by
  rw [skellamFourierDifferenceIdentity]
  apply mul_nonneg (by positivity)
  apply integral_nonneg
  intro x
  exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.cos_le_one _))

/-- Paper: app:proof-single-gap (Appendix C.2), the pointwise
quadratic bound for the difference between Fourier coefficients. -/
theorem skellamFourierDifferenceIntegrandBound {μ x : ℝ} (hμ : 0 ≤ μ)
    (hx : |x| ≤ Real.pi) (j : ℤ) :
    skellamWeight μ x * (1 - Real.cos ((j : ℝ) * x)) ≤
      ((j : ℝ) ^ 2 / 2) *
        (x ^ 2 * Real.exp (-((4 / Real.pi ^ 2) * μ) * x ^ 2)) := by
  have hw : skellamWeight μ x ≤ Real.exp (-((4 / Real.pi ^ 2) * μ) * x ^ 2) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (cosineGaussianLowerBound hx) hμ
    nlinarith
  have hj : 1 - Real.cos ((j : ℝ) * x) ≤ ((j : ℝ) * x) ^ 2 / 2 := by
    have := Real.one_sub_sq_div_two_le_cos (x := (j : ℝ) * x)
    linarith
  calc
    skellamWeight μ x * (1 - Real.cos ((j : ℝ) * x)) ≤
        Real.exp (-((4 / Real.pi ^ 2) * μ) * x ^ 2) *
          (((j : ℝ) * x) ^ 2 / 2) :=
      mul_le_mul hw hj (sub_nonneg.mpr (Real.cos_le_one _)) (Real.exp_pos _).le
    _ = _ := by ring

/-- Paper: app:proof-single-gap (Appendix C.2), the local quadratic
Fourier bound with its exact μ⁻³ᐟ² rate and a fixed Gaussian moment. -/
theorem skellamFourierDifferenceUpperBound {μ : ℝ} (hμ : 0 < μ) (j : ℤ) :
    skellamFourierMass μ 0 - skellamFourierMass μ j ≤
      ((j : ℝ) ^ 2 / (4 * Real.pi)) *
        (gaussianEvenMoment (4 / Real.pi ^ 2) 1 / (μ * Real.sqrt μ)) := by
  let c : ℝ := 4 / Real.pi ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hcm : 0 < c * μ := mul_pos hc hμ
  have hi : IntegrableOn
      (fun x : ℝ => skellamWeight μ x * (1 - Real.cos ((j : ℝ) * x)))
      (Set.Icc (-Real.pi) Real.pi) :=
    ((skellamWeightContinuous μ).mul (by fun_prop)).integrableOn_Icc
  have hgi : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-(c * μ) * x ^ 2)) := by
    simpa only [mul_one] using gaussianEvenMomentIntegrable hcm 1
  have hpoint := setIntegral_mono_on hi
    (hgi.const_mul ((j : ℝ) ^ 2 / 2)).integrableOn measurableSet_Icc
    (fun x hx => skellamFourierDifferenceIntegrandBound hμ.le (abs_le.mpr hx) j)
  rw [integral_const_mul] at hpoint
  have hwhole : (∫ x in Set.Icc (-Real.pi) Real.pi,
      x ^ 2 * Real.exp (-(c * μ) * x ^ 2)) ≤ gaussianEvenMoment (c * μ) 1 := by
    simpa only [gaussianEvenMoment, mul_one] using
      setIntegral_le_integral (s := Set.Icc (-Real.pi) Real.pi) hgi
        (Filter.Eventually.of_forall (fun x => mul_nonneg (sq_nonneg x) (Real.exp_pos _).le))
  have hint := hpoint.trans (mul_le_mul_of_nonneg_left hwhole (by positivity))
  rw [skellamFourierDifferenceIdentity]
  calc
    (1 / (2 * Real.pi)) * (∫ x in Set.Icc (-Real.pi) Real.pi,
        skellamWeight μ x * (1 - Real.cos ((j : ℝ) * x))) ≤
      (1 / (2 * Real.pi)) * (((j : ℝ) ^ 2 / 2) * gaussianEvenMoment (c * μ) 1) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = _ := by
      rw [gaussianEvenMomentScaling c hμ 1, pow_one]
      dsimp [c]
      ring

end LambertDigits.Pairs.FixedGap
