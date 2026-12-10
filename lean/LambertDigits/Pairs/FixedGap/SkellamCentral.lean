import LambertDigits.Pairs.FixedGap.SkellamFourier

/-!
# Quantitative estimate of the central Fourier coefficient

The fourth order comparison is integrated against a fixed Gaussian moment.
The omitted Gaussian tail is bounded by the fixed second moment. No
asymptotic normality assertion is used as an input.
-/

noncomputable section
open MeasureTheory

namespace LambertDigits.Pairs.FixedGap

/-- Paper: app:proof-single-gap (Appendix C.2), the unnormalized
zero-coefficient integral. -/
def skellamCentralIntegral (μ : ℝ) : ℝ :=
  ∫ x in Set.Icc (-Real.pi) Real.pi, skellamWeight μ x

/-- Paper: app:proof-single-gap (Appendix C.2), the Gaussian comparison
on the same finite interval. -/
def truncatedGaussianIntegral (μ : ℝ) : ℝ :=
  ∫ x in Set.Icc (-Real.pi) Real.pi, Real.exp (-μ * x ^ 2)

/-- Paper: app:proof-single-gap (Appendix C.2), the integrated fourth
order error is O(μ⁻³ᐟ²), with a fixed absolute constant. -/
theorem skellamCentralIntegralComparison {μ : ℝ} (hμ : 0 < μ) :
    0 ≤ skellamCentralIntegral μ - truncatedGaussianIntegral μ ∧
      skellamCentralIntegral μ - truncatedGaussianIntegral μ ≤
        gaussianEvenMoment (4 / Real.pi ^ 2) 2 / (12 * μ * Real.sqrt μ) := by
  let c : ℝ := 4 / Real.pi ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hw := (skellamWeightContinuous μ).integrableOn_Icc
    (a := -Real.pi) (b := Real.pi) (μ := volume)
  have hg := (integrable_exp_neg_mul_sq hμ).integrableOn
    (s := Set.Icc (-Real.pi) Real.pi)
  have heq : skellamCentralIntegral μ - truncatedGaussianIntegral μ =
      ∫ x in Set.Icc (-Real.pi) Real.pi,
        skellamWeight μ x - Real.exp (-μ * x ^ 2) := by
    exact (integral_sub hw hg).symm
  have hgi : Integrable (fun x : ℝ => x ^ 4 * Real.exp (-(c * μ) * x ^ 2)) := by
    simpa only [show (2 * 2 : ℕ) = 4 by decide] using
      gaussianEvenMomentIntegrable (mul_pos hc hμ) 2
  constructor
  · rw [heq]
    apply setIntegral_nonneg measurableSet_Icc
    intro x hx
    exact (skellamGaussianIntegrandBound hμ.le (abs_le.mpr hx)).1
  · have hpoint : (∫ x in Set.Icc (-Real.pi) Real.pi,
        skellamWeight μ x - Real.exp (-μ * x ^ 2)) ≤
        (μ / 12) * ∫ x in Set.Icc (-Real.pi) Real.pi,
          x ^ 4 * Real.exp (-(c * μ) * x ^ 2) := by
      rw [← integral_const_mul]
      apply setIntegral_mono_on (hw.sub hg) (hgi.const_mul (μ / 12)).integrableOn
        measurableSet_Icc
      intro x hx
      have h := (skellamGaussianIntegrandBound hμ.le (abs_le.mpr hx)).2
      convert h using 1 <;> dsimp [c, skellamWeight] <;> ring
    have hwhole : (∫ x in Set.Icc (-Real.pi) Real.pi,
        x ^ 4 * Real.exp (-(c * μ) * x ^ 2)) ≤ gaussianEvenMoment (c * μ) 2 := by
      simpa only [gaussianEvenMoment, show (2 * 2 : ℕ) = 4 by decide] using
        setIntegral_le_integral (s := Set.Icc (-Real.pi) Real.pi) hgi
          (Filter.Eventually.of_forall (fun x => mul_nonneg (by positivity) (Real.exp_pos _).le))
    have hbound := hpoint.trans (mul_le_mul_of_nonneg_left hwhole (by positivity))
    rw [← heq, gaussianEvenMomentScaling c hμ 2] at hbound
    convert hbound using 1
    dsimp [c]
    field_simp

/-- Paper: app:proof-single-gap (Appendix C.2), the omitted Gaussian
tail is O(μ⁻³ᐟ²), bounded by the fixed second moment. -/
theorem gaussianTailOutsidePi {μ : ℝ} (hμ : 0 < μ) :
    0 ≤ Real.sqrt (Real.pi / μ) - truncatedGaussianIntegral μ ∧
      Real.sqrt (Real.pi / μ) - truncatedGaussianIntegral μ ≤
        gaussianEvenMoment 1 1 / (Real.pi ^ 2 * μ * Real.sqrt μ) := by
  have hg := integrable_exp_neg_mul_sq hμ
  have hm : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-μ * x ^ 2)) := by
    simpa only [mul_one] using gaussianEvenMomentIntegrable hμ 1
  have heq : Real.sqrt (Real.pi / μ) - truncatedGaussianIntegral μ =
      ∫ x in (Set.Icc (-Real.pi) Real.pi)ᶜ, Real.exp (-μ * x ^ 2) := by
    rw [← integral_gaussian μ]
    exact (setIntegral_compl measurableSet_Icc hg).symm
  constructor
  · rw [heq]
    exact integral_nonneg (fun _ => (Real.exp_pos _).le)
  · have hpoint : (∫ x in (Set.Icc (-Real.pi) Real.pi)ᶜ,
        Real.exp (-μ * x ^ 2)) ≤
        (1 / Real.pi ^ 2) * ∫ x in (Set.Icc (-Real.pi) Real.pi)ᶜ,
          x ^ 2 * Real.exp (-μ * x ^ 2) := by
      rw [← integral_const_mul]
      apply setIntegral_mono_on hg.integrableOn
        (hm.const_mul (1 / Real.pi ^ 2)).integrableOn measurableSet_Icc.compl
      intro x hx
      have hxabs : Real.pi < |x| := lt_of_not_ge (fun h => hx (abs_le.mp h))
      have hsq : Real.pi ^ 2 ≤ x ^ 2 := by
        have h := mul_self_le_mul_self Real.pi_pos.le hxabs.le
        nlinarith [sq_abs x]
      have hr : 1 ≤ (1 / Real.pi ^ 2) * x ^ 2 := by
        rw [one_div, ← div_eq_inv_mul]
        exact (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr (by simpa using hsq)
      simpa only [one_mul, mul_assoc] using
        mul_le_mul_of_nonneg_right hr (Real.exp_pos (-μ * x ^ 2)).le
    have hwhole : (∫ x in (Set.Icc (-Real.pi) Real.pi)ᶜ,
        x ^ 2 * Real.exp (-μ * x ^ 2)) ≤ gaussianEvenMoment μ 1 := by
      simpa only [gaussianEvenMoment, mul_one] using
        setIntegral_le_integral (s := (Set.Icc (-Real.pi) Real.pi)ᶜ) hm
          (Filter.Eventually.of_forall (fun x => mul_nonneg (sq_nonneg x) (Real.exp_pos _).le))
    have hbound := hpoint.trans (mul_le_mul_of_nonneg_left hwhole (by positivity))
    rw [← heq] at hbound
    have hscale : gaussianEvenMoment μ 1 = gaussianEvenMoment 1 1 / (μ * Real.sqrt μ) := by
      simpa only [one_mul, pow_one] using gaussianEvenMomentScaling 1 hμ 1
    rw [hscale] at hbound
    convert hbound using 1 <;> ring

/-- Paper: app:proof-single-gap (Appendix C.2), the fixed absolute
constant in the unnormalized central integral estimate. -/
def skellamIntegralErrorConstant : ℝ :=
  gaussianEvenMoment (4 / Real.pi ^ 2) 2 / 12 +
    gaussianEvenMoment 1 1 / Real.pi ^ 2

/-- Paper: app:proof-single-gap (Appendix C.2), the chosen integral
error constant is nonnegative. -/
theorem skellamIntegralErrorConstantNonnegative :
    0 ≤ skellamIntegralErrorConstant := by
  exact add_nonneg
    (div_nonneg (gaussianEvenMomentNonnegative _ _) (by norm_num))
    (div_nonneg (gaussianEvenMomentNonnegative _ _) (sq_nonneg _))

/-- Paper: app:proof-single-gap (Appendix C.2), the central Fourier
integral differs from the full Gaussian integral by O(μ⁻³ᐟ²). -/
theorem skellamCentralIntegralError {μ : ℝ} (hμ : 0 < μ) :
    |skellamCentralIntegral μ - Real.sqrt (Real.pi / μ)| ≤
      skellamIntegralErrorConstant / (μ * Real.sqrt μ) := by
  obtain ⟨hl, hu⟩ := skellamCentralIntegralComparison hμ
  obtain ⟨tl, tu⟩ := gaussianTailOutsidePi hμ
  have h4 : 0 ≤ gaussianEvenMoment (4 / Real.pi ^ 2) 2 /
      (12 * μ * Real.sqrt μ) := div_nonneg (gaussianEvenMomentNonnegative _ _) (by positivity)
  have h2 : 0 ≤ gaussianEvenMoment 1 1 / (Real.pi ^ 2 * μ * Real.sqrt μ) :=
    div_nonneg (gaussianEvenMomentNonnegative _ _) (by positivity)
  have he : skellamIntegralErrorConstant / (μ * Real.sqrt μ) =
      gaussianEvenMoment (4 / Real.pi ^ 2) 2 / (12 * μ * Real.sqrt μ) +
        gaussianEvenMoment 1 1 / (Real.pi ^ 2 * μ * Real.sqrt μ) := by
    unfold skellamIntegralErrorConstant
    ring
  rw [he]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Paper: app:proof-single-gap (Appendix C.2), the zero Fourier
coefficient has precisely the normalization 1/(2π). -/
theorem skellamFourierMassZero (μ : ℝ) :
    skellamFourierMass μ 0 = skellamCentralIntegral μ / (2 * Real.pi) := by
  simp only [skellamFourierMass, skellamCentralIntegral,
    Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
  ring

/-- Paper: app:proof-single-gap (Appendix C.2), the exact leading
constant with an explicit relative O(μ⁻¹) error, proved from the Fourier integral. -/
theorem skellamCentralRelativeError {μ : ℝ} (hμ : 0 < μ) :
    |2 * Real.sqrt (Real.pi * μ) * skellamFourierMass μ 0 - 1| ≤
      skellamIntegralErrorConstant / (Real.sqrt Real.pi * μ) := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hfac : Real.sqrt (Real.pi * μ) / Real.pi = Real.sqrt μ / Real.sqrt Real.pi := by
    apply (div_eq_div_iff Real.pi_ne_zero hp.ne').mpr
    rw [Real.sqrt_mul Real.pi_pos.le]
    calc
      Real.sqrt Real.pi * Real.sqrt μ * Real.sqrt Real.pi =
          Real.sqrt μ * (Real.sqrt Real.pi) ^ 2 := by ring
      _ = Real.sqrt μ * Real.pi := by rw [Real.sq_sqrt Real.pi_pos.le]
  have hmain : (Real.sqrt μ / Real.sqrt Real.pi) * Real.sqrt (Real.pi / μ) = 1 := by
    rw [Real.sqrt_div Real.pi_pos.le]
    field_simp
  have hid : 2 * Real.sqrt (Real.pi * μ) * skellamFourierMass μ 0 - 1 =
      (Real.sqrt μ / Real.sqrt Real.pi) *
        (skellamCentralIntegral μ - Real.sqrt (Real.pi / μ)) := by
    calc
      2 * Real.sqrt (Real.pi * μ) * skellamFourierMass μ 0 - 1 =
          (Real.sqrt (Real.pi * μ) / Real.pi) * skellamCentralIntegral μ - 1 := by
        rw [skellamFourierMassZero]
        ring
      _ = _ := by rw [hfac, mul_sub, hmain]
  rw [hid, abs_mul, abs_of_nonneg (div_nonneg hs.le hp.le)]
  calc
    (Real.sqrt μ / Real.sqrt Real.pi) *
        |skellamCentralIntegral μ - Real.sqrt (Real.pi / μ)| ≤
      (Real.sqrt μ / Real.sqrt Real.pi) *
        (skellamIntegralErrorConstant / (μ * Real.sqrt μ)) :=
      mul_le_mul_of_nonneg_left (skellamCentralIntegralError hμ) (div_nonneg hs.le hp.le)
    _ = _ := by field_simp

end LambertDigits.Pairs.FixedGap
