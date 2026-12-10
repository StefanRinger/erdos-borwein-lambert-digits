import LambertDigits.Pairs.FixedGap.PoissonSeries
import LambertDigits.Pairs.FixedGap.SkellamFourier

/-!
# Characteristic series of the actual Poisson difference

The identity is proved from the entire generating series of each actual
Poisson coordinate. The real cosine identity is the input for Fourier
inversion on the integer lattice.
-/

noncomputable section
open scoped BigOperators

namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter

set_option backward.isDefEq.respectTransparency false

/-- Paper: app:proof-single-gap (Appendix C.2), absolute convergence
of every unit-circle Poisson generating series. -/
theorem poissonPhaseNormSummable {μ : ℝ} (hμ : 0 ≤ μ) (x : ℝ) :
    Summable (fun n : ℕ =>
      ‖(poissonMass μ n : ℂ) * Complex.exp ((x : ℂ) * Complex.I) ^ n‖) := by
  convert! (poisson_mass_has_sum μ).summable using 1
  funext n
  rw [norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I,
    one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (poisson_mass_nonneg hμ n)]

/-- Paper: app:proof-single-gap (Appendix C.2), the exact value of
the product of the two one-coordinate characteristic functions. -/
theorem poissonProductCharacteristicValue (μ x : ℝ) :
    Complex.exp ((μ : ℂ) * (Complex.exp ((-x : ℝ) * Complex.I) - 1)) *
      Complex.exp ((μ : ℂ) * (Complex.exp ((x : ℂ) * Complex.I) - 1)) =
      (skellamWeight μ x : ℂ) := by
  rw [← Complex.exp_add]
  unfold skellamWeight
  rw [Complex.ofReal_exp]
  congr 1
  rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
  simp only [Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- Paper: app:proof-single-gap (Appendix C.2), each pair term has
the integer phase of the right coordinate minus the left coordinate. -/
theorem poissonProductPhaseIdentity (μ x : ℝ) (nm : ℕ × ℕ) :
    (poissonPairMass μ nm : ℂ) *
        Complex.exp (((((nm.2 : ℤ) - nm.1 : ℤ) : ℝ) * x : ℝ) * Complex.I) =
      ((poissonMass μ nm.1 : ℂ) * Complex.exp ((-x : ℝ) * Complex.I) ^ nm.1) *
        ((poissonMass μ nm.2 : ℂ) * Complex.exp ((x : ℂ) * Complex.I) ^ nm.2) := by
  simp only [poissonPairMass, Complex.ofReal_mul]
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have he :
      Complex.exp (((((nm.2 : ℤ) - nm.1 : ℤ) : ℝ) * x : ℝ) * Complex.I) =
      Complex.exp ((nm.1 : ℂ) * ((-x : ℝ) * Complex.I)) *
        Complex.exp ((nm.2 : ℂ) * ((x : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  push_cast at he ⊢
  rw [he]
  ring

private theorem complexHasSumProduct {f g : ℕ → ℂ} {a b : ℂ}
    (hf : HasSum f a) (hg : HasSum g b)
    (hnf : Summable (fun n => ‖f n‖)) (hng : Summable (fun n => ‖g n‖)) :
    HasSum (fun nm : ℕ × ℕ => f nm.1 * g nm.2) (a * b) := by
  convert! hf.mul hg (summable_mul_of_summable_norm hnf hng) using 1

/-- Paper: app:proof-single-gap (Appendix C.2), the actual product
Poisson distribution has precisely the asserted characteristic function. -/
theorem poissonDifferenceCharacteristicHasSum {μ : ℝ} (hμ : 0 ≤ μ) (x : ℝ) :
    HasSum (fun nm : ℕ × ℕ => (poissonPairMass μ nm : ℂ) *
      Complex.exp (((((nm.2 : ℤ) - nm.1 : ℤ) : ℝ) * x : ℝ) * Complex.I))
      (skellamWeight μ x : ℂ) := by
  have hm := poissonGeneratingSeries μ (Complex.exp ((-x : ℝ) * Complex.I))
  have hp := poissonGeneratingSeries μ (Complex.exp ((x : ℂ) * Complex.I))
  have hprod := complexHasSumProduct hm hp
    (poissonPhaseNormSummable hμ (-x)) (poissonPhaseNormSummable hμ x)
  have ht := hprod.congr_fun (poissonProductPhaseIdentity μ x)
  simpa only [poissonProductCharacteristicValue μ x] using ht

/-- Paper: app:proof-single-gap (Appendix C.2), the shifted cosine
series is a sum over the actual, nontruncated Poisson pair distribution. -/
theorem poissonDifferenceCosineHasSum {μ : ℝ} (hμ : 0 ≤ μ) (x : ℝ) (j : ℤ) :
    HasSum (fun nm : ℕ × ℕ => poissonPairMass μ nm *
      Real.cos (((((nm.2 : ℤ) - nm.1 - j : ℤ) : ℝ) * x)))
      (skellamWeight μ x * Real.cos ((j : ℝ) * x)) := by
  have hh := (poissonDifferenceCharacteristicHasSum hμ x).mul_right
    (Complex.exp ((-(j : ℝ) * x : ℝ) * Complex.I))
  have ht : HasSum (fun nm : ℕ × ℕ => (poissonPairMass μ nm : ℂ) *
      Complex.exp (((((nm.2 : ℤ) - nm.1 - j : ℤ) : ℝ) * x : ℝ) * Complex.I))
      ((skellamWeight μ x : ℂ) * Complex.exp ((-(j : ℝ) * x : ℝ) * Complex.I)) := by
    convert! hh using 1
    funext nm
    rw [mul_assoc, ← Complex.exp_add]
    congr 1
    congr 1
    push_cast
    ring
  have hr := Complex.hasSum_re ht
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, neg_mul, Real.cos_neg] using hr

end LambertDigits.Pairs.FixedGap
