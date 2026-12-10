import LambertDigits.Pairs.FixedGap.PoissonCharacteristic
import LambertDigits.Pairs.FixedGap.LatticeFourier
import LambertDigits.Pairs.FixedGap.SkellamCentral

/-!
# The quantitative local law of the actual Poisson difference

The mass is the genuine nontruncated sum over two independent Poisson
coordinates. Fourier inversion is proved before either analytic estimate
is transferred to that mass.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators Classical

namespace LambertDigits.Pairs.FixedGap

/-- Paper: app:proof-single-gap (Appendix C.2), the genuine Poisson
difference mass equals its exact Fourier integral. -/
theorem skellamFourierIdentity {μ : ℝ} (hμ : 0 ≤ μ) (j : ℤ) :
    skellamMass μ j = skellamFourierMass μ j := by
  have h := latticeCosineInversion (poissonPairMass μ)
    (poissonPairMassNonnegative hμ) (poissonPairMassHasSum hμ)
    (fun nm : ℕ × ℕ => (nm.2 : ℤ) - nm.1 - j)
    (fun x => skellamWeight μ x * Real.cos ((j : ℝ) * x))
    (fun x => poissonDifferenceCosineHasSum hμ x j)
  have he : (∑' nm : ℕ × ℕ,
      if (nm.2 : ℤ) - nm.1 - j = 0 then poissonPairMass μ nm else 0) =
      skellamMass μ j := by
    simp only [skellamMass, sub_eq_zero]
  rw [he] at h
  unfold skellamFourierMass
  rw [h]
  field_simp

/-- Paper: app:proof-single-gap (Appendix C.2), the genuine central
Skellam mass dominates every other integer mass. -/
theorem skellamDifferenceNonnegative {μ : ℝ} (hμ : 0 ≤ μ) (j : ℤ) :
    0 ≤ skellamMass μ 0 - skellamMass μ j := by
  rw [skellamFourierIdentity hμ 0, skellamFourierIdentity hμ j]
  exact skellamFourierDifferenceNonnegative μ j

/-- Paper: app:proof-single-gap (Appendix C.2), the actual local
quadratic mass error has the uniform μ⁻³ᐟ² rate. -/
theorem skellamDifferenceUpperBound {μ : ℝ} (hμ : 0 < μ) (j : ℤ) :
    skellamMass μ 0 - skellamMass μ j ≤
      ((j : ℝ) ^ 2 / (4 * Real.pi)) *
        (gaussianEvenMoment (4 / Real.pi ^ 2) 1 / (μ * Real.sqrt μ)) := by
  rw [skellamFourierIdentity hμ.le 0, skellamFourierIdentity hμ.le j]
  exact skellamFourierDifferenceUpperBound hμ j

/-- Paper: app:proof-single-gap (Appendix C.2), the actual central
Poisson difference mass has the exact leading constant and relative O(μ⁻¹) error. -/
theorem skellamRelativeError {μ : ℝ} (hμ : 0 < μ) :
    |2 * Real.sqrt (Real.pi * μ) * skellamMass μ 0 - 1| ≤
      skellamIntegralErrorConstant / (Real.sqrt Real.pi * μ) := by
  rw [skellamFourierIdentity hμ.le 0]
  exact skellamCentralRelativeError hμ

/-- Paper: app:proof-single-gap (Appendix C.2), an explicit common
absolute constant for both local estimates. -/
def skellamLocalConstant : ℝ :=
  1 + gaussianEvenMoment (4 / Real.pi ^ 2) 1 / (4 * Real.pi) +
    skellamIntegralErrorConstant / Real.sqrt Real.pi

/-- Paper: app:proof-single-gap (Appendix C.2), the chosen common
constant is strictly positive. -/
theorem skellamLocalConstantPositive : 0 < skellamLocalConstant := by
  have hD := div_nonneg (gaussianEvenMomentNonnegative (4 / Real.pi ^ 2) 1)
    (by positivity : 0 ≤ 4 * Real.pi)
  have hR := div_nonneg skellamIntegralErrorConstantNonnegative (Real.sqrt_nonneg Real.pi)
  unfold skellamLocalConstant
  linarith

/-- Paper: app:proof-single-gap (Appendix C.2), the complete
quantitative local Skellam law for the actual independent Poisson pair.
The positive constant is absolute and works for every μ > 0 and every integer j. -/
theorem skellamLocalLaw :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : ℝ, 0 < μ →
      |2 * Real.sqrt (Real.pi * μ) * skellamMass μ 0 - 1| ≤ C / μ ∧
      ∀ j : ℤ, 0 ≤ skellamMass μ 0 - skellamMass μ j ∧
        skellamMass μ 0 - skellamMass μ j ≤
          C * (j : ℝ) ^ 2 / (μ * Real.sqrt μ) := by
  have hD := div_nonneg (gaussianEvenMomentNonnegative (4 / Real.pi ^ 2) 1)
    (by positivity : 0 ≤ 4 * Real.pi)
  have hR := div_nonneg skellamIntegralErrorConstantNonnegative (Real.sqrt_nonneg Real.pi)
  have hDle : gaussianEvenMoment (4 / Real.pi ^ 2) 1 / (4 * Real.pi) ≤
      skellamLocalConstant := by unfold skellamLocalConstant; linarith
  have hRle : skellamIntegralErrorConstant / Real.sqrt Real.pi ≤
      skellamLocalConstant := by unfold skellamLocalConstant; linarith
  refine ⟨skellamLocalConstant, skellamLocalConstantPositive, ?_⟩
  intro μ hμ
  constructor
  · calc
      |2 * Real.sqrt (Real.pi * μ) * skellamMass μ 0 - 1| ≤
          skellamIntegralErrorConstant / (Real.sqrt Real.pi * μ) := skellamRelativeError hμ
      _ = (skellamIntegralErrorConstant / Real.sqrt Real.pi) / μ := by ring
      _ ≤ skellamLocalConstant / μ := div_le_div_of_nonneg_right hRle hμ.le
  · intro j
    refine ⟨skellamDifferenceNonnegative hμ.le j, ?_⟩
    calc
      skellamMass μ 0 - skellamMass μ j ≤
          ((j : ℝ) ^ 2 / (4 * Real.pi)) *
            (gaussianEvenMoment (4 / Real.pi ^ 2) 1 / (μ * Real.sqrt μ)) :=
        skellamDifferenceUpperBound hμ j
      _ = (gaussianEvenMoment (4 / Real.pi ^ 2) 1 / (4 * Real.pi)) *
          (j : ℝ) ^ 2 / (μ * Real.sqrt μ) := by ring
      _ ≤ skellamLocalConstant * (j : ℝ) ^ 2 / (μ * Real.sqrt μ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDle (sq_nonneg _))
          (by positivity)

end LambertDigits.Pairs.FixedGap

#print axioms LambertDigits.Pairs.FixedGap.skellamFourierIdentity
#print axioms LambertDigits.Pairs.FixedGap.skellamLocalLaw
