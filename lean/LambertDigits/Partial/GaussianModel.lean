import LambertDigits.Partial.QuadraticIdealData
import LambertDigits.Partial.GaussianCharacterMismatch
import LambertDigits.Partial.GaloisModel

/-! # The original ternary Gaussian model

The data, Lambert value and unit marks are literal. The degree-two phase
period is one in every base 3^r, and word positivity is inherited from the
general full-support result, as required by the revised proof route.
-/

noncomputable section
open Filter Finset MeasureTheory LambertDigits.Applications.Classical
open scoped Classical NumberField BigOperators Topology NNReal ENNReal
namespace LambertDigits.Partial

/-- Paper: cor:galois-ternary (Corollary G.6), the original ternary
partially active data of the Gaussian ideal Lambert series.
-/
def gaussianData : LambertDigits.NumberFields.Galois.PartiallyActiveData 3 1 :=
  quadraticIdealData GaussianNumberField gaussianNumberField_finrank

/-- Paper: cor:galois-ternary (Corollary G.6), the original
Gaussian active density is exactly one half.
-/
theorem gaussianDataDensity : gaussianData.factors.κ₀ = 1 / 2 :=
  quadraticIdealDataDensity GaussianNumberField gaussianNumberField_finrank

/-- Paper: cor:galois-ternary (Corollary G.6), the Gaussian
active set remains the actual completely split prime set.
-/
theorem gaussianDataActiveSet : gaussianData.factors.P₀ =
    idealCompletelySplitPrimes GaussianNumberField := rfl

/-- Paper: cor:galois-ternary (Corollary G.6), the original
Gaussian data represent the actual ideal Lambert series.
-/
theorem gaussianDataSeries (B : ℕ) (hB : 2 ≤ B) :
    LambertDigits.Resonance.ZeroBlocks.seriesValue B gaussianData.factors.coeff =
      idealLambertValue GaussianNumberField (B : ℝ) :=
  quadraticIdealDataSeries GaussianNumberField gaussianNumberField_finrank B hB

/-- Paper: cor:galois-ternary (Corollary G.6), the original
Gaussian exponent is exactly v_3 of the actual ideal-divisor coefficient.
-/
theorem gaussianDataExponent {n : ℕ} (hn : 0 < n) :
    gaussianData.exponent n = (idealDivisorCount GaussianNumberField n).factorization 3 :=
  quadraticIdealDataExponent GaussianNumberField gaussianNumberField_finrank hn

/-- Paper: cor:galois-ternary (Corollary G.6), the original
Gaussian unit mark is the actual coefficient divided by its full power of three.
-/
theorem gaussianDataUnitMark {n : ℕ} (hn : 0 < n) :
    gaussianData.unitMark n = (ordCompl[3] (idealDivisorCount GaussianNumberField n) : ℤ) :=
  quadraticIdealDataUnitMark GaussianNumberField gaussianNumberField_finrank hn

/-- Paper: cor:galois-ternary (Corollary G.6), the ternary
Gaussian phase period is one for every base power.
-/
theorem gaussianPhasePeriod (r : ℕ) : LambertDigits.Binary.phasePeriod r 1 = 1 := by
  simp [LambertDigits.Binary.phasePeriod]

/-- Paper: cor:galois-ternary (Corollary G.6), the cylinder mass
of the literal original Gaussian model in base 3^r.
-/
def gaussianWordMass (r L v : ℕ) : ℝ :=
  ((gaussianData.circleLaw r 0
    (LambertDigits.Digits.Laws.circleCylinder ((v : ℝ) / ((3 ^ r : ℕ) : ℝ) ^ L)
      (((v : ℝ) + 1) / ((3 ^ r : ℕ) : ℝ) ^ L)) : ℝ≥0) : ℝ)

/-- Paper: cor:galois-ternary (Corollary G.6), nonnegativity of
the actual series identifies the natural word mass with its unreflected
original model cylinder.
-/
theorem gaussianNaturalWordMass (r : ℕ) (hr : 1 ≤ r) (L v : ℕ) :
    gaussianData.naturalWordMass r 0 L v = gaussianWordMass r L v := by
  have hB : 2 ≤ 3 ^ r := (by norm_num : 2 ≤ (3 : ℕ)).trans
    (by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hr)
  have hBR : (1 : ℝ) < (3 ^ r : ℕ) := by exact_mod_cast (by omega : 1 < 3 ^ r)
  have hnonnegative := galoisIdealLambertNonnegative GaussianNumberField hBR
  simp only [LambertDigits.NumberFields.Galois.PartiallyActiveData.naturalWordMass, gaussianDataSeries _ hB,
    LambertDigits.Digits.Laws.signedCircleLaw, if_pos hnonnegative, gaussianWordMass]

/-- Paper: cor:galois-ternary (Corollary G.6), every Gaussian
model word has positive mass by the existing general full-support theorem.
-/
theorem gaussianWordMassPositive (r : ℕ) (hr : 1 ≤ r) (L v : ℕ)
    (hv : v < (3 ^ r) ^ L) : 0 < gaussianWordMass r L v :=
  originalCircleWordMassPositive gaussianData hr 0 L v hv

/-- Paper: cor:galois-ternary (Corollary G.6), the finite phase
mean is the single original Gaussian model mass, with no phase rounding.
-/
theorem gaussianMeanWordMass (r : ℕ) (hr : 1 ≤ r) (L v : ℕ) :
    (∑ ψ : Fin (LambertDigits.Binary.phasePeriod r 1), gaussianData.naturalWordMass r ψ.val L v) /
      (LambertDigits.Binary.phasePeriod r 1 : ℝ) = gaussianWordMass r L v := by
  have hzero : ∀ ψ : Fin (LambertDigits.Binary.phasePeriod r 1), ψ.val = 0 := by
    intro ψ
    have hlt : ψ.val < 1 := ψ.isLt.trans_le (gaussianPhasePeriod r).le
    omega
  simp only [hzero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    gaussianPhasePeriod, Nat.cast_one, one_mul, div_one]
  exact gaussianNaturalWordMass r hr L v

/-- Paper: cor:galois-ternary (Corollary G.6), the actual
Gaussian model is an atomless probability with nonzero first Fourier coefficient.
-/
theorem gaussianModelProperties (r : ℕ) (hr : 1 ≤ r) :
    IsProbabilityMeasure (gaussianData.circleMeasure r 0) ∧
      NullSingletonClass (gaussianData.circleMeasure r 0) ∧
      LambertDigits.Digits.Laws.circleFourier (gaussianData.circleMeasure r 0) 1 ≠ 0 :=
  gaussianData.circleModelProperties hr 0 (by rw [gaussianPhasePeriod]; decide)

end LambertDigits.Partial
