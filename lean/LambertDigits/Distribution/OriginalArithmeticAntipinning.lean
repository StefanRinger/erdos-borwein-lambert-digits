import LambertDigits.Foundations.Analytic.OriginalArithmeticRates

/-!
# Closed assembly heads for the original arithmetic antipinning rate

Each theorem is an alias of the corresponding arithmetic-field theorem.
Original masks, actual couplings, real scales, maximum atoms and incidence
normalizations are retained.
-/

noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Foundations.Analytic
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
open scoped Classical Topology

namespace LambertDigits.Distribution

/-- Paper: eq:arith-antipin (Equation B.40), closed assembly alias
retaining the actual original field and real source; Framework predecessor:
`LambertDigits.Foundations.Analytic.plusOmegaAntipinningBounds`.
-/
theorem plusOmegaAntipinningBounds {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ good : Fin (Q Y) → Prop,
      ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
        (LambertDigits.Probability.Coupling.toCore (LambertDigits.Arithmetic.Model.PaperArray.kernelField Y η good K)).S2 /
          (I Y η : ℝ) ≤
            originalMaximumMajorant Y (I Y η) (LambertDigits.Arithmetic.Model.PaperArray.kernelField Y η good K) ∧
        originalMaximumMajorant Y (I Y η) (LambertDigits.Arithmetic.Model.PaperArray.kernelField Y η good K) ≤
          B * arithmeticAntipinningRate Y :=
  LambertDigits.Foundations.Analytic.plusOmegaAntipinningBounds hη hηhalf

/-- Paper: eq:arith-antipin (Equation B.40), closed assembly alias
retaining the actual original field and real source; Framework predecessor:
`LambertDigits.Foundations.Analytic.minusOmegaAntipinningBounds`.
-/
theorem minusOmegaAntipinningBounds {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ good : Fin (Q Y) → Prop,
      ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
        (LambertDigits.Probability.Coupling.toCore (LambertDigits.Arithmetic.Model.MinusArray.kernelField Y η good K)).S2 /
          (I Y η : ℝ) ≤
            originalMaximumMajorant Y (I Y η) (LambertDigits.Arithmetic.Model.MinusArray.kernelField Y η good K) ∧
        originalMaximumMajorant Y (I Y η) (LambertDigits.Arithmetic.Model.MinusArray.kernelField Y η good K) ≤
          B * arithmeticAntipinningRate Y :=
  LambertDigits.Foundations.Analytic.minusOmegaAntipinningBounds hη hηhalf

/-- Paper: eq:arith-antipin (Equation B.40), closed assembly alias
retaining the actual original field and real source; Framework predecessor:
`LambertDigits.Foundations.Analytic.tamePlusAntipinningBounds`.
-/
theorem tamePlusAntipinningBounds {f : ℕ → ℕ} (hf : LambertDigits.Additive.Model.additive f) (C : ℕ)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ good : Fin (Q Y) → Prop,
      ∀ K : ∀ s : Fin (Q Y), LambertDigits.Additive.Model.TameParameters.ModelCoupling C Y s,
        (LambertDigits.Probability.Coupling.toCore (LambertDigits.Additive.Model.TameModel.modelField f C Y η good K)).S2 /
          (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) ≤
            originalMaximumMajorant Y (LambertDigits.Additive.Model.TameParameters.I C Y η)
              (LambertDigits.Additive.Model.TameModel.modelField f C Y η good K) ∧
        originalMaximumMajorant Y (LambertDigits.Additive.Model.TameParameters.I C Y η)
          (LambertDigits.Additive.Model.TameModel.modelField f C Y η good K) ≤
            B * arithmeticAntipinningRate Y :=
  LambertDigits.Foundations.Analytic.tamePlusAntipinningBounds hf C hC hη hηhalf

/-- Paper: eq:arith-antipin (Equation B.40), closed assembly alias
retaining the actual original field and real source; Framework predecessor:
`LambertDigits.Foundations.Analytic.plusOmegaAntipinningUniformZero`.
-/
theorem plusOmegaAntipinningUniformZero {η : ℝ} (hη : 0 < η)
    (hηhalf : η ≤ 1 / 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ good : Fin (Q Y) → Prop,
      ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
        (LambertDigits.Probability.Coupling.toCore (LambertDigits.Arithmetic.Model.PaperArray.kernelField Y η good K)).S2 /
          (I Y η : ℝ) ≤
            originalMaximumMajorant Y (I Y η) (LambertDigits.Arithmetic.Model.PaperArray.kernelField Y η good K) ∧
        originalMaximumMajorant Y (I Y η) (LambertDigits.Arithmetic.Model.PaperArray.kernelField Y η good K) ≤ ε :=
  LambertDigits.Foundations.Analytic.plusOmegaAntipinningUniformZero hη hηhalf ε hε

/-- Paper: eq:arith-antipin (Equation B.40), closed assembly alias
retaining the actual original field and real source; Framework predecessor:
`LambertDigits.Foundations.Analytic.minusOmegaAntipinningUniformZero`.
-/
theorem minusOmegaAntipinningUniformZero {η : ℝ} (hη : 0 < η)
    (hηhalf : η ≤ 1 / 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ good : Fin (Q Y) → Prop,
      ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
        (LambertDigits.Probability.Coupling.toCore (LambertDigits.Arithmetic.Model.MinusArray.kernelField Y η good K)).S2 /
          (I Y η : ℝ) ≤
            originalMaximumMajorant Y (I Y η) (LambertDigits.Arithmetic.Model.MinusArray.kernelField Y η good K) ∧
        originalMaximumMajorant Y (I Y η) (LambertDigits.Arithmetic.Model.MinusArray.kernelField Y η good K) ≤ ε :=
  LambertDigits.Foundations.Analytic.minusOmegaAntipinningUniformZero hη hηhalf ε hε

/-- Paper: eq:arith-antipin (Equation B.40), closed assembly alias
retaining the actual original field and real source; Framework predecessor:
`LambertDigits.Foundations.Analytic.tamePlusAntipinningUniformZero`.
-/
theorem tamePlusAntipinningUniformZero {f : ℕ → ℕ} (hf : LambertDigits.Additive.Model.additive f) (C : ℕ)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ good : Fin (Q Y) → Prop,
      ∀ K : ∀ s : Fin (Q Y), LambertDigits.Additive.Model.TameParameters.ModelCoupling C Y s,
        (LambertDigits.Probability.Coupling.toCore (LambertDigits.Additive.Model.TameModel.modelField f C Y η good K)).S2 /
          (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) ≤
            originalMaximumMajorant Y (LambertDigits.Additive.Model.TameParameters.I C Y η)
              (LambertDigits.Additive.Model.TameModel.modelField f C Y η good K) ∧
        originalMaximumMajorant Y (LambertDigits.Additive.Model.TameParameters.I C Y η)
          (LambertDigits.Additive.Model.TameModel.modelField f C Y η good K) ≤ ε :=
  LambertDigits.Foundations.Analytic.tamePlusAntipinningUniformZero hf C hC hη hηhalf ε hε

/-- Paper: eq:arith-antipin (Equation B.40), closed assembly alias
retaining the actual original field and real source; Framework predecessor:
`LambertDigits.Foundations.Analytic.originalMaximumLogarithm`.
-/
theorem originalMaximumLogarithm :
    (fun Y : ℝ => Real.log (1 / poissonMaximumAtom (poissonMean Y)) - nu Y / 2)
      =O[atTop] (fun _ : ℝ => (1 : ℝ)) :=
  LambertDigits.Foundations.Analytic.originalMaximumLogarithm

end LambertDigits.Distribution

#print axioms LambertDigits.Distribution.plusOmegaAntipinningBounds
#print axioms LambertDigits.Distribution.minusOmegaAntipinningBounds
#print axioms LambertDigits.Distribution.tamePlusAntipinningBounds
#print axioms LambertDigits.Distribution.plusOmegaAntipinningUniformZero
#print axioms LambertDigits.Distribution.minusOmegaAntipinningUniformZero
#print axioms LambertDigits.Distribution.tamePlusAntipinningUniformZero
#print axioms LambertDigits.Distribution.originalMaximumLogarithm
