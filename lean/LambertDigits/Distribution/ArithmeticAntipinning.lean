import LambertDigits.Foundations.Analytic.ArithmeticAntipinningConvergence
import LambertDigits.Foundations.Analytic.ActivePoissonMaximumLogarithm

/-!
# The literal arithmetic antipinning rate on real sources
-/

noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Foundations.Analytic
open scoped Topology BigOperators Classical
namespace LambertDigits.Distribution
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.NumberFields.Galois
open LambertDigits.Additive.Model.TameModel
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: eq:arith-antipin (Equation B.40).
The full printed rate and original maximum-atom majorant are explicit.
-/
theorem arithmeticActiveAntipinningBounds (r C : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ Y : ℝ in atTop,
      (LambertDigits.Probability.Coupling.toCore (canonicalActiveField d r C Y η)).S2 /
        (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) ≤
          arithmeticMaximumMajorant d.factors.P₀ C Y η (canonicalActiveField d r C Y η) ∧
      arithmeticMaximumMajorant d.factors.P₀ C Y η (canonicalActiveField d r C Y η) ≤
        B * arithmeticAntipinningRate Y :=
  LambertDigits.Foundations.Analytic.canonicalActiveAntipinningBounds d r C hr hC hη hηhalf

/-- Paper: eq:arith-antipin (Equation B.40).
The full printed rate and original maximum-atom majorant are explicit.
-/
theorem arithmeticActiveAntipinningRate (r C : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    (fun Y : ℝ => (LambertDigits.Probability.Coupling.toCore (canonicalActiveField d r C Y η)).S2 /
      (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ)) =O[atTop] arithmeticAntipinningRate ∧
    Tendsto (fun Y : ℝ => (LambertDigits.Probability.Coupling.toCore (canonicalActiveField d r C Y η)).S2 /
      (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ)) atTop (𝓝 0) :=
  LambertDigits.Foundations.Analytic.canonicalActiveAntipinningRate d r C hr hC hη hηhalf

/-- Paper: eq:arith-antipin (Equation B.40).
The full printed rate and original maximum-atom majorant are explicit.
-/
theorem arithmeticActiveMaximumMajorantRate (r C : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    (fun Y : ℝ => arithmeticMaximumMajorant d.factors.P₀ C Y η (canonicalActiveField d r C Y η))
      =O[atTop] arithmeticAntipinningRate ∧
    Tendsto (fun Y : ℝ => arithmeticMaximumMajorant d.factors.P₀ C Y η (canonicalActiveField d r C Y η))
      atTop (𝓝 0) :=
  LambertDigits.Foundations.Analytic.canonicalActiveMaximumMajorantRate d r C hr hC hη hηhalf

/-- Paper: eq:arith-antipin (Equation B.40).
The full printed rate and original maximum-atom majorant are explicit.
-/
theorem arithmeticClassAntipinningBounds (r C : ℕ) (R γ : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ Y : ℝ in atTop,
      (LambertDigits.Probability.Coupling.toCore (canonicalClassField d r C R γ Y η)).S2 /
        (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) ≤
          arithmeticMaximumMajorant d.factors.P₀ C Y η (canonicalClassField d r C R γ Y η) ∧
      arithmeticMaximumMajorant d.factors.P₀ C Y η (canonicalClassField d r C R γ Y η) ≤
        B * arithmeticAntipinningRate Y :=
  LambertDigits.Foundations.Analytic.canonicalClassAntipinningBounds d r C R γ hr hC hη hηhalf

/-- Paper: eq:arith-antipin (Equation B.40).
The full printed rate and original maximum-atom majorant are explicit.
-/
theorem arithmeticClassAntipinningRate (r C : ℕ) (R γ : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    (fun Y : ℝ => (LambertDigits.Probability.Coupling.toCore (canonicalClassField d r C R γ Y η)).S2 /
      (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ)) =O[atTop] arithmeticAntipinningRate ∧
    Tendsto (fun Y : ℝ => (LambertDigits.Probability.Coupling.toCore (canonicalClassField d r C R γ Y η)).S2 /
      (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ)) atTop (𝓝 0) :=
  LambertDigits.Foundations.Analytic.canonicalClassAntipinningRate d r C R γ hr hC hη hηhalf

/-- Paper: eq:arith-antipin (Equation B.40).
The full printed rate and original maximum-atom majorant are explicit.
-/
theorem arithmeticClassMaximumMajorantRate (r C : ℕ) (R γ : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    (fun Y : ℝ => arithmeticMaximumMajorant d.factors.P₀ C Y η (canonicalClassField d r C R γ Y η))
      =O[atTop] arithmeticAntipinningRate ∧
    Tendsto (fun Y : ℝ => arithmeticMaximumMajorant d.factors.P₀ C Y η (canonicalClassField d r C R γ Y η))
      atTop (𝓝 0) :=
  LambertDigits.Foundations.Analytic.canonicalClassMaximumMajorantRate d r C R γ hr hC hη hηhalf

/-- Paper: eq:arith-antipin (Equation B.40).
The full printed rate and original maximum-atom majorant are explicit.
-/
theorem arithmeticMarkedAntipinningBounds (r C : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) {G : ℕ} (label : ∀ Y : ℝ, Fin (Q Y) → Fin (k C Y) →
      Fin (PartiallyActiveField.cellCount r C Y η) → Fin G) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ Y : ℝ in atTop,
      (LambertDigits.Probability.Coupling.toCore (canonicalMarkedField d r C Y η (label Y))).S2 /
        (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) ≤
          arithmeticMaximumMajorant d.factors.P₀ C Y η (canonicalMarkedField d r C Y η (label Y)) ∧
      arithmeticMaximumMajorant d.factors.P₀ C Y η (canonicalMarkedField d r C Y η (label Y)) ≤
        B * arithmeticAntipinningRate Y :=
  LambertDigits.Foundations.Analytic.canonicalMarkedAntipinningBounds d r C hr hC hη hηhalf label

/-- Paper: eq:arith-antipin (Equation B.40).
The full printed rate and original maximum-atom majorant are explicit.
-/
theorem arithmeticMarkedAntipinningRate (r C : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) {G : ℕ} (label : ∀ Y : ℝ, Fin (Q Y) → Fin (k C Y) →
      Fin (PartiallyActiveField.cellCount r C Y η) → Fin G) :
    (fun Y : ℝ => (LambertDigits.Probability.Coupling.toCore (canonicalMarkedField d r C Y η (label Y))).S2 /
      (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ)) =O[atTop] arithmeticAntipinningRate ∧
    Tendsto (fun Y : ℝ => (LambertDigits.Probability.Coupling.toCore (canonicalMarkedField d r C Y η (label Y))).S2 /
      (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ)) atTop (𝓝 0) :=
  LambertDigits.Foundations.Analytic.canonicalMarkedAntipinningRate d r C hr hC hη hηhalf label

/-- Paper: eq:arith-antipin (Equation B.40).
The full printed rate and original maximum-atom majorant are explicit.
-/
theorem arithmeticMarkedMaximumMajorantRate (r C : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) {G : ℕ} (label : ∀ Y : ℝ, Fin (Q Y) → Fin (k C Y) →
      Fin (PartiallyActiveField.cellCount r C Y η) → Fin G) :
    (fun Y : ℝ => arithmeticMaximumMajorant d.factors.P₀ C Y η (canonicalMarkedField d r C Y η (label Y)))
      =O[atTop] arithmeticAntipinningRate ∧
    Tendsto (fun Y : ℝ => arithmeticMaximumMajorant d.factors.P₀ C Y η (canonicalMarkedField d r C Y η (label Y)))
      atTop (𝓝 0) :=
  LambertDigits.Foundations.Analytic.canonicalMarkedMaximumMajorantRate d r C hr hC hη hηhalf label

/-- Paper: eq:arith-antipin (Equation B.40), the exact surrounding
logarithmic asymptotic for the actual maximum Poisson atom. -/
theorem arithmeticMaximumLogarithm :
    (fun Y : ℝ => Real.log (1 / poissonMaximumAtom
      (LambertDigits.NumberFields.Galois.ActiveSourceModel.mean d.factors.P₀ Y)) - nu Y / 2)
      =O[atTop] (fun _ : ℝ => (1 : ℝ)) :=
  LambertDigits.Foundations.Analytic.arithmeticPoissonMaximumLogarithmIsBigO
    d.factors.κ₀_pos d.factors.active_mertens

end LambertDigits.Distribution

#print axioms LambertDigits.Distribution.arithmeticActiveAntipinningBounds
#print axioms LambertDigits.Distribution.arithmeticActiveAntipinningRate
#print axioms LambertDigits.Distribution.arithmeticActiveMaximumMajorantRate
#print axioms LambertDigits.Distribution.arithmeticClassAntipinningBounds
#print axioms LambertDigits.Distribution.arithmeticClassAntipinningRate
#print axioms LambertDigits.Distribution.arithmeticClassMaximumMajorantRate
#print axioms LambertDigits.Distribution.arithmeticMarkedAntipinningBounds
#print axioms LambertDigits.Distribution.arithmeticMarkedAntipinningRate
#print axioms LambertDigits.Distribution.arithmeticMarkedMaximumMajorantRate

#print axioms LambertDigits.Distribution.arithmeticMaximumLogarithm
