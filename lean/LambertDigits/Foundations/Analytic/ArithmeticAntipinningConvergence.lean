import LambertDigits.Foundations.Analytic.ArithmeticCanonicalFields
import Mathlib.Analysis.Asymptotics.Defs

/-!
# Full displayed arithmetic bounds and limits on the canonical real source
-/

noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model
open scoped Topology BigOperators Classical
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.NumberFields.Galois
open LambertDigits.Additive.Model.TameModel
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- Paper: eq:arith-antipin (Equation B.40), converting the displayed
nonnegative real-scale estimate into its Big-O and o(1) consequences. -/
theorem arithmeticRateConsequences {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ᶠ Y : ℝ in atTop, 0 ≤ f Y ∧ f Y ≤ B * arithmeticAntipinningRate Y) :
    f =O[atTop] arithmeticAntipinningRate ∧ Tendsto f atTop (𝓝 0) := by
  constructor
  · apply Asymptotics.IsBigO.of_bound B
    filter_upwards [hf] with Y hY
    rw [Real.norm_eq_abs, abs_of_nonneg hY.1, Real.norm_eq_abs]
    exact hY.2.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hB)
  · apply squeeze_zero' (hf.mono (fun _ h => h.1)) (hf.mono (fun _ h => h.2))
    simpa only [mul_zero] using arithmeticAntipinningRateTendsto.const_mul B

/-- Paper: eq:arith-antipin (Equation B.40), both displayed inequalities
for the actual canonical active field on the unchanged real source. -/
theorem canonicalActiveAntipinningBounds (r C : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ Y : ℝ in atTop,
      (LambertDigits.Probability.Coupling.toCore (canonicalActiveField d r C Y η)).S2 /
        (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) ≤
          arithmeticMaximumMajorant d.factors.P₀ C Y η (canonicalActiveField d r C Y η) ∧
      arithmeticMaximumMajorant d.factors.P₀ C Y η (canonicalActiveField d r C Y η) ≤
        B * arithmeticAntipinningRate Y := by
  obtain ⟨B, hB, hbound⟩ := activeFieldAntipinningBounds d r C hr hC hη hηhalf
  refine ⟨B, hB, ?_⟩
  filter_upwards [hbound, canonicalActiveFieldEventuallyActual d r C η]
    with Y hb hactual
  obtain ⟨K, hK⟩ := hactual
  rw [hK]
  exact hb (goodClass C Y) K

/-- Paper: eq:arith-antipin (Equation B.40), the actual finite conditional
square sum of the canonical active field has the printed joint Big-O
rate and tends to zero, with the original incidence denominator I. -/
theorem canonicalActiveAntipinningRate (r C : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    (fun Y : ℝ => (LambertDigits.Probability.Coupling.toCore (canonicalActiveField d r C Y η)).S2 /
      (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ)) =O[atTop] arithmeticAntipinningRate ∧
    Tendsto (fun Y : ℝ => (LambertDigits.Probability.Coupling.toCore (canonicalActiveField d r C Y η)).S2 /
      (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ)) atTop (𝓝 0) := by
  obtain ⟨B, hB, hbound⟩ := canonicalActiveAntipinningBounds d r C hr hC hη hηhalf
  apply arithmeticRateConsequences hB.le
  filter_upwards [hbound] with Y hb
  exact ⟨div_nonneg (LambertDigits.Probability.Coupling.toCore (canonicalActiveField d r C Y η)).S2_nonneg
    (Nat.cast_nonneg _), hb.1.trans hb.2⟩

/-- Paper: eq:arith-antipin (Equation B.40), the literal maximum-atom
middle expression, not just S_2/I, has the full printed rate and is o(1). -/
theorem canonicalActiveMaximumMajorantRate (r C : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    (fun Y : ℝ => arithmeticMaximumMajorant d.factors.P₀ C Y η (canonicalActiveField d r C Y η))
      =O[atTop] arithmeticAntipinningRate ∧
    Tendsto (fun Y : ℝ => arithmeticMaximumMajorant d.factors.P₀ C Y η (canonicalActiveField d r C Y η))
      atTop (𝓝 0) := by
  obtain ⟨B, hB, hbound⟩ := canonicalActiveAntipinningBounds d r C hr hC hη hηhalf
  apply arithmeticRateConsequences hB.le
  filter_upwards [hbound] with Y hb
  exact ⟨(div_nonneg (LambertDigits.Probability.Coupling.toCore (canonicalActiveField d r C Y η)).S2_nonneg
    (Nat.cast_nonneg _)).trans hb.1, hb.2⟩

/-- Paper: eq:arith-antipin (Equation B.40), both displayed inequalities
for the actual canonical class field on the unchanged real source. -/
theorem canonicalClassAntipinningBounds (r C : ℕ) (R γ : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ Y : ℝ in atTop,
      (LambertDigits.Probability.Coupling.toCore (canonicalClassField d r C R γ Y η)).S2 /
        (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) ≤
          arithmeticMaximumMajorant d.factors.P₀ C Y η (canonicalClassField d r C R γ Y η) ∧
      arithmeticMaximumMajorant d.factors.P₀ C Y η (canonicalClassField d r C R γ Y η) ≤
        B * arithmeticAntipinningRate Y := by
  obtain ⟨B, hB, hbound⟩ := classFieldAntipinningBounds d r C R γ hr hC hη hηhalf
  refine ⟨B, hB, ?_⟩
  filter_upwards [hbound, canonicalClassFieldEventuallyActual d r C R γ η]
    with Y hb hactual
  obtain ⟨K, hK⟩ := hactual
  rw [hK]
  exact hb (goodClass C Y) K

/-- Paper: eq:arith-antipin (Equation B.40), the actual finite conditional
square sum of the canonical class field has the printed joint Big-O
rate and tends to zero, with the original incidence denominator I. -/
theorem canonicalClassAntipinningRate (r C : ℕ) (R γ : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    (fun Y : ℝ => (LambertDigits.Probability.Coupling.toCore (canonicalClassField d r C R γ Y η)).S2 /
      (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ)) =O[atTop] arithmeticAntipinningRate ∧
    Tendsto (fun Y : ℝ => (LambertDigits.Probability.Coupling.toCore (canonicalClassField d r C R γ Y η)).S2 /
      (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ)) atTop (𝓝 0) := by
  obtain ⟨B, hB, hbound⟩ := canonicalClassAntipinningBounds d r C R γ hr hC hη hηhalf
  apply arithmeticRateConsequences hB.le
  filter_upwards [hbound] with Y hb
  exact ⟨div_nonneg (LambertDigits.Probability.Coupling.toCore (canonicalClassField d r C R γ Y η)).S2_nonneg
    (Nat.cast_nonneg _), hb.1.trans hb.2⟩

/-- Paper: eq:arith-antipin (Equation B.40), the literal maximum-atom
middle expression, not just S_2/I, has the full printed rate and is o(1). -/
theorem canonicalClassMaximumMajorantRate (r C : ℕ) (R γ : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    (fun Y : ℝ => arithmeticMaximumMajorant d.factors.P₀ C Y η (canonicalClassField d r C R γ Y η))
      =O[atTop] arithmeticAntipinningRate ∧
    Tendsto (fun Y : ℝ => arithmeticMaximumMajorant d.factors.P₀ C Y η (canonicalClassField d r C R γ Y η))
      atTop (𝓝 0) := by
  obtain ⟨B, hB, hbound⟩ := canonicalClassAntipinningBounds d r C R γ hr hC hη hηhalf
  apply arithmeticRateConsequences hB.le
  filter_upwards [hbound] with Y hb
  exact ⟨(div_nonneg (LambertDigits.Probability.Coupling.toCore (canonicalClassField d r C R γ Y η)).S2_nonneg
    (Nat.cast_nonneg _)).trans hb.1, hb.2⟩

/-- Paper: eq:arith-antipin (Equation B.40), both displayed inequalities
for the actual canonical marked field on the unchanged real source. -/
theorem canonicalMarkedAntipinningBounds (r C : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) {G : ℕ} (label : ∀ Y : ℝ, Fin (Q Y) → Fin (k C Y) →
      Fin (PartiallyActiveField.cellCount r C Y η) → Fin G) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ Y : ℝ in atTop,
      (LambertDigits.Probability.Coupling.toCore (canonicalMarkedField d r C Y η (label Y))).S2 /
        (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) ≤
          arithmeticMaximumMajorant d.factors.P₀ C Y η (canonicalMarkedField d r C Y η (label Y)) ∧
      arithmeticMaximumMajorant d.factors.P₀ C Y η (canonicalMarkedField d r C Y η (label Y)) ≤
        B * arithmeticAntipinningRate Y := by
  obtain ⟨B, hB, hbound⟩ := markedFieldAntipinningBounds d r C hr hC hη hηhalf
  refine ⟨B, hB, ?_⟩
  filter_upwards [hbound, canonicalMarkedFieldEventuallyActual d r C η]
    with Y hb hactual
  obtain ⟨K, hK⟩ := hactual G (label Y)
  rw [hK]
  exact hb (goodClass C Y) K G (label Y)

/-- Paper: eq:arith-antipin (Equation B.40), the actual finite conditional
square sum of the canonical marked field has the printed joint Big-O
rate and tends to zero, with the original incidence denominator I. -/
theorem canonicalMarkedAntipinningRate (r C : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) {G : ℕ} (label : ∀ Y : ℝ, Fin (Q Y) → Fin (k C Y) →
      Fin (PartiallyActiveField.cellCount r C Y η) → Fin G) :
    (fun Y : ℝ => (LambertDigits.Probability.Coupling.toCore (canonicalMarkedField d r C Y η (label Y))).S2 /
      (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ)) =O[atTop] arithmeticAntipinningRate ∧
    Tendsto (fun Y : ℝ => (LambertDigits.Probability.Coupling.toCore (canonicalMarkedField d r C Y η (label Y))).S2 /
      (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ)) atTop (𝓝 0) := by
  obtain ⟨B, hB, hbound⟩ := canonicalMarkedAntipinningBounds d r C hr hC hη hηhalf label
  apply arithmeticRateConsequences hB.le
  filter_upwards [hbound] with Y hb
  exact ⟨div_nonneg (LambertDigits.Probability.Coupling.toCore (canonicalMarkedField d r C Y η (label Y))).S2_nonneg
    (Nat.cast_nonneg _), hb.1.trans hb.2⟩

/-- Paper: eq:arith-antipin (Equation B.40), the literal maximum-atom
middle expression, not just S_2/I, has the full printed rate and is o(1). -/
theorem canonicalMarkedMaximumMajorantRate (r C : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) {G : ℕ} (label : ∀ Y : ℝ, Fin (Q Y) → Fin (k C Y) →
      Fin (PartiallyActiveField.cellCount r C Y η) → Fin G) :
    (fun Y : ℝ => arithmeticMaximumMajorant d.factors.P₀ C Y η (canonicalMarkedField d r C Y η (label Y)))
      =O[atTop] arithmeticAntipinningRate ∧
    Tendsto (fun Y : ℝ => arithmeticMaximumMajorant d.factors.P₀ C Y η (canonicalMarkedField d r C Y η (label Y)))
      atTop (𝓝 0) := by
  obtain ⟨B, hB, hbound⟩ := canonicalMarkedAntipinningBounds d r C hr hC hη hηhalf label
  apply arithmeticRateConsequences hB.le
  filter_upwards [hbound] with Y hb
  exact ⟨(div_nonneg (LambertDigits.Probability.Coupling.toCore (canonicalMarkedField d r C Y η (label Y))).S2_nonneg
    (Nat.cast_nonneg _)).trans hb.1, hb.2⟩

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.arithmeticRateConsequences
#print axioms LambertDigits.Foundations.Analytic.canonicalActiveAntipinningBounds
#print axioms LambertDigits.Foundations.Analytic.canonicalActiveAntipinningRate
#print axioms LambertDigits.Foundations.Analytic.canonicalActiveMaximumMajorantRate
#print axioms LambertDigits.Foundations.Analytic.canonicalClassAntipinningBounds
#print axioms LambertDigits.Foundations.Analytic.canonicalClassAntipinningRate
#print axioms LambertDigits.Foundations.Analytic.canonicalClassMaximumMajorantRate
#print axioms LambertDigits.Foundations.Analytic.canonicalMarkedAntipinningBounds
#print axioms LambertDigits.Foundations.Analytic.canonicalMarkedAntipinningRate
#print axioms LambertDigits.Foundations.Analytic.canonicalMarkedMaximumMajorantRate
