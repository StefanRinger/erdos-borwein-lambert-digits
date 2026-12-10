import LambertDigits.Foundations.Analytic.ArithmeticAntipinningBounds
import LambertDigits.Foundations.Analytic.ArithmeticFieldAtoms

/-! # Equation for the unchanged arithmetic fields
-/

noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model
open scoped Topology BigOperators Classical
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.NumberFields.Galois
open LambertDigits.Additive.Model.TameModel
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- The literal middle expression in Paper Equation.
-/
def arithmeticMaximumMajorant {S : Type} [Fintype S] {J k : ℕ}
    (P₀ : Set ℕ) (C : ℕ) (Y η : ℝ) (F : ReadField S J k) : ℝ :=
  Real.sqrt (poissonMaximumAtom (ActiveSourceModel.mean P₀ Y)) +
    3 * m1 Y * F.Kbar / ((LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) *
      Real.log (1 / poissonMaximumAtom (ActiveSourceModel.mean P₀ Y)))

/-- Paper: eq:arith-antipin (Equation B.40), both printed inequalities
for the actual active field, with the attained maximum Poisson atom
and the unchanged real source. -/
theorem activeFieldAntipinningBounds (r C : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ good : Fin (Q Y) → Prop,
      ∀ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
        (LambertDigits.Probability.Coupling.toCore (PartiallyActiveField.field d r C Y η good K)).S2 /
          (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) ≤
            arithmeticMaximumMajorant d.factors.P₀ C Y η (PartiallyActiveField.field d r C Y η good K) ∧
        arithmeticMaximumMajorant d.factors.P₀ C Y η (PartiallyActiveField.field d r C Y η good K) ≤
          B * arithmeticAntipinningRate Y := by
  obtain ⟨B, hB, hbounds⟩ := activeArithmeticAntipinningBounds d C hη hηhalf
  refine ⟨B, hB, ?_⟩
  have hS : ∀ᶠ Y : ℝ in atTop, ∀ p ∈ d.factors.S₀, p ≤ D Y :=
    (Finset.eventually_all _).mpr (fun p _ => D_tendsto.eventually_ge_atTop p)
  filter_upwards [hbounds, hS, lambda_tendsto.eventually_ge_atTop 1,
    nu_tendsto.eventually_ge_atTop 1,
    (ActiveSourceModel.mean_tendsto d.factors.κ₀_pos
      d.factors.active_mertens).eventually_ge_atTop 0]
    with Y hb hSY hlam hnu hμ
  intro good K
  have hdQ : ∀ a : ℕ, 0 < a → a ≤ D Y → a ∣ Q Y := by
    intro a ha haD
    exact dvd_Q_of_le_D_sq hlam hnu ha (haD.trans (by nlinarith [D_pos Y]))
  exact hb (Fin (Q Y)) _ _ (PartiallyActiveField.field d r C Y η good K) _ _
    (PartiallyActiveField.field_geometry d r C hr hC Y η hηhalf hSY hdQ good K)
    (activeFieldReferenceMaximum d r C Y η good K hμ)
    (PartiallyActiveField.field_budget_density d r C Y η hηhalf hdQ good K)

/-- Paper: eq:arith-antipin (Equation B.40), both printed inequalities
for the actual class field, with the attained maximum Poisson atom
and the unchanged real source. -/
theorem classFieldAntipinningBounds (r C : ℕ) (R γ : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ good : Fin (Q Y) → Prop,
      ∀ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
        (LambertDigits.Probability.Coupling.toCore (PartiallyActiveClassField.field d r C R γ Y η good K)).S2 /
          (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) ≤
            arithmeticMaximumMajorant d.factors.P₀ C Y η (PartiallyActiveClassField.field d r C R γ Y η good K) ∧
        arithmeticMaximumMajorant d.factors.P₀ C Y η (PartiallyActiveClassField.field d r C R γ Y η good K) ≤
          B * arithmeticAntipinningRate Y := by
  obtain ⟨B, hB, hbounds⟩ := activeArithmeticAntipinningBounds d C hη hηhalf
  refine ⟨B, hB, ?_⟩
  have hS : ∀ᶠ Y : ℝ in atTop, ∀ p ∈ d.factors.S₀, p ≤ D Y :=
    (Finset.eventually_all _).mpr (fun p _ => D_tendsto.eventually_ge_atTop p)
  filter_upwards [hbounds, hS, lambda_tendsto.eventually_ge_atTop 1,
    nu_tendsto.eventually_ge_atTop 1,
    (ActiveSourceModel.mean_tendsto d.factors.κ₀_pos
      d.factors.active_mertens).eventually_ge_atTop 0]
    with Y hb hSY hlam hnu hμ
  intro good K
  have hdQ : ∀ a : ℕ, 0 < a → a ≤ D Y → a ∣ Q Y := by
    intro a ha haD
    exact dvd_Q_of_le_D_sq hlam hnu ha (haD.trans (by nlinarith [D_pos Y]))
  exact hb (Fin (Q Y)) _ _ (PartiallyActiveClassField.field d r C R γ Y η good K) _ _
    (PartiallyActiveClassField.field_geometry d r C R γ hr hC Y η hηhalf hSY hdQ good K)
    (classFieldReferenceMaximum d r C R γ Y η good K hμ)
    (PartiallyActiveClassField.field_budget_density d r C R γ Y η hηhalf hdQ good K)

/-- Paper: eq:arith-antipin (Equation B.40), both printed inequalities
for the actual marked field, with the attained maximum Poisson atom
and the unchanged real source. -/
theorem markedFieldAntipinningBounds (r C : ℕ) (hr : 0 < r) (hC : d.C ≤ (C : ℝ))
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ good : Fin (Q Y) → Prop,
      ∀ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
      ∀ (G : ℕ) (label : Fin (Q Y) → Fin (k C Y) →
        Fin (PartiallyActiveField.cellCount r C Y η) → Fin G),
        (LambertDigits.Probability.Coupling.toCore (PartiallyActiveMarkField.field d r C Y η good K label)).S2 /
          (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ) ≤
            arithmeticMaximumMajorant d.factors.P₀ C Y η (PartiallyActiveMarkField.field d r C Y η good K label) ∧
        arithmeticMaximumMajorant d.factors.P₀ C Y η (PartiallyActiveMarkField.field d r C Y η good K label) ≤
          B * arithmeticAntipinningRate Y := by
  obtain ⟨B, hB, hbounds⟩ := activeArithmeticAntipinningBounds d C hη hηhalf
  refine ⟨B, hB, ?_⟩
  have hS : ∀ᶠ Y : ℝ in atTop, ∀ p ∈ d.factors.S₀, p ≤ D Y :=
    (Finset.eventually_all _).mpr (fun p _ => D_tendsto.eventually_ge_atTop p)
  filter_upwards [hbounds, hS, lambda_tendsto.eventually_ge_atTop 1,
    nu_tendsto.eventually_ge_atTop 1,
    (ActiveSourceModel.mean_tendsto d.factors.κ₀_pos
      d.factors.active_mertens).eventually_ge_atTop 0]
    with Y hb hSY hlam hnu hμ
  intro good K G label
  have hdQ : ∀ a : ℕ, 0 < a → a ≤ D Y → a ∣ Q Y := by
    intro a ha haD
    exact dvd_Q_of_le_D_sq hlam hnu ha (haD.trans (by nlinarith [D_pos Y]))
  exact hb (Fin (Q Y)) _ _ (PartiallyActiveMarkField.field d r C Y η good K label) _ _
    (PartiallyActiveMarkField.field_geometry d r C hr hC Y η hηhalf hSY hdQ good K label)
    (markedFieldReferenceMaximum d r C Y η good K label hμ)
    (PartiallyActiveMarkField.field_budget_density d r C Y η hηhalf hdQ good K label)

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.activeFieldAntipinningBounds
#print axioms LambertDigits.Foundations.Analytic.classFieldAntipinningBounds
#print axioms LambertDigits.Foundations.Analytic.markedFieldAntipinningBounds
