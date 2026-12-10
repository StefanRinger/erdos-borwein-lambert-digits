import LambertDigits.Foundations.Analytic.ParryMeasureProperties
import LambertDigits.Pisot.Geometry.GreedyMeasurability

/-! The image of the Parry measure on the closed space of greedy digit sequences. -/

noncomputable section
open MeasureTheory

namespace LambertDigits.Foundations.Analytic

/-- The left shift on digit sequences, whose first digit has index zero. -/
def greedyShift (ω : ℕ → ℕ) : ℕ → ℕ := fun n => ω (n + 1)

/-- The closure of the greedy digit sequences of points in the half-open unit interval. -/
def greedyShiftSpace (β : ℝ) : Set (ℕ → ℕ) :=
  closure (LambertDigits.Pisot.Geometry.greedyDigit β '' Set.Ico (0 : ℝ) 1)

/-- The image of the actual Parry measure under the actual greedy digit map. -/
def parryDigitMeasure (β : ℝ) : Measure (ℕ → ℕ) :=
  (LambertDigits.Pisot.Geometry.parryMeasure β).map (LambertDigits.Pisot.Geometry.greedyDigit β)

theorem continuousGreedyShift : Continuous greedyShift := by
  exact continuous_pi fun n => continuous_apply (n + 1)

theorem measurableGreedyShift : Measurable greedyShift :=
  continuousGreedyShift.measurable

theorem greedyDigitSemiconj (β : ℝ) :
    Function.Semiconj (LambertDigits.Pisot.Geometry.greedyDigit β) (LambertDigits.Pisot.Geometry.betaMap β) greedyShift := by
  intro x
  funext n
  exact LambertDigits.Pisot.Parry.greedyDigit_betaMap β x n

theorem isClosedGreedyShiftSpace (β : ℝ) : IsClosed (greedyShiftSpace β) :=
  isClosed_closure

theorem greedyShiftMapsTo (β : ℝ) :
    Set.MapsTo greedyShift (greedyShiftSpace β) (greedyShiftSpace β) := by
  have h : Set.MapsTo greedyShift
      (LambertDigits.Pisot.Geometry.greedyDigit β '' Set.Ico (0 : ℝ) 1)
      (LambertDigits.Pisot.Geometry.greedyDigit β '' Set.Ico (0 : ℝ) 1) := by
    rintro ω ⟨x, hx, rfl⟩
    exact ⟨LambertDigits.Pisot.Geometry.betaMap β x, LambertDigits.Pisot.Parry.betaMap_mem_Ico β x, greedyDigitSemiconj β x⟩
  exact h.closure continuousGreedyShift

theorem greedyShiftSpaceDigitBound {β : ℝ} (hβ : 0 ≤ β) :
    ∀ ω ∈ greedyShiftSpace β, ∀ n : ℕ, ω n ≤ ⌊β⌋₊ := by
  have hclosed : IsClosed {ω : ℕ → ℕ | ∀ n : ℕ, ω n ≤ ⌊β⌋₊} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun n => isClosed_le (continuous_apply n) continuous_const
  have himage : LambertDigits.Pisot.Geometry.greedyDigit β '' Set.Ico (0 : ℝ) 1 ⊆
      {ω : ℕ → ℕ | ∀ n : ℕ, ω n ≤ ⌊β⌋₊} := by
    rintro ω ⟨x, hx, rfl⟩ n
    exact LambertDigits.Pisot.Parry.greedyDigit_le_floor hβ ⟨hx.1, hx.2.le⟩ n
  exact closure_minimal himage hclosed

theorem parryDigitMeasureIsProbabilityMeasure {β : ℝ} (hβ : 1 < β) :
    IsProbabilityMeasure (parryDigitMeasure β) := by
  letI := LambertDigits.Pisot.Geometry.parryMeasure_isProbabilityMeasure hβ
  change IsProbabilityMeasure ((LambertDigits.Pisot.Geometry.parryMeasure β).map (LambertDigits.Pisot.Geometry.greedyDigit β))
  infer_instance

theorem parryDigitMeasureErgodic {β : ℝ} (hβ : 1 < β) :
    Ergodic greedyShift (parryDigitMeasure β) := by
  exact ((LambertDigits.Pisot.Geometry.measurable_greedyDigits β).measurePreserving
    (LambertDigits.Pisot.Geometry.parryMeasure β)).ergodic_of_ergodic_semiconj
      (LambertDigits.Pisot.Parry.parryMeasure_ergodic hβ) measurableGreedyShift (greedyDigitSemiconj β)

theorem aeMemGreedyShiftSpace (β : ℝ) :
    ∀ᵐ ω ∂parryDigitMeasure β, ω ∈ greedyShiftSpace β := by
  have h : ∀ᵐ x ∂LambertDigits.Pisot.Geometry.parryMeasure β,
      LambertDigits.Pisot.Geometry.greedyDigit β x ∈ greedyShiftSpace β := by
    filter_upwards [LambertDigits.Pisot.Parry.ae_mem_unitInterval_parryMeasure β] with x hx
    exact subset_closure ⟨x, hx, rfl⟩
  exact (ae_map_iff (LambertDigits.Pisot.Geometry.measurable_greedyDigits β).aemeasurable
    (isClosedGreedyShiftSpace β).measurableSet).2 h

theorem parryDigitMeasureShiftSpace {β : ℝ} (hβ : 1 < β) :
    parryDigitMeasure β (greedyShiftSpace β) = 1 := by
  letI := parryDigitMeasureIsProbabilityMeasure hβ
  rw [← Measure.restrict_apply_univ,
    Measure.restrict_eq_self_of_ae_mem (aeMemGreedyShiftSpace β), measure_univ]

/-- Paper  lem:parrymarkov (Lemma A.13), image clause.
-/
theorem parryDigitMeasureProperties {β : ℝ} (hβ : 1 < β) :
    IsProbabilityMeasure (parryDigitMeasure β) ∧
      MeasurePreserving greedyShift (parryDigitMeasure β) (parryDigitMeasure β) ∧
      Ergodic greedyShift (parryDigitMeasure β) ∧
      parryDigitMeasure β (greedyShiftSpace β) = 1 ∧
      IsClosed (greedyShiftSpace β) ∧
      Set.MapsTo greedyShift (greedyShiftSpace β) (greedyShiftSpace β) ∧
      ∀ ω ∈ greedyShiftSpace β, ∀ n : ℕ, ω n ≤ ⌊β⌋₊ := by
  have hErgodic := parryDigitMeasureErgodic hβ
  exact ⟨parryDigitMeasureIsProbabilityMeasure hβ, hErgodic.toMeasurePreserving,
    hErgodic, parryDigitMeasureShiftSpace hβ, isClosedGreedyShiftSpace β,
    greedyShiftMapsTo β, greedyShiftSpaceDigitBound (le_of_lt (lt_trans zero_lt_one hβ))⟩

end LambertDigits.Foundations.Analytic
