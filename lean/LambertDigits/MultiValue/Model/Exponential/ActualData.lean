import LambertDigits.MultiValue.Model.Exponential.ConcreteData
import LambertDigits.MultiValue.Model.Exponential.RemainderEntropy
import LambertDigits.MultiValue.Model.Exponential.EntropyAssembly

noncomputable section
open Filter
open scoped Classical Topology
namespace LambertDigits.MultiValue.Model.Exponential
variable {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)

/-- The actual finite code has vanishing normalized remainder entropy.
-/
theorem paperData_remainderEntropy {B : ℕ} (hB : 2 ≤ B) (theta : ℕ → ℝ)
    (pivot : PaperSelection d B theta) :
    (paperData d B theta pivot).RemainderEntropy B := by
  unfold paperData
  apply ModelData.remainderEntropy_of_paperParameters
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact hB

/-- Four actual arithmetic inputs are closed
    for one and the same finite code and reference law.
-/
theorem paperData_actual_inputs {B : ℕ} (hB : 2 ≤ B) (theta : ℕ → ℝ)
    (pivot : PaperSelection d B theta)
    (htheta : ∀ᶠ Y in atTop, 0 < theta Y ∧ theta Y < 1) :
    (paperData d B theta pivot).CoefficientIdentity ∧
      (paperData d B theta pivot).ModelApproximation ∧
        (paperData d B theta pivot).RemainderEntropy B ∧
          (paperData d B theta pivot).FrameConditions B := by
  obtain ⟨hc, hm, hf⟩ := paperData_arithmetic_inputs d hB theta pivot htheta
  exact ⟨hc, hm, paperData_remainderEntropy d hB theta pivot, hf⟩

/-- Conditional assembly with only the two
    separately named card-selection estimates left as assumptions.
-/
theorem theoremI_of_cardInputs {B : ℕ} (hB : 2 ≤ B)
    (theta : ℕ → ℝ) (pivot : PaperSelection d B theta)
    (htheta : ∀ᶠ Y in atTop, 0 < theta Y ∧ theta Y < 1)
    (hatom : (paperData d B theta pivot).LocalAtoms (by omega : 0 < B))
    (hcover : (paperData d B theta pivot).CardCoverage B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Resonance.ZeroBlocks.seriesValue B d.coeff) := by
  obtain ⟨hc, hm, hr, hf⟩ := paperData_actual_inputs d hB theta pivot htheta
  exact (paperData d B theta pivot).isNormal_of_explicit_inputs hB hc hm hr hatom hcover hf

/-- Positive-index transport of the same conditional
    actual-card assembly; the unused value g(0) is arbitrary.
-/
theorem theoremI_of_cardInputs_positive {B : ℕ} (hB : 2 ≤ B) (g : ℕ → ℤ)
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    (theta : ℕ → ℝ) (pivot : PaperSelection d B theta)
    (htheta : ∀ᶠ Y in atTop, 0 < theta Y ∧ theta Y < 1)
    (hatom : (paperData d B theta pivot).LocalAtoms (by omega : 0 < B))
    (hcover : (paperData d B theta pivot).CardCoverage B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g) := by
  rw [LambertDigits.Resonance.ZeroBlocks.seriesValue_congr B hg]
  exact theoremI_of_cardInputs d hB theta pivot htheta hatom hcover

#print axioms paperData_remainderEntropy
#print axioms paperData_actual_inputs
#print axioms theoremI_of_cardInputs
#print axioms theoremI_of_cardInputs_positive
end LambertDigits.MultiValue.Model.Exponential
