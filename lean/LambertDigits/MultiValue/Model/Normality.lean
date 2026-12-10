import LambertDigits.MultiValue.Model.Exponential.ActualData
import LambertDigits.MultiValue.Model.Exponential.AdaptiveAtoms
import LambertDigits.MultiValue.Model.Exponential.AdaptiveCoverage

/-! # Complete normality with several active prime-class values

The actual arithmetic source,
local atoms and coverage are all proved. No named analytic or
probabilistic hypothesis remains in the final statements.
-/

noncomputable section
open Filter LambertDigits.Resonance.Geometry.Converse
open scoped Classical Topology
namespace LambertDigits.MultiValue.Model
open Exponential Exponential.AdaptiveParameters

/-- Adaptive form: positive combined
mass of the independent classes implies actual integer-base normality.
-/
theorem multiValue_normal_of_independent_mass
    {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    {B : ℕ} (hB : 2 ≤ B) (hshare : d.HasIndependentMassShare B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Resonance.ZeroBlocks.seriesValue B d.coeff) := by
  obtain ⟨p, hp⟩ := exists_independent_windowPivot d hshare
  obtain ⟨κ, c₀, hκ, hc₀, ht⟩ := independent_values_uniform_type d hB hshare
  let θ := p.atomTheta κ (p.atomBudgetConstant B κ)
  have hC := p.atomBudgetConstant_pos hB κ
  have hκ0 : 0 < κ := by linarith
  have hθ : ∀ᶠ Y in atTop, 0 < θ Y ∧ θ Y < 1 :=
    p.atomTheta_between_zero_one_eventually hκ0 hC
  have hatom := p.selectedPaperData_localAtoms hB hκ hc₀ ht hp
  have hcover := cardCoverage_adaptive_selectedPaperData d hB p hκ0 hC
  exact theoremI_of_cardInputs d hB θ (actualPaperSelection d B θ (p.selection B κ))
    hθ hatom hcover

/-- Adaptive form: transport to any coefficient
function representing the datum, leaving its unused value at zero arbitrary.
-/
theorem multiValue_normal_of_independent_mass_positive
    {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    {B : ℕ} (hB : 2 ≤ B) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    (hshare : d.HasIndependentMassShare B) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g) := by
  rw [LambertDigits.Resonance.ZeroBlocks.seriesValue_congr B hg]
  exact multiValue_normal_of_independent_mass d hB hshare

/-- one independent class of positive relative mass
is sufficient, with no restriction on the other class values.
-/
theorem multiValue_normal_of_independent_class
    {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
    {B : ℕ} (hB : 2 ≤ B) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) (b : Fin rank)
    (hind : MultiplicativelyIndependent (a b) B) (hshare : d.HasPositiveMassShare b) :
    LambertDigits.Digits.Foundation.BinaryObstruction.IsNormal B (LambertDigits.Resonance.ZeroBlocks.seriesValue B g) :=
  multiValue_normal_of_independent_mass_positive d hB hg
    (d.independentMassShare_of_positive_share hind hshare)

#print axioms multiValue_normal_of_independent_mass
#print axioms multiValue_normal_of_independent_mass_positive
#print axioms multiValue_normal_of_independent_class

end LambertDigits.MultiValue.Model
