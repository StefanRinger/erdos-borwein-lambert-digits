import LambertDigits.NumberFields.Galois.ResonanceEmptyField
import LambertDigits.Additive.Model.TameInitialClasses
import LambertDigits.Foundations.Analytic.EmptyIncidenceField

/-! the original canonical merged support field on every real scale.
Shared actual field constructor for the corresponding statement and B.49.
The empty-field totalization is shared with the corresponding statement in EmptyIncidenceField.
Provenance: small totalization copy from
LambertDigits.NumberFields.Galois/ResonanceWindowFamily.lean, modelFamily,
modelFamily_eventually. This avoids its unrelated window-statistic hull.
All sufficiently large real scales use the original coupled merged field.
-/

noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Classical Topology

namespace LambertDigits.Foundations.Analytic
open LambertDigits.NumberFields.Galois LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Galois.PartiallyActiveEmptyField
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- The actual canonical whole-height support field whenever the existing
source couplings exist, with an empty-field totalization at smaller scales. -/
def canonicalMergedField (r C : ℕ) (Y η : ℝ) :
    ReadField (Fin (Q Y)) (LambertDigits.Additive.Model.TameParameters.J C Y η) (k C Y) :=
  if h : Nonempty (∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s) then
    field d r C Y η (goodClass C Y) (Classical.choice h)
  else emptyIncidenceField _ _ Y

/-- Paper: eq:arith-merged-mean (Equation B.49), the canonical family is
eventually the actual merged support field with original source couplings. -/
theorem canonicalMergedFieldEventuallyActual (r C : ℕ) (η : ℝ) :
    ∀ᶠ Y : ℝ in atTop,
      ∃ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
        canonicalMergedField d r C Y η = field d r C Y η (goodClass C Y) K := by
  obtain ⟨Y₀, _, hY₀⟩ := ActiveSourceModel.coupling_threshold d.factors.P₀ C
  filter_upwards [eventually_ge_atTop Y₀] with Y hY
  have h : Nonempty (∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s) :=
    ⟨fun s => Classical.choice (hY₀ Y hY s)⟩
  exact ⟨Classical.choice h, by simp only [canonicalMergedField, dif_pos h]⟩

#print axioms canonicalMergedFieldEventuallyActual
end LambertDigits.Foundations.Analytic
