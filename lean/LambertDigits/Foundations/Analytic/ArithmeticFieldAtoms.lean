import LambertDigits.Foundations.Analytic.PoissonMaximumAtom
import LambertDigits.NumberFields.Galois.ResonanceFilter
import LambertDigits.NumberFields.Galois.PartiallyActiveMarksField

/-!
# The literal maximal Poisson atom for the unchanged arithmetic fields
Proof adapters of the three field_atom lemmas, retaining their projections. -/

noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Galois LambertDigits.NumberFields.Galois.PartiallyActiveField
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

open LambertDigits.NumberFields.Galois.PartiallyActiveField in
/-- Paper: eq:arith-antipin (Equation B.40), the reference atom of the
actual field is bounded by the attained Poisson maximum. -/
theorem activeFieldReferenceMaximum (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s)
    (hμ : 0 ≤ ActiveSourceModel.mean d.factors.P₀ Y) :
    ∀ s i a, (field d r C Y η good K).referenceHitMass s i a ≤
      poissonMaximumAtom (ActiveSourceModel.mean d.factors.P₀ Y) := by
  apply reference_hit_mass_le_atom LambertDigits.Probability.Coupling.core_projection_contract
    (field d r C Y η good K)
    (fun s => (ActiveSourceModel.budgetData (K s) (fun i => read C Y η good s i.val)).X)
    (fun s => (ActiveSourceModel.budgetData (K s) (fun i => read C Y η good s i.val)).q)
    (sourceList d r C Y η good) (field_projection d r C Y η good K)
  · intro s
    exact (LambertDigits.Probability.Coupling.core_budget_contract (k C Y)
      (ActiveSourceModel.budgetData (K s) _)).1
  · intro s
    exact ActiveSourceModel.budget_data_raw_ac (K s) _
  · exact sourceList_one_read d r C Y η good
  · exact (poissonMaximumAtomPos hμ).le
  · intro s i y
    exact ActiveSourceModel.budget_data_q_atom_le (K s) _ _
      (poissonMassLeMaximumAtom hμ) i y

open LambertDigits.NumberFields.Galois.PartiallyActiveClassField in
/-- Paper: eq:arith-antipin (Equation B.40), the reference atom of the
actual field is bounded by the attained Poisson maximum. -/
theorem classFieldReferenceMaximum (r C R γ : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s)
    (hμ : 0 ≤ ActiveSourceModel.mean d.factors.P₀ Y) :
    ∀ s i a, (field d r C R γ Y η good K).referenceHitMass s i a ≤
      poissonMaximumAtom (ActiveSourceModel.mean d.factors.P₀ Y) := by
  apply reference_hit_mass_le_atom LambertDigits.Probability.Coupling.core_projection_contract
    (field d r C R γ Y η good K)
    (fun s => (ActiveSourceModel.budgetData (K s) (fun i => read C Y η good s i.val)).X)
    (fun s => (ActiveSourceModel.budgetData (K s) (fun i => read C Y η good s i.val)).q)
    (ListFilter.list (sourceList d r C Y η good) (keepClass d r C R γ Y η))
    (field_projection d r C R γ Y η good K)
  · intro s
    exact (LambertDigits.Probability.Coupling.core_budget_contract (k C Y) (ActiveSourceModel.budgetData (K s) _)).1
  · intro s
    exact ActiveSourceModel.budget_data_raw_ac (K s) _
  · apply ListFilter.one_read
    exact sourceList_one_read d r C Y η good
  · exact (poissonMaximumAtomPos hμ).le
  · intro s i y
    exact ActiveSourceModel.budget_data_q_atom_le (K s) _ _
      (poissonMassLeMaximumAtom hμ) i y

open LambertDigits.NumberFields.Galois.PartiallyActiveMarkField in
/-- Paper: eq:arith-antipin (Equation B.40), the reference atom of the
actual field is bounded by the attained Poisson maximum. -/
theorem markedFieldReferenceMaximum (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s)
    {G : ℕ} (label : Fin (Q Y) → Fin (k C Y) → Fin (cellCount r C Y η) → Fin G)
    (hμ : 0 ≤ ActiveSourceModel.mean d.factors.P₀ Y) :
    ∀ s i a, (field d r C Y η good K label).referenceHitMass s i a ≤
      poissonMaximumAtom (ActiveSourceModel.mean d.factors.P₀ Y) := by
  let A := (data d r C Y η good K).marked label
  apply reference_hit_mass_le_atom LambertDigits.Probability.Coupling.core_projection_contract
    A.field A.P A.q A.A A.projection
  · intro s
    exact (LambertDigits.Probability.Coupling.core_budget_contract (k C Y)
      (ActiveSourceModel.budgetData (K s) _)).1
  · exact A.ll
  · apply (data d r C Y η good K).marked_one_read label
    intro s i a y y' hy hy'
    exact sourceList_one_read d r C Y η good s i hy hy'
  · exact (poissonMaximumAtomPos hμ).le
  · intro s i y
    exact ActiveSourceModel.budget_data_q_atom_le (K s) _ _
      (poissonMassLeMaximumAtom hμ) i y

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.activeFieldReferenceMaximum
#print axioms LambertDigits.Foundations.Analytic.classFieldReferenceMaximum
#print axioms LambertDigits.Foundations.Analytic.markedFieldReferenceMaximum
