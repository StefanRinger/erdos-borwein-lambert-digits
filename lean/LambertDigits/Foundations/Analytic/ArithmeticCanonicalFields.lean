import LambertDigits.Foundations.Analytic.ArithmeticFieldBounds
import LambertDigits.Foundations.Analytic.EmptyIncidenceField
import LambertDigits.Additive.Model.TameInitialClasses

/-!
# Canonical unchanged fields for the printed arithmetic antipinning rate
-/

noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model
open scoped Topology BigOperators Classical
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.NumberFields.Galois
open LambertDigits.Additive.Model.TameModel
variable {c t : ℕ} (d : LambertDigits.NumberFields.Galois.PartiallyActiveData c t)

/-- The actual active field with its original source couplings and
initial classes; only scales below the existing coupling threshold are
assigned an empty field. -/
def canonicalActiveField (r C : ℕ) (Y η : ℝ) :
    ReadField (Fin (Q Y)) (PartiallyActiveField.cellCount r C Y η) (k C Y) :=
  if h : Nonempty (∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s) then
    PartiallyActiveField.field d r C Y η (goodClass C Y) (Classical.choice h)
  else emptyIncidenceField _ _ Y

/-- Paper: eq:arith-antipin (Equation B.40), the canonical active
family is eventually the actual arithmetic field on the real source. -/
theorem canonicalActiveFieldEventuallyActual (r C : ℕ) (η : ℝ) :
    ∀ᶠ Y : ℝ in atTop,
      ∃ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
        canonicalActiveField d r C Y η =
          PartiallyActiveField.field d r C Y η (goodClass C Y) K := by
  obtain ⟨Y₀, _, hY₀⟩ := ActiveSourceModel.coupling_threshold d.factors.P₀ C
  filter_upwards [eventually_ge_atTop Y₀] with Y hY
  have h : Nonempty (∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s) :=
    ⟨fun s => Classical.choice (hY₀ Y hY s)⟩
  exact ⟨Classical.choice h, by simp only [canonicalActiveField, dif_pos h]⟩

/-- The actual class field with its original source couplings and
initial classes; only scales below the existing coupling threshold are
assigned an empty field. -/
def canonicalClassField (r C : ℕ) (R γ : ℕ) (Y η : ℝ) :
    ReadField (Fin (Q Y)) (PartiallyActiveField.cellCount r C Y η) (k C Y) :=
  if h : Nonempty (∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s) then
    PartiallyActiveClassField.field d r C R γ Y η (goodClass C Y) (Classical.choice h)
  else emptyIncidenceField _ _ Y

/-- Paper: eq:arith-antipin (Equation B.40), the canonical class
family is eventually the actual arithmetic field on the real source. -/
theorem canonicalClassFieldEventuallyActual (r C : ℕ) (R γ : ℕ) (η : ℝ) :
    ∀ᶠ Y : ℝ in atTop,
      ∃ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
        canonicalClassField d r C R γ Y η =
          PartiallyActiveClassField.field d r C R γ Y η (goodClass C Y) K := by
  obtain ⟨Y₀, _, hY₀⟩ := ActiveSourceModel.coupling_threshold d.factors.P₀ C
  filter_upwards [eventually_ge_atTop Y₀] with Y hY
  have h : Nonempty (∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s) :=
    ⟨fun s => Classical.choice (hY₀ Y hY s)⟩
  exact ⟨Classical.choice h, by simp only [canonicalClassField, dif_pos h]⟩

/-- The actual marked field with its original source couplings and
initial classes; only scales below the existing coupling threshold are
assigned an empty field. -/
def canonicalMarkedField (r C : ℕ) (Y η : ℝ)
    {G : ℕ} (label : Fin (Q Y) → Fin (k C Y) →
      Fin (PartiallyActiveField.cellCount r C Y η) → Fin G) :
    ReadField (Fin (Q Y)) (PartiallyActiveField.cellCount r C Y η * G) (k C Y) :=
  if h : Nonempty (∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s) then
    PartiallyActiveMarkField.field d r C Y η (goodClass C Y) (Classical.choice h) label
  else emptyIncidenceField _ _ Y

/-- Paper: eq:arith-antipin (Equation B.40), the canonical marked
family is eventually the actual arithmetic field on the real source. -/
theorem canonicalMarkedFieldEventuallyActual (r C : ℕ) (η : ℝ) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (G : ℕ) (label : Fin (Q Y) → Fin (k C Y) →
        Fin (PartiallyActiveField.cellCount r C Y η) → Fin G),
      ∃ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
        canonicalMarkedField d r C Y η label =
          PartiallyActiveMarkField.field d r C Y η (goodClass C Y) K label := by
  obtain ⟨Y₀, _, hY₀⟩ := ActiveSourceModel.coupling_threshold d.factors.P₀ C
  filter_upwards [eventually_ge_atTop Y₀] with Y hY
  intro G label
  have h : Nonempty (∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s) :=
    ⟨fun s => Classical.choice (hY₀ Y hY s)⟩
  exact ⟨Classical.choice h, by simp only [canonicalMarkedField, dif_pos h]⟩

end LambertDigits.Foundations.Analytic

#print axioms LambertDigits.Foundations.Analytic.canonicalActiveFieldEventuallyActual
#print axioms LambertDigits.Foundations.Analytic.canonicalClassFieldEventuallyActual
#print axioms LambertDigits.Foundations.Analytic.canonicalMarkedFieldEventuallyActual
