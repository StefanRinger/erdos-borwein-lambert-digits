import LambertDigits.Foundations.Analytic.OriginalClassIncidenceMoments
import LambertDigits.NumberFields.Galois.ResonanceUMoments

/-! Simultaneous original mark-class moments on one actual common field,
with the literal original incidence normalization. -/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.NumberFields.Galois
open scoped Classical Topology BigOperators
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Galois.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- Paper: eq:arith-target-squares (Equation B.41), the original targets of all
mark classes on the same field, divided by I, have the summed collision mass. -/
theorem originalJointTargetSquareIncidenceMoment {r : ℕ} (hr : 0 < r) (C R : ℕ)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, ReadField (Fin (Q Y)) (cellCount r C Y η * ((c^r)^R)) (k C Y))
    (hmodel : ∀ᶠ Y in l,
      ∃ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
        F Y = PartiallyActiveUField.field d r C R Y η (goodClass C Y) K) :
    Tendsto (fun Y => (F Y).qTarget (PartiallyActiveUField.limitTarget d r C R Y η) /
      LambertDigits.Additive.Model.TameParameters.I C Y η) l
        (𝓝 (2 * ∑ γ : Fin ((c^r)^R), d.collisionConstant r R γ.val)) :=
  momentDivideByIncidences C hη hη1 hl _ _
    (PartiallyActiveUField.square_moment d hr C R hη hη1 hl F hmodel)

/-- Paper: eq:arith-weighted-first (Equation B.44), the actual first weighted
moment of all original mark classes has the same incidence limit. -/
theorem originalJointTargetFirstIncidenceMoment {r : ℕ} (hr : 0 < r) (C R : ℕ)
    (hC : d.C ≤ (C : ℝ)) (htC : 2 * t ≤ C) {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, ReadField (Fin (Q Y)) (cellCount r C Y η * ((c^r)^R)) (k C Y))
    (hmodel : ∀ᶠ Y in l,
      ∃ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
        F Y = PartiallyActiveUField.field d r C R Y η (goodClass C Y) K) :
    Tendsto (fun Y => (F Y).fTarget (PartiallyActiveUField.limitTarget d r C R Y η) /
      LambertDigits.Additive.Model.TameParameters.I C Y η) l
        (𝓝 (2 * ∑ γ : Fin ((c^r)^R), d.collisionConstant r R γ.val)) :=
  momentDivideByIncidences C hη (by linarith) hl _ _
    (PartiallyActiveUField.first_moment d hr C R hC htC hη hηhalf hl F hmodel)

/-- Paper: eq:arith-weighted-first (Equation B.44), the actual common-field
first-minus-square moment divided by the original I tends to zero. -/
theorem originalJointTargetMomentDifferenceTendstoZero {r : ℕ} (hr : 0 < r) (C R : ℕ)
    (hC : d.C ≤ (C : ℝ)) (htC : 2 * t ≤ C) {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, ReadField (Fin (Q Y)) (cellCount r C Y η * ((c^r)^R)) (k C Y))
    (hmodel : ∀ᶠ Y in l,
      ∃ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
        F Y = PartiallyActiveUField.field d r C R Y η (goodClass C Y) K) :
    Tendsto (fun Y =>
      ((F Y).fTarget (PartiallyActiveUField.limitTarget d r C R Y η) -
       (F Y).qTarget (PartiallyActiveUField.limitTarget d r C R Y η)) /
        LambertDigits.Additive.Model.TameParameters.I C Y η) l (𝓝 0) := by
  simpa only [sub_div, sub_self] using
    (originalJointTargetFirstIncidenceMoment d hr C R hC htC hη hηhalf hl F hmodel).sub
      (originalJointTargetSquareIncidenceMoment d hr C R hη (by linarith) hl F hmodel)

/-- Paper: eq:arith-weighted-first (Equation B.44), the literal o_R(I)
error for the complete original marked family, under the same coupling. -/
theorem originalJointTargetMomentDifferenceLittleO {r : ℕ} (hr : 0 < r) (C R : ℕ)
    (hC : d.C ≤ (C : ℝ)) (htC : 2 * t ≤ C) {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, ReadField (Fin (Q Y)) (cellCount r C Y η * ((c^r)^R)) (k C Y))
    (hmodel : ∀ᶠ Y in l,
      ∃ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
        F Y = PartiallyActiveUField.field d r C R Y η (goodClass C Y) K) :
    (fun Y => (F Y).fTarget (PartiallyActiveUField.limitTarget d r C R Y η) -
      (F Y).qTarget (PartiallyActiveUField.limitTarget d r C R Y η)) =o[l]
        (fun Y => (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ)) :=
  littleOIncidencesOfRatioZero C hη (by linarith) hl _
    (originalJointTargetMomentDifferenceTendstoZero d hr C R hC htC hη hηhalf hl F hmodel)

end LambertDigits.Foundations.Analytic
