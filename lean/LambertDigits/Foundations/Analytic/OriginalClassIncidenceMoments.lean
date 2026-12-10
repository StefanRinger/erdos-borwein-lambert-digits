import LambertDigits.Foundations.Analytic.IncidenceMomentNormalization
import LambertDigits.NumberFields.Galois.ResonanceUSingleMoments

/-! Original, untruncated mark-class target moments divided by the
literal incidence count I=M L'. No capped target remains. -/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.NumberFields.Galois
open scoped Classical Topology BigOperators
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open LambertDigits.NumberFields.Galois.PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- Paper: eq:arith-target-squares (Equation B.41), one original mark class,
with the actual phase density and the literal incidence normalization. -/
theorem originalClassTargetSquareIncidenceMoment {r : ℕ} (hr : 0 < r) (C R γ : ℕ)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, ReadField (Fin (Q Y)) (cellCount r C Y η) (k C Y))
    (hπ : ∀ᶠ Y in l, ∀ s, (F Y).π s = initialWeight Y s) :
    Tendsto (fun Y => (F Y).qTarget (PartiallyActiveClassField.limitTarget d r C R γ Y η) /
      LambertDigits.Additive.Model.TameParameters.I C Y η) l (𝓝 (2 * d.collisionConstant r R γ)) :=
  momentDivideByIncidences C hη hη1 hl _ _
    (PartiallyActiveClassField.limit_square_moment d hr C R γ hη hη1 hl F hπ)

/-- Paper: eq:arith-weighted-first (Equation B.44), the actual first
weighted moment of one original mark class has the same incidence limit. -/
theorem originalClassTargetFirstIncidenceMoment {r : ℕ} (hr : 0 < r) (C R γ : ℕ)
    (hC : d.C ≤ (C : ℝ)) (htC : 2 * t ≤ C) {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, ReadField (Fin (Q Y)) (cellCount r C Y η) (k C Y))
    (hmodel : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
      F Y = PartiallyActiveClassField.field d r C R γ Y η (goodClass C Y) K) :
    Tendsto (fun Y => (F Y).fTarget (PartiallyActiveClassField.limitTarget d r C R γ Y η) /
      LambertDigits.Additive.Model.TameParameters.I C Y η) l (𝓝 (2 * d.collisionConstant r R γ)) :=
  momentDivideByIncidences C hη (by linarith) hl _ _
    (PartiallyActiveClassField.limit_first_moment d hr C R γ hC htC hη hηhalf hl F hmodel)

/-- Paper: eq:arith-weighted-first (Equation B.44), the actual first-minus-square
moment of one predetermined original mark class is negligible after division by I. -/
theorem originalClassTargetMomentDifferenceTendstoZero {r : ℕ} (hr : 0 < r) (C R γ : ℕ)
    (hC : d.C ≤ (C : ℝ)) (htC : 2 * t ≤ C) {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, ReadField (Fin (Q Y)) (cellCount r C Y η) (k C Y))
    (hmodel : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
      F Y = PartiallyActiveClassField.field d r C R γ Y η (goodClass C Y) K) :
    Tendsto (fun Y =>
      ((F Y).fTarget (PartiallyActiveClassField.limitTarget d r C R γ Y η) -
       (F Y).qTarget (PartiallyActiveClassField.limitTarget d r C R γ Y η)) /
        LambertDigits.Additive.Model.TameParameters.I C Y η) l (𝓝 0) := by
  have hπ : ∀ᶠ Y in l, ∀ s, (F Y).π s = initialWeight Y s := by
    filter_upwards [hmodel] with Y hY
    obtain ⟨K, hF⟩ := hY
    rw [hF]
    exact fun _ => rfl
  simpa only [sub_div, sub_self] using
    (originalClassTargetFirstIncidenceMoment d hr C R γ hC htC hη hηhalf hl F hmodel).sub
      (originalClassTargetSquareIncidenceMoment d hr C R γ hη (by linarith) hl F hπ)

/-- Paper: eq:arith-weighted-first (Equation B.44), the literal o_R(I)
error for a predetermined original mark class on the unchanged real filter. -/
theorem originalClassTargetMomentDifferenceLittleO {r : ℕ} (hr : 0 < r) (C R γ : ℕ)
    (hC : d.C ≤ (C : ℝ)) (htC : 2 * t ≤ C) {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, ReadField (Fin (Q Y)) (cellCount r C Y η) (k C Y))
    (hmodel : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), ActiveSourceModel.Coupling d.factors.P₀ C Y s,
      F Y = PartiallyActiveClassField.field d r C R γ Y η (goodClass C Y) K) :
    (fun Y => (F Y).fTarget (PartiallyActiveClassField.limitTarget d r C R γ Y η) -
      (F Y).qTarget (PartiallyActiveClassField.limitTarget d r C R γ Y η)) =o[l]
        (fun Y => (LambertDigits.Additive.Model.TameParameters.I C Y η : ℝ)) :=
  littleOIncidencesOfRatioZero C hη (by linarith) hl _
    (originalClassTargetMomentDifferenceTendstoZero d hr C R γ hC htC hη hηhalf hl F hmodel)

end LambertDigits.Foundations.Analytic
