import LambertDigits.Foundations.Analytic.IncidenceMomentNormalization
import LambertDigits.Additive.Model.TameIntensityLowerValue
import LambertDigits.Poisson.Hits.MomentsPlus

/-! Literal incidence-normalized unit-target moments for the original
unmarked additive arrays, including both omega signs. -/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model
open scoped Classical Topology BigOperators
namespace LambertDigits.Foundations.Analytic
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Additive.Model

/-- Paper: eq:arith-target-squares (Equation B.41), every original unmarked
unit-target field has normalized target square sum tending to one. -/
theorem unmarkedTargetSquareIncidenceMoment (C : ℕ) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) {l : Filter ℝ} (hl : l ≤ atTop)
    (steps : ℝ → ℕ)
    (F : ∀ Y : ℝ, ReadField (Fin (Q Y)) (TameParameters.J C Y η) (steps Y)) :
    Tendsto (fun Y => (F Y).qTarget (fun _ _ => 1) / TameParameters.I C Y η)
      l (𝓝 1) := by
  simpa only [ReadField.q_target_one] using (coreCellsDivIncidencesTendstoOne C hη hη1).mono_left hl

/-- Paper: eq:arith-weighted-first (Equation B.44), the true tame additive
plus-array with unit targets has an o(I) first-minus-square error. -/
theorem tameTargetMomentDifferenceLittleO {f : ℕ → ℕ} (hf : additive f) (C : ℕ)
    (hC1 : 1 ≤ C) (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ C*v)
    {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, ReadField (Fin (Q Y)) (TameParameters.J C Y η) (TameModel.k C Y))
    (hF : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s,
      F Y = TameModel.modelField f C Y η (TameModel.goodClass C Y) K) :
    (fun Y => (F Y).fTarget (fun _ _ => 1) - (F Y).qTarget (fun _ _ => 1)) =o[l]
      (fun Y => (TameParameters.I C Y η : ℝ)) :=
  littleOIncidencesOfRatioZero C hη (by linarith) hl _
    (momentDivideByIncidences C hη (by linarith) hl _ _
      (TameModel.model_weighted_first_moment hf C hC1 hC η hη hηhalf hl F hF))

/-- Paper: eq:arith-weighted-first (Equation B.44), the actual n+omega(n)
array has the literal o(I) unit-target error on every real cofinal filter. -/
theorem plusOmegaTargetMomentDifferenceLittleO {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, LambertDigits.Poisson.Hits.plusField Y)
    (hF : ∀ᶠ Y in l, LambertDigits.Poisson.Hits.isPlusModel Y (F Y)) :
    (fun Y => (F Y).fTarget (fun _ _ => 1) - (F Y).qTarget (fun _ _ => 1)) =o[l]
      (fun Y => (LambertDigits.Arithmetic.Model.PaperArray.I Y (1 / 2) : ℝ)) := by
  have hh := littleOIncidencesOfRatioZero 1 (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) hl _
    (momentDivideByIncidences 1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hl _ _
      (by simpa only [TameParameters.J_one] using LambertDigits.Poisson.Hits.plus_weighted_first_moment hl F hF))
  simpa only [TameParameters.I_one] using hh

/-- Paper: eq:arith-weighted-first (Equation B.44), the actual n-omega(n)
array has the literal o(I) unit-target error on every real cofinal filter. -/
theorem minusOmegaTargetMomentDifferenceLittleO {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, LambertDigits.Poisson.Hits.minusField Y)
    (hF : ∀ᶠ Y in l, LambertDigits.Poisson.Hits.isMinusModel Y (F Y)) :
    (fun Y => (F Y).fTarget (fun _ _ => 1) - (F Y).qTarget (fun _ _ => 1)) =o[l]
      (fun Y => (LambertDigits.Arithmetic.Model.PaperArray.I Y (1 / 2) : ℝ)) := by
  have hh := littleOIncidencesOfRatioZero 1 (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) hl _
    (momentDivideByIncidences 1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hl _ _
      (by simpa only [TameParameters.J_one] using LambertDigits.Poisson.Hits.minus_weighted_first_moment hl F hF))
  simpa only [TameParameters.I_one] using hh

end LambertDigits.Foundations.Analytic
