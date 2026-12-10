import LambertDigits.Applications.Classical.CircleDistance
import LambertDigits.Digits.Laws.ScalesCircle

/-! # Theorem with t′ = 1 for the shift distance

The proof uses the existing weak convergence of the actual scale measures.
The continuous test is the distance between y and 2^s y. Normalization
remains exactly 1/Y, not 1/card(Y,2Y].
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal Classical

namespace LambertDigits.Applications.Classical

/-- The exact mean in (9.3), with the original normalization 1/Y. -/
def scaleShiftMean (α : ℝ) (s : ℕ) (Y : ℝ) : ℝ :=
  (∑ m ∈ LambertDigits.Digits.Laws.scalePositions Y,
    LambertDigits.Averages.circDist ((2 : ℝ) ^ (m+s) * α) ((2 : ℝ) ^ m * α)) / Y

/-- Evaluating the continuous distance test at an orbit point. -/
theorem circleShiftDistance_orbit (α : ℝ) (s m : ℕ) :
    circleShiftDistance s (LambertDigits.Digits.Laws.circleOrbit 2 α m) =
      LambertDigits.Averages.circDist ((2 : ℝ) ^ (m+s) * α) ((2 : ℝ) ^ m * α) := by
  rw [LambertDigits.Digits.Laws.circleOrbit, circleShiftDistance_coe]
  congr 1
  rw [pow_add]
  ring

/-- Exact integration against the scale measure. -/
theorem integral_circleShiftDistance_scale (α : ℝ) (s : ℕ)
    {Y : ℝ} (hY : 0 < Y) :
    (∫ z, circleShiftDistance s z ∂(LambertDigits.Digits.Laws.scaleCircleEmpirical 2 α Y :
      Measure UnitAddCircle)) = scaleShiftMean α s Y := by
  unfold LambertDigits.Digits.Laws.scaleCircleEmpirical LambertDigits.Digits.Laws.weightedCircleEmpirical
  rw [FiniteMeasure.toMeasure_sum, integral_finsetSum_measure]
  · unfold scaleShiftMean
    rw [sum_div]
    apply sum_congr rfl
    intro m hm
    rw [FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure]
    change (LambertDigits.Digits.Laws.scaleCircleWeight Y : ℝ) •
      (∫ z, circleShiftDistance s z ∂Measure.dirac (LambertDigits.Digits.Laws.circleOrbit 2 α m)) = _
    rw [integral_dirac, circleShiftDistance_orbit, LambertDigits.Digits.Laws.scaleCircleWeight_coe hY]
    simp only [smul_eq_mul]
    ring
  · intro m hm
    exact (BoundedContinuousFunction.mkOfCompact
      (⟨circleShiftDistance s, continuous_circleShiftDistance s⟩ : C(UnitAddCircle, ℝ))).integrable
      ((LambertDigits.Digits.Laws.scaleCircleWeight Y •
        LambertDigits.Digits.Laws.circlePointMass (LambertDigits.Digits.Laws.circleOrbit 2 α m) :
        FiniteMeasure UnitAddCircle) : Measure UnitAddCircle)

/-- The quotient-circle integral is exactly the integral in the real model. -/
theorem integral_circleShiftDistance_push (μ : Measure ℝ) [IsFiniteMeasure μ] (s : ℕ) :
    (∫ z, circleShiftDistance s z ∂(LambertDigits.Digits.Laws.finiteCirclePush μ :
      Measure UnitAddCircle)) = realShiftIntegral μ s := by
  rw [LambertDigits.Digits.Laws.toMeasure_finiteCirclePush, LambertDigits.Digits.Laws.circlePush,
    integral_map AddCircle.measurable_mk'.aemeasurable
      (continuous_circleShiftDistance s).aestronglyMeasurable]
  simp only [circleShiftDistance_coe, realShiftIntegral]

/-- The required limit for fixed s follows from the actual scale measure law. -/
theorem scaleShiftMean_tendsto {α : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {𝒴 : Set ℝ}
    (hscale : Tendsto (LambertDigits.Digits.Laws.scaleCircleEmpirical 2 α)
      (atTop ⊓ 𝓟 𝒴) (𝓝 (LambertDigits.Digits.Laws.finiteCirclePush μ))) (s : ℕ) :
    Tendsto (scaleShiftMean α s) (atTop ⊓ 𝓟 𝒴) (𝓝 (realShiftIntegral μ s)) := by
  let test : BoundedContinuousFunction UnitAddCircle ℝ := BoundedContinuousFunction.mkOfCompact
    (⟨circleShiftDistance s, continuous_circleShiftDistance s⟩ : C(UnitAddCircle, ℝ))
  have h := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hscale) test
  change Tendsto (fun Y => ∫ z, circleShiftDistance s z
    ∂(LambertDigits.Digits.Laws.scaleCircleEmpirical 2 α Y : Measure UnitAddCircle))
    (atTop ⊓ 𝓟 𝒴)
    (𝓝 (∫ z, circleShiftDistance s z ∂(LambertDigits.Digits.Laws.finiteCirclePush μ : Measure UnitAddCircle))) at h
  rw [integral_circleShiftDistance_push] at h
  apply h.congr'
  filter_upwards [(eventually_gt_atTop (0 : ℝ)).filter_mono
    (inf_le_left : atTop ⊓ 𝓟 𝒴 ≤ atTop)] with Y hY
  exact integral_circleShiftDistance_scale α s hY

end LambertDigits.Applications.Classical

#print axioms LambertDigits.Applications.Classical.scaleShiftMean_tendsto
