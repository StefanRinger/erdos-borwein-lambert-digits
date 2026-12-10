import LambertDigits.Digits.Laws.ReflectionIntervals

/-!
# From the real circle measure to the quotient circle

The actual random model is realized on `[0,1)` in ℝ. This adapter
preserves the measure, Fourier integrals and half-interval masses
exactly, and transfers the established absence of atoms to `UnitAddCircle`.
-/

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace LambertDigits.Digits.Laws

noncomputable section

/-- Quotient pushforward of a real measure to `ℝ/ℤ`. -/
def circlePush (μ : Measure ℝ) : Measure UnitAddCircle :=
  μ.map ((↑) : ℝ → UnitAddCircle)

instance circlePush_isFiniteMeasure (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsFiniteMeasure (circlePush μ) :=
  μ.isFiniteMeasure_map ((↑) : ℝ → UnitAddCircle)

instance circlePush_isProbabilityMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (circlePush μ) :=
  (Measure.isProbabilityMeasure_map_iff AddCircle.measurable_mk'.aemeasurable).mpr inferInstance

/-- The same pushed measure in Mathlib's space carrying the weak topology. -/
def finiteCirclePush (μ : Measure ℝ) [IsFiniteMeasure μ] : FiniteMeasure UnitAddCircle :=
  ⟨circlePush μ, inferInstance⟩

@[simp] theorem toMeasure_finiteCirclePush (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (finiteCirclePush μ : Measure UnitAddCircle) = circlePush μ := rfl

/-- For a probability measure, unit mass on `[0,1)` is exactly the required support fact. -/
theorem ae_mem_unitInterval_of_measure_eq_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmass : μ (Ico (0 : ℝ) 1) = 1) : ∀ᵐ x ∂μ, x ∈ Ico (0 : ℝ) 1 := by
  apply (ae_mem_iff_measure_eq measurableSet_Ico.nullMeasurableSet).mpr
  simpa only [measure_univ] using hmass

/-- Returning to canonical representatives recovers the original supported real measure. -/
theorem representativeLaw_circlePush (μ : Measure ℝ)
    (hs : ∀ᵐ x ∂μ, x ∈ Ico (0 : ℝ) 1) :
    representativeLaw (circlePush μ) = μ := by
  rw [representativeLaw, circlePush,
    Measure.map_map measurable_circleRep AddCircle.measurable_mk']
  have heq : (circleRep ∘ ((↑) : ℝ → UnitAddCircle)) =ᵐ[μ] id := by
    filter_upwards [hs] with x hx
    simpa only [Function.comp_def, circleRep_coe, id_eq] using Int.fract_eq_self.mpr hx
  rw [Measure.map_congr heq]
  exact Measure.map_id

theorem representativeLaw_circlePush_of_mass_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmass : μ (Ico (0 : ℝ) 1) = 1) : representativeLaw (circlePush μ) = μ :=
  representativeLaw_circlePush μ (ae_mem_unitInterval_of_measure_eq_one μ hmass)

/-- Quotienting does not create an atom when the original law has canonical support. -/
theorem circlePush_nullSingletonClass (μ : Measure ℝ) [NullSingletonClass μ]
    (hs : ∀ᵐ x ∂μ, x ∈ Ico (0 : ℝ) 1) : NullSingletonClass (circlePush μ) := by
  constructor
  intro z
  rw [circlePush, Measure.map_apply AddCircle.measurable_mk' (measurableSet_singleton z)]
  have heq : (((↑) : ℝ → UnitAddCircle) ⁻¹' {z}) =ᵐ[μ] ({circleRep z} : Set ℝ) := by
    filter_upwards [hs] with x hx
    apply propext
    change (x : UnitAddCircle) = z ↔ x = circleRep z
    have hxrep : circleRep (x : UnitAddCircle) = x := by
      rw [circleRep_coe, Int.fract_eq_self.mpr hx]
    constructor
    · intro h
      rw [← hxrep, h]
    · intro h
      rw [h, coe_circleRep]
  rw [measure_congr heq, measure_singleton]

theorem circlePush_nullSingletonClass_of_mass_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hmass : μ (Ico (0 : ℝ) 1) = 1) :
    NullSingletonClass (circlePush μ) :=
  circlePush_nullSingletonClass μ (ae_mem_unitInterval_of_measure_eq_one μ hmass)

/-- All Fourier integrals are preserved; this identity needs no support hypothesis. -/
theorem circleFourier_circlePush (μ : Measure ℝ) (k : ℤ) :
    circleFourier (circlePush μ) k = ∫ x : ℝ, phaseChar ((k : ℝ)*x) ∂μ := by
  rw [circleFourier, circlePush,
    integral_map AddCircle.measurable_mk'.aemeasurable (continuous_circlePhase k).aestronglyMeasurable]
  simp only [circlePhase_coe]

@[simp] theorem circleFourier_finiteCirclePush (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℤ) :
    circleFourier (finiteCirclePush μ) k = ∫ x : ℝ, phaseChar ((k : ℝ)*x) ∂μ :=
  circleFourier_circlePush μ k

/-- Canonical half-open intervals have exactly their original real measure. -/
theorem circlePush_circleCylinder (μ : Measure ℝ)
    (hs : ∀ᵐ x ∂μ, x ∈ Ico (0 : ℝ) 1) (a b : ℝ) :
    circlePush μ (circleCylinder a b) = μ (Ico a b) := by
  rw [← representativeLaw_Ico, representativeLaw_circlePush μ hs]

/-- Real-valued form used directly by the logarithmic word-frequency endpoints. -/
theorem finiteCirclePush_circleCylinder_real (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hs : ∀ᵐ x ∂μ, x ∈ Ico (0 : ℝ) 1) (a b : ℝ) :
    (finiteCirclePush μ (circleCylinder a b) : ℝ) = μ.real (Ico a b) := by
  rw [← FiniteMeasure.measureReal_eq_coe_coeFn]
  change (circlePush μ (circleCylinder a b)).toReal = (μ (Ico a b)).toReal
  rw [circlePush_circleCylinder μ hs]

end
end LambertDigits.Digits.Laws
